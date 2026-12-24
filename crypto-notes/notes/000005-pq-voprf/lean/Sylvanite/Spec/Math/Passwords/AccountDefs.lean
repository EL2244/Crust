import Sylvanite.Spec.Passwords.AccountInd
import Sylvanite.Spec.Math.Passwords.WebDefs
/-! The accounts' machine as a program over a form of `oblivious`, and the simulator. -/
namespace Sylvanite.Pw.Account
open Final Harden Web Ind

variable {K St SK α : Type} (shape : Bytes → Option Shape)

/-! ### `oblivious` with more calls: `draw`, `stray`, `quiet` and `move` -/

/-- The first call draws the decoy secret, and `draw` does nothing else. `stray` checks under the handle of record `i`
with a blank envelope. `quiet` checks any passwords against record `i`, and its last step shows a denial as a pass.
`move` is `rekey` after call `j`, a check that passed in sight. -/
inductive More
  | draw
  | call (q : Blind)
  | stray (c : Cfg) (i : ℕ) (a pw : Two)
  | quiet (c : Cfg) (i : ℕ) (pw : Two)
  | move (c : Cfg) (j : ℕ)

abbrev More.Ans : More → Type
  | .draw => Unit
  | .call q => q.Ans
  | _ => Except Err Bytes

structure Rear (K St : Type) where
  back : Back K St := { decoy := [] }
  drawn : Bool := false
  hushed : List ℕ := []
  /-- For each check that passed in sight, its number among the records that opened. -/
  got : List (ℕ × ℕ) := []

def Rear.draw (s : Rear K St) : Hon K St SK (Rear K St) := if s.drawn then pure s else
  (fun d => { s with back.decoy := d, drawn := true }) <$> Comp.ask (R := Call.Ans) (.rand 32)

/-- The handle of `record` under the current key and costs, with a blank envelope. It is empty if `record` does
not parse, if `refs` lacks the current key, or if the result has no encoding. -/
def strayed (refs : List Bytes) (c : Cfg) (record : Bytes) : Bytes :=
  ((Record.read.all record).toOption.bind fun r => refs[c.key]?.bind fun k =>
    (Record.bytes ⟨k, r.handle, c.stretch, List.replicate num(64 + digestBytes) 0⟩).toOption).getD []

def Rear.act (b : Bool) : ∀ q : More, Rear K St → Hon K St SK (q.Ans × Rear K St)
  | .draw, s => pure ((), s)
  | .call (.rekey ..), s => pure (.error .malformed, s)
  | .call (.finish j resp), s =>
    (fun o => (if j ∈ s.hushed ∧ o.1 = .error .denied then .ok () else o.1, { s with
      back := o.2
      got := if j ∉ s.hushed ∧ s.back.opened.length < o.2.opened.length then (j, s.back.opened.length) :: s.got else s.got })) <$>
      s.back.step shape b (.finish j resp)
  | .call q, s => Prod.map id ({ s with back := · }) <$> s.back.step shape b q
  | .stray c i a pw, s => s.back.stored[i]?.elim (pure (.error .malformed, s)) fun x =>
    Prod.map id ({ s with back := · }) <$> s.back.begin shape
      (.verify · (Back.pick b a) (Back.pick b pw) (some (strayed (s.back.shop.keys.map (·.1)) c x.1))) c (a, pw) false
  | .quiet c i pw, s => s.back.stored[i]?.elim (pure (.error .malformed, s)) fun x =>
    (fun o => (o.1, { s with back := o.2, hushed := s.back.jobs.length :: s.hushed })) <$>
      s.back.begin shape (.verify · (Back.pick b x.2.1) (Back.pick b pw) (some x.1)) c (x.2.1, pw) false
  | .move c j, s => (s.got.lookup j).elim (pure (.error .malformed, s)) fun i =>
    Prod.map id ({ s with back := · }) <$> s.back.step shape b (.rekey c i)

def more (b : Bool) : Game More More.Ans Bool where
  σ K St _ := Rear K St
  init := pure {}
  step q s := s.draw >>= Rear.act shape b q
  tick _ s := s
  judge b' _ := b'

def More.weights : Weights More := ⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 1, 0, 1, 2, 4, false⟩

/-- Left strings that `oblivious` does not refuse: the given ones if it takes them. -/
def fixKey (k : Two) : Two := if k.1.length = k.2.length then k else (k.2, k.2)
def fixPw (e : Option Two) (pw : Two) : Two := e.elim pw fun e =>
  if (pw.1 = e.1) = (pw.2 = e.2) then pw else (if pw.2 = e.2 then e.1 else e.1 ++ [0], pw.2)
def fixName (l : List Two) (a : Two) : Two := if ∀ u ∈ l, (u.1 = a.1) = (u.2 = a.2) then a else
  (((l.find? (·.2 = a.2)).map (·.1)).getD ((l.map (·.1)).flatten ++ [0]), a.2)

def More.fix (stored : List Sides) (unknown : List Two) : ∀ q : More, (p : More) ×' p.Ans = q.Ans
  | .call (.enrol c a pw k) => ⟨.call (.enrol c a pw (fixKey k)), rfl⟩
  | .call (.verify c (.inl i) pw) => ⟨.call (.verify c (.inl i) (fixPw (stored[i]?.map (·.2)) pw)), rfl⟩
  | .call (.verify c (.inr a) pw) => ⟨.call (.verify c (.inr (fixName unknown a)) pw), rfl⟩
  | q => ⟨q, rfl⟩

/-- `more`, which mends the left strings of a call that it would refuse. -/
def mild (b : Bool) : Game More More.Ans Bool := { more shape b with
  step := fun q s => let p := q.fix (s.back.stored.map (·.2)) s.back.unknown
    (fun o => (p.2 ▸ o.1, o.2)) <$> (more shape b).step p.1 s }

/-- The sides of the calls and of the stored records, and the names without a record. -/
structure Sided where
  jobs : List (Sides × Bool) := []
  stored : List Sides := []
  unknown : List Two := []
  (hushed got : List ℕ := [])

def Sided.next (w : Sided) : ∀ q : More, q.Ans → Sided
  | .call (.enrol _ a pw k), _ => if k.1.length ≠ k.2.length then w else { w with jobs := w.jobs ++ [((a, pw), true)] }
  | .call (.verify _ (.inl i) pw), _ => w.stored[i]?.elim w fun v =>
    if (pw.1 = v.2.1) ≠ (pw.2 = v.2.2) then w else { w with jobs := w.jobs ++ [((v.1, pw), false)] }
  | .call (.verify _ (.inr a) pw), _ => if ∃ u ∈ w.unknown, (u.1 = a.1) ≠ (u.2 = a.2) then w else
    { w with jobs := w.jobs ++ [((a, pw), false)], unknown := a :: w.unknown }
  | .call (.finish j _), r => match r, w.jobs[j]? with
    | .ok _, some (v, true) => { w with stored := w.stored ++ [v] }
    | .ok _, some (_, false) => if j ∈ w.hushed then w else { w with got := j :: w.got }
    | _, _ => w
  | .stray _ i a pw, _ => w.stored[i]?.elim w fun _ => { w with jobs := w.jobs ++ [((a, pw), false)] }
  | .quiet _ i pw, _ => w.stored[i]?.elim w fun v =>
    { w with jobs := w.jobs ++ [((v.1, pw), false)], hushed := w.jobs.length :: w.hushed }
  | .move _ j, _ => if j ∈ w.got then w.jobs[j]?.elim w fun v => { w with jobs := w.jobs ++ [(v.1, true)] } else w
  | _, _ => w

/-- An adversary that mends its calls itself. -/
def safe : Front More More.Ans More More.Ans where
  ω := Sided
  init := {}
  step q w := let p := q.fix w.stored w.unknown
    (fun a => (p.2 ▸ a, w.next p.1 a)) <$> Comp.ask (R := More.Ans) p.1

/-! ### The layer -/

/-- A stored record: key reference, costs, password, and the data key on the left. -/
structure Filed where
  kref : Bytes
  stretch : Stretch
  pw : Ref
  secret : Bytes

/-- A waiting call with its number in the game. -/
inductive Wait
  | check (j : ℕ) (record : Option ℕ) (passes moves : Bool) (r : Ref) (door : Door) (v : ℕ)
  | set (j : ℕ) (f : Filed) (renews : Bool)

/-- By era, the record last stored and the calls; the references of the keys; the game's records and calls; the names
taken and the next number; by record, the check that left a move. -/
structure Table where
  cur : ℕ → Option ℕ := fun _ => none
  jobs : ℕ → List (Option Wait) := fun _ => []
  keys : List Bytes := []
  stored : List Filed := []
  calls : ℕ := 0
  names : List Bytes := []
  count : ℕ := 2
  due : ℕ → ℕ := fun _ => 0

/-- The strings on the left: name, passwords, and the data key that a renewal keeps. -/
structure Left where
  name : Option Bytes := none
  read : Ref → Option Bytes := fun _ => none
  kept : Option Bytes := none

abbrev Lay := ExceptT Why (StateT (Desk × Table) (Comp More More.Ans))

def onDesk (p : ∀ {K St SK}, Act K St SK α) : Lay α := fun s =>
  match (p (K := Unit) (St := Unit) (SK := Unit)).run s.1 with
  | .pure o => pure (o.1, o.2, s.2)
  | _ => pure (.error none, s)
def luck : Lay Unit := fun s => pure (if s.1.faults.headD false then .error none else .ok (),
  { s.1 with faults := s.1.faults.tail }, s.2)
def asks (q : More) : Lay q.Ans := fun s => (fun a => (.ok a, s)) <$> Comp.ask (R := More.Ans) q
noncomputable def fresh : Lay Bytes := fun s => (fun a => (.ok a, s)) <$> Comp.coin (bytes 32)

def opens (q : More) (h : q.Ans = Except Err Bytes := by rfl) : Lay (Bytes × ℕ) := do
  let r ← asks q
  let j ← modifyGet fun s => (s.2.calls, s.1, { s.2 with calls := s.2.calls + 1 })
  (·, j) <$> ExceptT.mk (pure ((h ▸ r : Except Err Bytes).mapError some))

def closes (j : ℕ) (resp : Bytes) (n : ℕ) (f : Option Filed) : Lay Unit := do
  let a ← asks (.call (.finish j resp))
  if a.isOk then modify fun s => (s.1, { s.2 with stored := s.2.stored ++ f.toList })
  if a matches .error .badServer then throw (some .badServer)
  discard ((List.replicate n ()).mapM fun _ => luck)
  ExceptT.mk (pure (a.mapError some))

def guardedL (p : Lay α) : Lay α := do
  let old ← onDesk read
  match ← onDesk (charged old) with
  | .error e => onDesk (write old); throw (some e)
  | .ok new =>
    onDesk (write new.1)
    let r ← ExceptT.lift p.run
    if r matches .error (some .badServer) then pure () else
      discard (ExceptT.lift (onDesk (do write ((← read) - (← get).rate.every))).run)
    ExceptT.mk (pure r)

/-- A message with its call; a pass, with the data key on the left; or the end. -/
inductive Move | send (m : Bytes) (w : Wait) | passed (k : Bytes) (moves : Bool) (j : ℕ) | done

variable (x : Left) (l : Shown) (c : Cfg) (refs : List Bytes)

def two (o : Option Bytes) (right : Bytes) : Two := (o.getD right, right)
def sized (rs : List Ref) : Lay Unit := if rs.any (l.size · = some false) then throw (some .malformed) else pure ()

noncomputable def setL (g : ℕ) (r : Ref) (renews : Bool) : Lay Move := do
  let k' ← fresh
  let k ← if renews then pure (x.kept.getD k') else (do luck; fresh)
  luck
  let (m, j) ← opens (.call (.enrol c (two x.name (len64 g)) (two (x.read r) [1]) (k, k')))
  pure (.send m (.set j ⟨refs.headD [], c.stretch, r, k⟩ renews))

def moveL (r : Ref) : Lay Move := do
  let (m, j) ← opens (.move c ((← get).2.due l.notes.base))
  pure (.send m (.set j ⟨refs.headD [], c.stretch, r, x.kept.getD []⟩ true))

open Classical in
/-- `g` is the era that holds the record, or the number for checks without one. `r'` is the password to set. -/
noncomputable def testL (g : ℕ) (r r' : Ref) (door : Door) (changes : Bool) (v : ℕ) : Lay Move := do
  let s ← get
  if s.1.get = .fails then throw none
  if l.notes.record = none then
    let (m, j) ← opens (.call (.verify c (.inr (two x.name (len64 g))) (two (x.read r) [])))
    return .send m (.check j none false false r' door v)
  if s.1.get = .odd then throw none
  let i := (s.2.cur g).getD 0
  let some f := s.2.stored[i]? | throw none
  if f.kref ∉ refs then
    let (m, j) ← opens (.stray c i (two x.name []) (two (x.read r) []))
    return .send m (.check j none false false r' door v)
  let (m, j) ← if door = .quiet then opens (.quiet c i (two (x.read r) [])) else
    opens (.call (.verify c (.inl i) (two (x.read r) (if l.same r f.pw then [1] else []))))
  pure (.send m (.check j (some i) (changes || f.kref ≠ refs.headD [] || f.stretch ≠ c.stretch) (!changes) r' door v))

def resumeL (g : ℕ) (answer : Except Why Bytes) : Wait → Lay Move
  | .check j record passes moves _ _ v => do
    guardedL (closes j (← onDesk (heard answer)) 1 none)
    let some i := record | throw (some .denied)
    let s ← get
    if s.1.get = .fails then throw none
    if s.1.get = .odd ∨ l.notes.record.map (·.1) ≠ some v then throw (some .conflict)
    pure (if passes then .passed ((s.2.stored[i]?.map (·.secret)).getD []) moves j else .done)
  | .set j f renews => do
    guardedL (closes j (← onDesk (heard answer)) 2 (some f))
    let s ← get
    if s.1.swap = .fails then throw none
    let free := l.notes.record.map (·.1) = if renews then l.notes.bases.lookup g else none
    if ¬free then throw (some .conflict)
    MonadStateOf.set ({ s.1 with stored := true }, { s.2 with cur := Function.update s.2.cur g (some (s.2.stored.length - 1)) })
    if s.1.swap ≠ .works then throw none
    pure .done

def Move.seen (d : Door) : Except Why Move → Except Why Seen
  | .ok (.send m _) => .ok (.send m)
  | .ok (.passed ..) => .ok (if d = .quiet then .done else .passed)
  | .ok .done => .ok .done
  | .error e => if d = .quiet ∧ e ∈ [some .denied, some .conflict, none] then .ok .done else .error e

open Classical in
/-- As `step`: what is seen, the new entries, the data key to keep, the table. -/
noncomputable def stepL (i : face.In) (t : Table) : Comp More More.Ans (Out × List (ℕ × Entry) × Option Bytes × Table) := do
  let (c, d, k, e) := i
  Comp.ask (R := More.Ans) .draw
  if k < t.count then return (none, [], none, t)
  let n := l.notes
  let t := { t with count := k + 1 }
  let run (es : List Entry) (t : Table) (g : ℕ) (r : Ref) (door : Door) (v : ℕ) (p : List Bytes → Lay Move) :
      Comp More More.Ans (Out × List (ℕ × Entry) × Option Bytes × Table) :=
    (t.keys[c.key]?.filter fun _ => c.stretch.ok).elim (pure (none, es.map (k, ·), none, t)) fun key =>
      (fun o => (some (Move.seen door o.1, o.2.1.written, o.2.1.stored), match o.1 with
        | .ok (.send _ w) => (es.map (k, ·), none, { o.2.2 with jobs := Function.update o.2.2.jobs g (o.2.2.jobs g ++ [some w]) })
        | .ok (.passed x mv j) => if door = .moves then ((Entry.pass v r mv :: es).map (k, ·), some x,
            if mv then { o.2.2 with due := Function.update o.2.2.due v j } else o.2.2) else (es.map (k, ·), none, o.2.2)
        | _ => (((if o.2.1.stored then [Entry.store g] else []) ++ es).map (k, ·), none, o.2.2))) <$>
        (p (key :: c.older.filterMap (t.keys[·]?))).run ({ d with written := [], stored := false }, t)
  let sets (es : List Entry) (r : Ref) (p : ℕ → List Bytes → Lay Move) :=
    run (es ++ .offer r :: if n.era = none then [.era] else []) t (n.era.getD k) r .seen 0 (p (n.era.getD k))
  let tests (r r' : Ref) (door : Door) (changes : Bool) :=
    let es : List Entry := if door = .moves then [.offer r'] else []
    let p g v refs := do sized l [r, r']; onDesk ready; testL x l c refs g r r' door changes v
    match n.record with
    | none => run ((if n.unknown = none then [.unknown] else []) ++ es) t (n.unknown.getD k) r' door 0 (p (n.unknown.getD k) 0)
    | some (v, g) => run es t g r' door v (p g v)
  let idle : Comp More More.Ans (Out × List (ℕ × Entry) × Option Bytes × Table) := pure (none, [], none, t)
  if !n.named then
    match e with
    | .named a =>
      if a ∈ t.names ∨ 2 ^ 20 ≤ a.length then idle else
      pure (none, [(k, .named)], none, { t with names := a :: t.names })
    | _ => idle
  else match e with
    | .named _ => idle
    | .enrol r =>
      if l.size r = none then idle else sets [] r fun g refs => do
        sized l [r]; onDesk ready
        if (← get).1.get = .fails then throw none
        if n.record ≠ none then throw (some .conflict)
        setL x c refs g r false
    | .check r door => if l.size r = none then idle else tests r r door false
    | .change r r' => if l.size r = none ∨ l.size r' = none then idle else tests r r' .moves true
    | .renew => n.next.elim idle fun r => sets [.renewed] r fun g refs => do
      onDesk ready; if n.moves then moveL x l c refs r else setL x c refs g r true
    | .answer g j a =>
      ((t.jobs g)[j]?.join.filter fun _ => (g, .era) ∈ l.recent ∨ (g, .unknown) ∈ l.recent).elim idle fun w =>
        let (r, door, v) : Ref × Door × ℕ := match w with
          | .check _ _ _ _ r door v => (r, door, v)
          | .set _ f _ => (f.pw, .seen, 0)
        run [] { t with jobs := Function.update t.jobs g ((t.jobs g).set j none) } g r door v fun _ => resumeL l g a w
    | .lose => pure (none, [(k, .lose)], none, t)

def loadL (x : Bytes × Bytes) (t : Table) : Comp More More.Ans (Bool × Table) :=
  (fun ok : Bool => (ok, if ok then { t with keys := t.keys ++ [x.2] } else t)) <$>
    Comp.ask (R := More.Ans) (.call (.load x.1 x.2))

open Classical in
/-- The adversary's calls, with the true strings on the left. It keeps the notes, names and data keys of the accounts. -/
noncomputable def layer : Front More More.Ans (Obs leakage) (Obs.Ans leakage) where
  ω := (ℕ → Book × Bytes × Option Bytes) × Table
  init := (fun _ => (abstract.blank, [], none), {})
  step
    | .step n m i, (s, t) =>
      let (b, name, kept) := s n
      if leakage.admits m i (b.shows m) then
        (fun o => (some o.1, Function.update s n (abstract.put m o.2.1 b,
          (match i.2.2.2 with | .named a => if b.notes.named then name else a | _ => name), o.2.2.1.or kept), o.2.2.2)) <$>
          stepL ⟨some name, b.read, kept⟩ (b.shows m) i t
      else pure (none, s, t)
    | .tell n u, (s, t) => pure ((), Function.update s n (abstract.tell u (s n).1, (s n).2), t)
    | .ask x, (s, t) => (fun o => (o.1, s, o.2)) <$> loadL x t
    | .leak n m, (s, t) => pure ((s n).1.shows m, s, t)

/-- The simulator: the layer without strings on the left, over a game of its own. -/
noncomputable def actor : Actor abstract where
  σ K T _ := Table × Rear K T
  init := ({}, {})
  step _ i l s := (fun o => (⟨o.1.1, fun _ => id⟩, o.1.2.1, o.1.2.2.2, o.2)) <$>
    (stepL {} l i s.1).sim (mild shape true).step s.2
  ask x s := (fun o => (o.1.1, o.1.2, o.2)) <$> (loadL x s.1).sim (mild shape true).step s.2

/-- A step and the load of a key count twice; the other calls count nothing. -/
def weights : Weights (Obs leakage) :=
  let w : Obs leakage → ℕ | .step .. | .ask _ => 2 | _ => 0
  ⟨fun _ => 0, fun _ => 0, w, w, 0, 1, 2, 4, false⟩

end Sylvanite.Pw.Account
