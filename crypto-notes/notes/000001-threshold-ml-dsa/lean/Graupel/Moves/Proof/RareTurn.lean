import Graupel.Moves.Proof.RareBase
import Graupel.Moves.Proof.UntilTables
/-! # One call to the stores on hidden keys, as a function of fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {α : Type}

instance prf_countable (x : PrfIn kem.CT) : Countable x.Ans := by
  rcases x with ⟨⟨_, _, k, _⟩ | _ | ⟨_, _, k, _⟩⟩ | _ | _ | _ | ⟨_, _, k, _⟩ | _ | _ | _ <;> (try cases k) <;> infer_instance
instance : ∀ z : Spot L kem.CT, Countable z.Ans
  | .pad .. | .gate _ | .deal (.inl _) | .deal (.inr _) | .own (.inr _) => inferInstance
  | .coins z => prf_countable (kem := kem) (.base (.coins z.j z.string z.u z.x))
  | .own (.inl z) => prf_countable z.2
/-- Fixed values for all tables. -/
abbrev Table (L : Line) (kem : Kem) := (z : Spot L kem.CT) → z.Ans
/-- How capsules are made and opened. -/
structure Caps (L : Line) (kem : Kem) where
  (wrap : Vault L kem → Seat L → kem.EK → Key → kem.CT × Key) (unwrap : Vault L kem → Seat L → kem.CT → Key)
/-- Capsules from the stores' own keys. -/
def Caps.own : Caps L kem := ⟨fun _ _ => kem.encaps, fun v s c => kem.decaps (v.ring s).dk c⟩
/-- The means on the tables, with these capsules. -/
def Caps.means (w : Caps L kem) : Means L kem (Spot.Ans (L := L) (CT := kem.CT)) :=
  { tabled call with wrap := w.wrap, unwrap := fun v s c => pure (w.unwrap v s c) }
theorem own_means : (Caps.own : Caps L kem).means = tabled call := rfl
/-- The stores with more events in the log. -/
def more (v : Vault L kem) (n : List (Event L kem.CT)) : Vault L kem := { v with log := n ++ v.log }
section
variable (g : Table L kem) (w : Caps L kem) (v : Vault L kem) (s : Seat L) (u : Under kem.CT) (k : Key) (x : PrfIn kem.CT)
/-- The value at x under the key k with the name r, or in the public table. -/
def worth (r : Option (Label L kem.CT)) : x.Ans := (spot v.Inner k x r).2 (g (spot v.Inner k x r).1)
/-- The name under which the machine s finds the value, the value, and the events of this read. -/
def aim : Option (Label L kem.CT) := ((v.label s u).filter v.Hidden).or (v.shown k x)
def peek : x.Ans := worth g v k x (aim v s u k x)
def marks : List (Event L kem.CT) := match v.label s u with
  | some h => if v.Hidden h then (if x matches .coinKey .. then [] else [.used h k x true]) else [.asked k x, .used h k x false]
  | none => [.asked k x]
theorem eval_ask : eval g (v.ask w.means k x) = (worth g v k x (v.shown k x), more v [.asked k x]) := by
  rw [Vault.ask, eval_map]
  rcases v.shown k x with _ | h
  · rfl
  · exact congrArg (·, _) ((congrArg (eval g) (secret_eq v h k x)).trans (eval_map ..))
theorem eval_prf (ek) : eval g (supply w.means s ek (.prf u k x) v) = (peek g v s u k x, more v (marks v s u k x)) := by
  simp only [supply, Vault.read, peek, aim, marks]
  rcases v.label s u with _ | h
  · simp only [eval_map, eval_ask]; rfl
  · by_cases o : v.Hidden h
    · simp only [o, if_true, eval_map, Option.filter, decide_true, Option.some_or]
      refine Prod.ext ((congrArg (eval g) (secret_eq v h k x)).trans (eval_map ..)) ?_
      cases x <;> rfl
    · simp only [o, if_false, eval_map, eval_ask, Option.filter, decide_false]; rfl
end
/-- Events that change no name and show no key. -/
def Quiet (v : Vault L kem) (n : List (Event L kem.CT)) : Prop := ∀ e ∈ n, match e with
  | .used h _ _ true => v.Hidden h | .wrapped .. => False | _ => True
section
variable {g : Table L kem} {v : Vault L kem} {n n' : List (Event L kem.CT)} {s : Seat L} {u : Under kem.CT} {k : Key} {x : PrfIn kem.CT}
theorem more_more : more (more v n) n' = more v (n' ++ n) := by simp only [more, List.append_assoc]
theorem quiet_marks : Quiet v (marks v s u k x) := fun e m => by
  unfold marks at m
  split at m
  · split at m
    · split at m <;> simp at m; subst m; assumption
    · simp at m; rcases m with rfl | rfl <;> trivial
  · simp at m; subst m; trivial
theorem Quiet.append (a : Quiet v n) (b : Quiet v n') : Quiet v (n ++ n') := fun e m => (List.mem_append.1 m).elim (a e) (b e)
theorem Quiet.shown (a : Quiet v n) : (more v n).shown k x = v.shown k x := by
  refine (List.findSome?_append ..).trans ?_
  rw [List.findSome?_eq_none_iff.2 fun e m => ?_]
  · rfl
  have := a e m
  split
  · exact if_neg fun z => z.2.2 this
  · rfl
theorem Quiet.label (a : Quiet v n) : (more v n).label s u = v.label s u := by
  rcases u with _ | _ | _ | c | _ <;> try rfl
  refine (List.findSome?_append ..).trans ?_
  rw [List.findSome?_eq_none_iff.2 fun e m => ?_]
  · rfl
  have := a e m
  split
  · exact this.elim
  · rfl
theorem Quiet.peek (a : Quiet v n) : peek g (more v n) s u k x = peek g v s u k x := by
  simp only [Rare.peek, aim, a.shown, a.label]; rfl
theorem Quiet.marks (a : Quiet v n) : marks (more v n) s u k x = marks v s u k x := by
  simp only [Rare.marks, a.label]; rfl
end

/-! ## The calls of a machine -/
variable (F : Prims E L kem.CT) (g : Table L kem) (w : Caps L kem) (v : Vault L kem) (s : Seat L) (ek : Seat L → kem.EK)
/-- The key that a name of a place in the store stands for. -/
def keyAt (r : Ring kem) : Under kem.CT → Key | .hk => r.hk | .held j => r.held j | .made n k => r.made n k | _ => 0
/-- The place of the key for coins, and that of a pair key. -/
def coinAt (me : Number) : Under kem.CT := if me.val < 128 then .held s.2 else .hk
def refAt : Ref → Under kem.CT | .held j => .held j | .made r k => .made r k
/-- The value and the events of a read at a place of the store. -/
def look (u : Under kem.CT) (x : PrfIn kem.CT) : x.Ans := peek g v s u (keyAt (v.ring s) u) x
def trace (u : Under kem.CT) (x : PrfIn kem.CT) : List (Event L kem.CT) := marks v s u (keyAt (v.ring s) u) x
/-- The input on the own capsule c and the capsule got, for the direction from a to b. -/
def half (me k : Number) (tid : Digest) (c got : kem.CT) (a b : Number) : PrfIn kem.CT :=
  .pair a b tid (if me < k then c else got) (if me < k then got else c)
/-- The new capsule with its secret. -/
def capsule (me : Number) (fresh : Seed) (k : Number) (tid : Digest) (d : Seat L) : kem.CT × Key :=
  w.wrap (more v (trace v s (coinAt s me) (.capsule me fresh k tid))) d (if d ∈ v.fallen then ek d else v.keys d)
    (look g v s (coinAt s me) (.capsule me fresh k tid))
/-- The secret of the capsule got. -/
def opened (r : ℕ) (me k : Number) (tid : Digest) (got : kem.CT) (y : kem.CT × Key) : Key :=
  w.unwrap (more v (marks v s (.sent r k y.1) y.2 (half me k tid y.1 got me k))) s got
/-- The stored pair keys of a new share, and the events of their reads. -/
def pairs (r : ℕ) (rid : Digest) (j : Party) : Key :=
  if j = s.2 then 0 else look g v s (.made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j))
def stored (r : ℕ) (rid : Digest) : List (Event L kem.CT) := (List.finRange 128).reverse.flatMap fun j =>
  if j = s.2 then [] else trace v s (.made r (newNo j)) (.stored rid (min s.2 j) (max s.2 j))
/-- The reply. -/
def said : (x : KeyCall L kem.CT) → x.Ans
  | .sign j x => look g v s (.held j) (.base x)
  | .draw me fresh d view => look g v s (coinAt s me) (.draw me fresh d view)
  | .send _ me fresh k tid d => (capsule g w v s ek me fresh k tid d).1
  | .link .. | .keep .. => ()
  | .point r me k rid pad => look g v s (.made r k) (.point rid (min me k) (max me k) pad)
  | .tag ref x => look g v s (refAt ref) (.tag x)
  | .test ref x t => decide (look g v s (refAt ref) (.tag x) = t)
/-- The events of the reads and of the capsule, newest first. -/
def logged : KeyCall L kem.CT → List (Event L kem.CT)
  | .sign j x => trace v s (.held j) (.base x)
  | .draw me fresh d view => trace v s (coinAt s me) (.draw me fresh d view)
  | .send _ me fresh k tid d => let y := capsule g w v s ek me fresh k tid d
      .wrapped y.1 y.2 s d (d ∉ v.fallen) :: trace v s (coinAt s me) (.capsule me fresh k tid)
  | .link r me k tid got => ((v.ring s).sent r k).elim [] fun y =>
      marks v s (.got got) (opened w v s r me k tid got y) (half me k tid y.1 got k me) ++
        marks v s (.sent r k y.1) y.2 (half me k tid y.1 got me k)
  | .point r me k rid pad => trace v s (.made r k) (.point rid (min me k) (max me k) pad)
  | .tag ref x | .test ref x _ => trace v s (refAt ref) (.tag x)
  | .keep r rid handle share N => trace v s .hk (.coinKey handle (record F s.2 share N (pairs g v s r rid))) ++ stored v s r rid
/-- The new store. -/
def ringed : KeyCall L kem.CT → Ring kem
  | .send r me fresh k tid d => { v.ring s with sent := put (v.ring s).sent r k (some (capsule g w v s ek me fresh k tid d)) }
  | .link r me k tid got => ((v.ring s).sent r k).elim (v.ring s) fun y => { v.ring s with
      sent := put (v.ring s).sent r k none
      made := put (v.ring s).made r k (xor (peek g v s (.sent r k y.1) y.2 (half me k tid y.1 got me k))
        (peek g v s (.got got) (opened w v s r me k tid got y) (half me k tid y.1 got k me))) }
  | .keep r rid handle share N => { v.ring s with
      held := update (pairs g v s r rid) s.2 (look g v s .hk (.coinKey handle (record F s.2 share N (pairs g v s r rid)))) }
  | _ => v.ring s
theorem eval_serve_bind {Q Z σ β : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (p : Prog Q R α) (f : α → Prog Q R β) (t : σ) :
    eval g ((p >>= f).serve h t) = eval g ((f (eval g (p.serve h t)).1).serve h (eval g (p.serve h t)).2) := by
  rw [serve_seq, eval_bind]
/-- A read of the PRF, as a need of a store. -/
def need (u : Under kem.CT) (k : Key) (x : PrfIn kem.CT) : Prog (Need L kem.CT) Need.Ans x.Ans := call (Need.prf u k x)
theorem eval_need (u k x) : eval g ((need u k x).serve (supply w.means s ek) v) = (peek g v s u k x, more v (marks v s u k x)) :=
  (congrArg (eval g) (serve_call ..)).trans (eval_prf ..)
theorem eval_pairs {N : ℕ} (c : Fin N → Prop) [DecidablePred c] (u : Fin N → Under kem.CT) (k : Fin N → Key) (rid) (a b : Fin N → Party) {n} (q : Quiet v n) :
    eval g (Prog.serve (supply w.means s ek) (each N fun j => if c j then pure (0 : Key) else need (u j) (k j) (.stored rid (a j) (b j))) (more v n)) =
      (fun j => if c j then 0 else peek g v s (u j) (k j) (.stored rid (a j) (b j)),
        more v (((List.finRange N).reverse.flatMap fun j => if c j then [] else marks v s (u j) (k j) (.stored rid (a j) (b j))) ++ n)) := by
  induction N generalizing n with
  | zero => exact Prod.ext (funext fun i => i.elim0) rfl
  | succ N ih =>
    have o : eval g (Prog.serve (supply w.means s ek) (if c 0 then pure (0 : Key) else need (u 0) (k 0) (.stored rid (a 0) (b 0))) (more v n)) =
        (if c 0 then 0 else peek g v s (u 0) (k 0) (.stored rid (a 0) (b 0)),
          more v ((if c 0 then [] else marks v s (u 0) (k 0) (.stored rid (a 0) (b 0))) ++ n)) := by
      split
      · rfl
      · exact (eval_need ..).trans (by rw [q.peek, q.marks, more_more])
    rw [each_succ, eval_serve_bind, o, eval_serve_bind, ih _ _ _ _ _ (Quiet.append (by split; exacts [nofun, quiet_marks]) q)]
    refine Prod.ext (funext fun i => by cases i using Fin.cases <;> rfl) ?_
    simp [List.finRange_succ, List.flatMap_map, ← List.map_reverse]
theorem quiet_stored (r rid) : Quiet v (stored v s r rid) := fun e m => by
  obtain ⟨j, -, m⟩ := List.mem_flatMap.1 m
  split at m; exacts [absurd m List.not_mem_nil, quiet_marks e m]
theorem eval_store (x : KeyCall L kem.CT) : eval g ((store F s.2 x (v.ring s)).serve (supply w.means s ek) v) =
    ((said g w v s ek x, ringed F g w v s ek x), more v (logged F g w v s ek x)) := by
  have coin (me : Number) (x : PrfIn kem.CT) : (if me.val < 128 then fun x => call (R := Need.Ans (L := L)) (Need.prf (.held s.2) ((v.ring s).held s.2) x)
      else fun x => call (R := Need.Ans) (Need.prf .hk (v.ring s).hk x)) x = need (coinAt s me) (keyAt (v.ring s) (coinAt s me)) x := by
    by_cases o : me.val < 128 <;> simp only [coinAt, o, if_true, if_false] <;> rfl
  have one {β : Type} (u x) (f : PrfIn.Ans x → β) : eval g ((f <$> need u (keyAt (v.ring s) u) x).serve (supply w.means s ek) v) =
      (f (look g v s u x), more v (trace v s u x)) := by rw [serve_map, eval_map, eval_need]; rfl
  rcases x with ⟨j, x⟩ | ⟨me, fresh, d, view⟩ | ⟨r, me, fresh, k, tid, d⟩ | ⟨r, me, k, tid, got⟩ | ⟨r, me, k, rid, pad⟩ | ⟨ref, x⟩ | ⟨ref, x, t⟩ |
    ⟨r, rid, handle, share, N⟩
  · exact one (.held j) (.base x) _
  · simp only [store, coin]; exact one _ (.draw me fresh d view) _
  · simp only [store, coin]
    exact (eval_serve_bind g _ (need _ _ (.capsule me fresh k tid)) ..).trans (by rw [eval_need]; rfl)
  · simp only [store, said, ringed, logged]
    rcases (v.ring s).sent r k with _ | ⟨c, mine⟩
    · rfl
    refine (eval_serve_bind g _ (need (.sent r k c) mine (half me k tid c got me k)) ..).trans ?_
    rw [eval_need]
    refine (eval_serve_bind g _ (need (.got got) (opened w v s r me k tid got (c, mine)) (half me k tid c got k me)) ..).trans ?_
    rw [eval_need, quiet_marks.peek, quiet_marks.marks, more_more]; rfl
  · exact one (.made r k) (.point ..) _
  · cases ref; exacts [one (.held _) (.tag x) _, one (.made ..) (.tag x) _]
  · cases ref; exacts [one (.held _) (.tag x) _, one (.made ..) (.tag x) _]
  · refine (eval_serve_bind ..).trans ?_
    have := eval_pairs g w v s ek (· = s.2) (fun j => .made r (newNo j)) (fun j => (v.ring s).made r (newNo j)) rid (min s.2) (max s.2) (n := []) nofun
    rw [List.append_nil] at this
    erw [this]
    refine (congrArg (eval g) (serve_map ..)).trans ((eval_map ..).trans ?_)
    erw [eval_need, (quiet_stored v s r rid).peek, (quiet_stored v s r rid).marks, more_more]; rfl
/-- The reply and the stores after a call. -/
def turn : (x : Door L kem) → Vault L kem → x.Reply × Vault L kem
  | .key s ek x, v => (said g w v s ek x, v.after (more v (logged F g w v s ek x)) s (ringed F g w v s ek x) x)
  | .ask k x, v => (worth g v k x (v.shown k x), more v [.asked k x])
  | .fall s share, v => (v.start s, { more v ((v.origin s).elim [] fun o =>
      [.used (.hk s) (v.ring s).hk (.coinKey o.2.1 (record F s.2 share o.2.2 (v.ring s).held)) true]) with fallen := insert s v.fallen })
  | .join rid b, v => ((), v.join rid b)
  | .pick keys, v => let r s := picked (· ∈ v.fallen) keys s (v.start s); ((), { v with ring := r, start := r })
theorem eval_stores (x v) : eval g (stores F w.means x v) = turn F g w x v := by
  rcases x with _ | _ | ⟨s, _⟩ | _ | _
  · rw [stores, eval_map, eval_store]; rfl
  · exact eval_ask ..
  · simp only [stores, turn]; cases v.origin s <;> rfl
  all_goals rfl
theorem noDraw_stores (x v) : NoDraw (stores F w.means x v) := by
  have sec (v : Vault L kem) (h k x) : NoDraw (w.means.secret v h k x) :=
    (secret_eq v h k x).symm ▸ noDraw_map _ (noDraw_call _)
  have ask (v : Vault L kem) (k x) : NoDraw (v.ask w.means k x) := noDraw_map _ (by
    cases v.shown k x; exacts [noDraw_call _, sec ..])
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _
  · refine noDraw_map _ (noDraw_serve ?_ (fun y v => ?_) _)
    · rcases x with _ | _ | _ | _ | _ | ⟨_ | _, _⟩ | ⟨_ | _, _, _⟩ | _ <;> simp only [store]
      case link => cases (v.ring s).sent _ _; exacts [trivial, fun _ _ _ => trivial]
      case keep => exact noDraw_bind (noDraw_each fun j => by split; exacts [trivial, noDraw_call _]) fun _ => noDraw_map _ (noDraw_call _)
      case send => split <;> exact fun _ _ => trivial
      case draw => split <;> exact fun _ => trivial
      all_goals exact fun _ => trivial
    · rcases y with _ | _ | _
      · simp only [supply, Vault.read]
        split
        · split; exacts [noDraw_map _ (sec ..), noDraw_map _ (ask ..)]
        · exact noDraw_map _ (ask ..)
      all_goals trivial
  · exact ask ..
  all_goals trivial
/-- The new events of a call, newest first. -/
def news : Door L kem → Vault L kem → List (Event L kem.CT)
  | .key s ek x, v => (match x with
      | .keep r rid _ share N => [.recorded (.record share fun j => if j.val < N then some (if j = s.2 then 0 else pairs g v s r rid j) else none)]
      | _ => []) ++ logged F g w v s ek x
  | .ask k x, _ => [.asked k x]
  | .fall s share, v => (v.origin s).elim [] fun o => [.used (.hk s) (v.ring s).hk (.coinKey o.2.1 (record F s.2 share o.2.2 (v.ring s).held)) true]
  | _, _ => []
theorem turn_log (x v) : (turn F g w x v).2.log = news F g w x v ++ v.log := by
  rcases x with ⟨s, ek, x⟩ | _ | _ | _ | _ <;> try rfl
  cases x <;> try rfl
  · simp only [turn, Vault.after]; split <;> rfl
  · simp only [turn, Vault.after, news, ringed, Vault.note, more, List.cons_append, List.nil_append]
    congr 3; funext j; by_cases o : j = s.2 <;> simp [o]
end Graupel.Reshare.Moves.Rare
