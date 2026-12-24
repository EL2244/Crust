import Graupel.Moves.Statement.Players
/-! # Graupel under adaptive corruption across resharing: from the real game to single attempts

The layer front runs an adversary of the real game on the requests for single attempts and for runs of resharing. It keeps
the log, the key stores with hidden keys, and the machines' cores. For a sharing of the key, 0 stands for the share, the
points, the shares of nonces and the openers of w, and each step on them is a request below. All other shares and runs it
holds itself, and it runs the parties' own code on them. At a corruption it gets the share from below, and it forms the
machine's history by running its earlier steps again. -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Common.Threshold Graupel.Proof
open Common (Layer)
open Graupel.Reshare.AfterKeygen (machines title)
open Graupel.Reshare.Moves.Wide (Setting Content Both)
open Graupel.Release (padInputs)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT β : Type}

/-! ## The parties' public work -/
/-- What this work calls: what a party's code calls, a request below, the note of an input of the PRF under a stored key,
and the stream of a point if its key is known. -/
inductive Chore (E : Evaluator) (L : Line) (CT : Type)
  | own (x : Ask E L CT) | below (x : Both E L) | touch (j : Party) (x : PrfInput) | known (r : ℕ) (me k : Number) (rid : Digest) (pad : Bool)
abbrev Chore.Ans : Chore E L CT → Type | own x => x.Ans | below x => x.Reply | touch .. => Unit | known .. => Option Point
abbrev Chores (E : Evaluator) (L : Line) (CT : Type) := Prog (Chore E L CT) Chore.Ans
def own (p : Reshare.Steps E L CT β) : Chores E L CT β := p.via fun x => call (Chore.own x)
def wide (x : Wide.Call E L) : Chores E L CT x.Reply := call (Chore.below (.inl x))
def hand (x : Deal.Call L) : Chores E L CT x.Reply := call (Chore.below (.inr x))
def touch (j : Party) (x : PrfInput) : Chores E L CT Unit := call (Chore.touch j x)
/-- Notes the pads of j with the other signers. -/
def pads (j : Party) (S : Finset Party) (k : Masked) (x : Context) : Chores E L CT Unit :=
  (S.erase j).sort.forM fun i => touch i (.pad (min j i) (max j i) k x)
/-- Runs f on each attempt that has an entry. -/
def along {γ : Type} (l : ByAttempt β) (f : Attempt → β → Chores E L CT (Option γ)) : Chores E L CT (ByAttempt γ) :=
  each 56 fun a => (l a).elim (pure none) (f a)
/-- Fixes w on the view W for each attempt, and then opens the signers' commitments. The rules refuse these requests
until all honest signers have taken the attempt on W. -/
def tidy (W : Content E L) : Chores E L CT Unit := do
  W.I.sort.forM fun a => wide (.settle W a)
  W.I.sort.forM fun a => W.t.signers.sort.forM fun k => wide (.unseal k W.toFixed a)
/-- The data of each machine's batches, and all attempts and views so far. -/
structure Notes (E : Evaluator) (L : Line) where
  (fixed : Seat L → Digest → Option (Wide.Fixed E L)) (tries : List (Party × Wide.Fixed E L × Attempt)) (views : List (Content E L))
/-- The step of Protocol on a state with no secret, where string is the fresh string, and c the
committee. Each step on the share, on coins or on commitments is a request below. Before it, the stores note each input
at which the party's code reads the PRF, where the input of step B1 stands for all coins of the batch (tagOf). -/
def thin (P : Setting E) (c : L.Place) (s : State E) (g : Notes E L) (r : ℕ) (x : Input) (string : Seed) :
    Chores E L CT (Output × State E × Notes E L) :=
  let j := s.secrets.id
  let refuse := pure (.refused, s, g)
  let stop := pure (.dropped, s.put r .idle, g)
  let drop (rid : Digest) := pure (.dropped, (s.put r .idle).store rid .dropped, g)
  match s.run r, x with
  | .idle, .start t => if j ∈ t.signers ∧ s.secrets.T ≤ #t.signers ∧ ∀ k ∈ t.signers, k.val < s.secrets.N then do
      let job : Wide.Job L := ⟨t, c, s.secrets.handle⟩
      touch j (.coins j string .coinOpener ⟨P.tid job, 0, 0⟩)
      (·.elim (.refused, s, g) fun y => (.coinCommitment y, s.put r (.coinCommitted t string (P.tid job) 0 y), g)) <$>
        wide (.coin j string job)
    else refuse
  | .coinCommitted t string tid _ y, .coinCommitments l => if On (· ∈ t.signers) l ∧ l j = some y then
      (fun o => (.coinOpener (o.getD 0), s.put r (.coinOpened t string tid (o.getD 0) l), g)) <$> wide (.reveal j string l) else stop
  | .coinOpened t string _ own _, .coinOpeners o => if ¬ (On (· ∈ t.signers) o ∧ o j = some own) then stop else
      wide (.toss j string o) >>= fun
      | none => stop
      | some B => let rid := B.rid P
        if (∀ b ∈ B.blocks, E.passes b) ∧ s.batch rid = none then do
          wide (.bind j string)
          let y ← along (fun a => B.blocks[a.val / 7]?) fun a b => do
            pads j t.signers .w ⟨rid, a, 0⟩; Option.map (b, ·) <$> wide (.fix j B a)
          pure (.commitments rid fun a => (y a).map (·.2), (s.put r (.bound rid)).store rid
            (.committed t fun a => (y a).map fun v => (⟨string, v.1, 0, 0⟩, v.2.1)), { g with
              fixed := update g.fixed (c, j) (update (g.fixed (c, j)) rid (some B))
              tries := (List.finRange 56).map (j, B, ·) ++ g.tries })
        else stop
  | .bound rid, .bodies x => match s.batch rid with
    | some (.committed t kept) =>
      if ∀ a, On (fun k => k ∈ t.signers ∧ t.Has a) (x a).2 ∧ (kept a).elim ((x a).1 = 0) fun v => (x a).2 j = some v.2 then
        pure (.done, (s.put r .idle).store rid (.ready t (P.F.hash (.bodies rid x)) x fun a => (kept a).map (·.1)), g)
      else drop rid
    | _ => refuse
  | .idle, .sign signers rid I msg => match s.batch rid, g.fixed (c, j) rid with
    | some (.ready t view x kept), some B => if signers = t.signers ∧ I.Nonempty ∧ ∀ a ∈ I, (kept a).isSome then do
        let μ ← (·.getD []) <$> wide (.ask j B x I msg); let W : Content E L := ⟨B, x, I, μ⟩
        tidy W
        (t.signers.erase j).sort.forM fun k => [j, k].forM fun l => touch k (.gate (min j k) (max j k) (W.view P) l)
        let y ← (·.getD (fun _ => none, fun _ => none)) <$> wide (.emit j W)
        pure (.openers (W.view P) y.1 y.2, (s.put r (.opened t rid (W.view P) μ x fun a => if a ∈ I then kept a else none)).store rid
          (.ready t view x fun a => if a ∈ I then none else kept a), { g with views := W :: g.views })
      else refuse
    | _, _ => refuse
  | .opened t rid view _ _ kept, .openers o => (g.fixed (c, j) rid).elim refuse fun B =>
      if ¬ s.Alive rid then refuse else if ¬ ∀ a, On (fun k => k ∈ t.signers ∧ (kept a).isSome) (o a) then drop rid else do
        let c ← along kept fun a _ => some <$> wide (.steer j B a o)
        if ∃ a, c a = some none then drop rid else
          let live a := do pure (← kept a, ← (c a).join.join)
          let view' := P.F.hash (.openers view o)
          (fun y => (.valueShares y, s.put r (.told t rid view' live), g)) <$> along live fun a k => do
            pads j t.signers .value ⟨view', a, P.F.hash (.ciphertext (E.valueAt j P.T k.1.block a.position k.2.2))⟩; wide (.tell j B a)
  | .told t rid view live, .values v' => (g.fixed (c, j) rid).elim refuse fun B =>
      if ¬ s.Alive rid then refuse else if ¬ On (fun a => (live a).isSome) v' then drop rid else
        (fun y => (.responseShares y, s.put r .idle, g)) <$> along live fun a k => do
          let z := padInputs P.F s.secrets (P.F.hash (.values view v')) a k ((v' a).getD 0)
          pads j t.signers .response z.2; pads j t.signers .lock z.1; wide (.close j B a v')
  | _, _ => refuse

/-- Rounds 3 to 7 of a run that moves a sharing of the key, on a state that holds 0 in place of the share and of the dealt
point. Naming the run, dealing, adding points, the list and the write of the new share are requests below. All tests and tags are those of
advance. -/
def lean (c : Core E L) (r : ℕ) (x : Msg CT) : Chores E L CT (Reply CT × Core E L) :=
  let stop := pure (.dropped, c.put r .idle)
  let known (o : Role L) (p : Party → Prop) (k : Party → Number) (rid : Digest) (pad : Party → Bool) : Chores E L CT (ByParty Point) :=
    each 128 fun i => if p i then call (Chore.known r o.me (k i) rid (pad i)) else pure none
  match c.runs r, x with
  | .joined o rid, .tags t => if 128 ≤ o.me.val then stop else do
      if ← own (o.heard r (fun k => o.q.Old k ∨ o.q.New k) rid .joined rid t) then do
        hand (.join rid o.q)
        let v ← known o (·.val < L.n o.q.new) newNo rid (· ∉ low (L.t o.q.new))
        let y ← hand (.deal rid o.me.party o.fresh v)
        (fun d => (.points (y.getD fun _ => none) d, c.put r .idle)) <$> own (o.tags r o.q.New rid .dealt rid)
      else stop
  | .joined o rid, .points x t => let near := o.me.party ∈ low (L.t o.q.new)
    if 128 ≤ o.me.val ∧ On (fun j => j ∈ o.q.signers ∧ ¬ near) x then do
      if ← own (o.heard r o.q.Old rid .dealt rid t) then do
        let v ← known o (· ∈ o.q.signers) oldNo rid fun _ => ¬ near
        hand (.add rid o.me.party x v)
        (fun b => (.bytes b, c.put r (.added o rid 0 b))) <$> own (keys (.draw o.me o.fresh .bytes rid))
      else stop
    else stop
  | .weighed o rid view _ w, .tags t => do
      if ← own (o.heard r o.q.New rid .weights view t) then
        (fun y => (.list (y.getD 0), c.put r (.listed o rid view 0 (y.getD 0)))) <$> hand (.list rid o.me.party w)
      else stop
  | .listed o rid .., .lists _ => own (advance c r x) >>= fun y => match y.1, y.2.held with
      | .stored _, some s => (fun _ => y) <$> hand (.keep rid o.me.party s.secrets.handle)
      | _, _ => pure y
  | _, _ => own (advance c r x)
/-- The name of the run, once it has one, with the party's number. -/
def named : Stage L → Option (Digest × Number)
  | .joined o d | .added o d .. | .weighed o d .. | .listed o d .. => some (d, o.me) | _ => none
variable (F : Prims E L kem.CT) (S : Source)
/-- One step of a machine. Steps on a share of a sharing of the key, or in a run that moves one, are those above. All other
steps run the party's own code. -/
def slim (c : Core E L) (f : Marks L) (g : Notes E L) (r : ℕ) (x : Input' L kem) (string : Seed) :
    Chores E L kem.CT ((Output ⊕ Reply kem.CT) × Core E L × Notes E L) :=
  let plain := (fun y => (y.1, y.2, g)) <$> own (fed string (c.step r x))
  match action c x, c.held, named (c.runs r) with
  | some (.sign x), some s, _ => if f.holds c.seat then (fun y => (.inl y.1, { c with held := some y.2.1 }, y.2.2)) <$>
      thin ⟨F.base, c.table⟩ c.seat.1 s g r x string else plain
  | some (.msg x), _, some (rid, me) => if f.of c.seat me rid then (fun y => (.inr y.1, y.2, g)) <$> lean c r x else plain
  | _, _, _ => plain
/-- The requests for the corruption of the machine s, which give its share. -/
def falling (g : Notes E L) (s : Seat L) (past : Past L kem) : Chores E L kem.CT RQ := do
  let tries := g.tries.filter (·.2.1.t.c = s.1)
  let share ← (·.getD 0) <$> wide (.mark s)
  past.forM fun y => wide (.bare s.2 y.2.2.1)
  tries.forM fun y => wide (.unseal s.2 y.2.1 y.2.2)
  (g.views.filter (·.t.c = s.1)).forM tidy
  tries.forM fun y => [Masked.w, .value, .response, .lock].forM fun k => wide (.sync y.1 y.2.1 y.2.2 k)
  wide .finish
  pure share

/-! ## The layer -/
/-- The layer's private oracles: the tables of the stores, and the oracle of the weights. -/
abbrev Side (L : Line) (CT : Type) := Own L CT ⊕ Digest × ByParty Digest
abbrev Side.Ans : Side L CT → Type := Two Own.Ans fun z => Oracles.Ans (.inr z)
variable (E L kem) in
/-- Programs that make requests below and call these oracles. -/
abbrev Lower := Prog (Both E L ⊕ Side L kem.CT) (Two Both.Reply Side.Ans)
def below (x : Both E L) : Lower E L kem x.Reply := call (Sum.inl x)
/-- The means of the stores. A value in the tables of signing or of resharing is read below. -/
def relayed : Means L kem (Two (Both.Reply (E := E) (L := L)) (Side.Ans (L := L) (CT := kem.CT))) :=
  let own (z : Own L kem.CT) : Lower E L kem z.Ans := call (Sum.inr (Sum.inl z))
  means (fun k x => own (.inl (.inl k, x))) (secret (fun c x => below (.inl (.read c x))) (fun
    | .inl (rid, j, i) => (·.getD 0) <$> below (.inr (.point rid j i))
    | .inr (s, rid, fresh) => (·.getD 0) <$> below (.inr (.blinds s rid fresh))) own)
/-- The oracles of signing are those of the game below. -/
def relay : (z : Oracles) → Lower E L kem z.Ans | .inl z => below (.inl (.ora z)) | .inr z => call (Sum.inr (Sum.inr z))
def querying : (z : Query kem.CT) → Vault L kem → Lower E L kem (z.Ans × Vault L kem)
  | .inl z, v => (·, v) <$> relay z
  | .inr z, v => v.ask relayed z.1 z.2
/-- The chores of the machine s. An input under a hidden key is logged. Under a known key, a new input is read from the
public table, and its value is given below. -/
def doing (s : Seat L) (ek : Seat L → kem.EK) (holds : Bool) :
    (x : Chore E L kem.CT) → Vault L kem → Lower E L kem (x.Ans × Vault L kem)
  | .own (.oracle z), v => (·, v) <$> relay z
  | .own (.hash x), v => pure (F.hash x, v)
  | .own (.key x), v => stores F relayed (.key s ek x) (match x with | .point _ me _ rid _ => v.join rid (holds ∧ me.val < 128) | _ => v)
  | .below x, v => (·, v) <$> below x
  | .touch j x, v => let k := (v.ring s).held j
      match (v.label s (.held j)).filter v.Hidden, v.shown k (.base x) with
      | some h, _ => pure ((), v.note (.used h k (.base x) true))
      | none, some _ => pure ((), v)
      | none, none => (relayed (E := E)).pub k (.base x) >>= fun y => (·, v) <$> below (.inl (.give s.1 x y))
  | .known r me k rid pad, v =>
      (v.join rid (holds ∧ me.val < 128)).read relayed s (.made r k) ((v.ring s).made r k) (.point rid (min me k) (max me k) pad) (fun _ => pure none) some
/-- The log, the list of keys, the cores at the change and now, with no secret of a sharing of the key, the inputs, the marks,
the notes and the stores. -/
structure Holding where
  (log : Log (scheme F)) (roll : Roll L kem) (start core : Seat L → Core E L) (past : Seat L → Past L kem) (marks : Marks L)
  (notes : Notes E L) (vault : Vault L kem)
/-- The core with this share, if it holds one. -/
def withShare (c : Core E L) (share : RQ) : Core E L := { c with held := c.held.map fun s => { s with secrets.share := share } }
/-- The answers to the adversary's moves. They meet the same tests on the log as in the real game. A corruption that reaches
the threshold of its committee makes none of the requests of falling. show hides what a corruption does not show before the change. -/
def fronting («show» : Machine E L kem × List (Machine E L kem) → Machine E L kem × List (Machine E L kem)) :
    (x : Move (scheme F)) → Holding F → Lower E L kem (x.Reply × Holding F)
  | .oracle z, g => (fun r => (r.1, { g with vault := r.2 })) <$> querying z g.vault
  | .step i run x, g => if Steps F g.log i run x then do
      let roll := g.roll.after g.log.Corrupt (.inr (told x)); let string ← sample (unif Seed)
      let y ← (slim F (knowing F roll.1 (g.core i)) g.marks g.notes run x string).serve
        (doing F i roll.1 (g.marks.holds i)) g.vault
      let r := (y.1.1, notes g.log.pub.1.pk y.1.1)
      pure (some r, { g with
        log := g.log.add (.step i run x r.1 r.2), roll := roll, core := update g.core i y.1.2.1
        past := update g.past i ((run, x, string, roll.1) :: g.past i), marks := g.marks.after (g.core i) run r.1
        notes := y.1.2.2, vault := y.2 })
    else pure (none, g)
  | .corrupt i, g => if ¬ g.log.Corrupt i then do
      let share ← if #{j | g.log.Corrupt (i.1, j)} + 1 < L.t i.1 then
        (falling g.notes i (g.past i)).serve (doing F i g.roll.1 false) g.vault else pure (0, g.vault)
      let ring ← stores F relayed (.fall i (if g.marks.holds i then share.1 else shareOf (g.core i))) share.2
      let h ← (history F (withShare (g.start i) share.1, ring.1) (g.past i)).serve querying ring.2
      pure (some («show» h.1), { g with log := g.log.add (.corrupt i), vault := h.2 })
    else pure (none, g)
  | .ideal c x, g => let r := enrol F g.log c x g.roll; pure (r.1, { g with roll := r.2 })
def before : (x : Move (scheme F)) → Holding F → Lower E L kem (x.Reply × Holding F)
  | .step .., g => pure (none, g)
  | x, g => fronting F bare x g
/-- **From the real game to single attempts.** The layer makes the ML-KEM keys and the stores itself, and reads A and the
uniform halves of the table by three oracle calls. At the change it enters the picked keys, makes cores with no secret on
the changed table, and sends the name of the first sharing below. It passes a forgery on if it has at most 55 hints and the
committees of the key are fit. -/
def front : Layer (Table × (Seat L → kem.EK)) (Replies F S) (Bytes × Sig) (Wide.Public engine) (Wide.Asked E L S) Wide.Output :=
  let name (d : Change) (t : Table) := F.hash (title d.handle (d.table t))
  Adaptive.After.staged (laws Own.law fun z => Oracles.dist (.inr z)) (fun x g => (fronting F id x g).via Adaptive.After.widen)
    (fun f g => pure (if weight f.2.h ≤ 55 ∧ Fit g.log then some f else none)) none
    (fun y => Prog.via Adaptive.After.widen do
      let k ← closed (rings L kem)
      let A ← relay (E := E) (.inl (.expandA y.rho)); let a ← relay (.inl (.halvesSk y.seed)); let a' ← relay (.inl (.halvesOk y.seed))
      let t := Table.above ⟨y, A, a, a'⟩; let c := machines F k.1 t 0 0
      pure ((t, k.1), (⟨⟨(t, k.1), []⟩, (k.1, ∅), c, c, fun _ => [], .start, ⟨fun _ _ => none, [], []⟩, .first k.1 k.2⟩ : Holding F)))
    (fun x g => (before F x g).via Adaptive.After.widen)
    (fun c g => (fun (r : Option IdealKeygen.Bodies) => (r.getD 0, { g with log := { g.log with pub := (fill (r.getD 0) g.log.pub.1, g.log.pub.2) } })) <$>
      call (Sum.inl (Sum.inr c)))
    fun d g => do
      let t := d.table g.log.pub.1; let c := machines F g.log.pub.2 t (name d g.log.pub.1) 0
      let v ← (stores F relayed (.pick d.keys) g.vault).via Adaptive.After.widen
      let _ ← call (Sum.inl (Sum.inl (Sum.inr (d, name d g.log.pub.1))))
      pure (true, { g with log := { g.log with pub := (t, g.log.pub.2) }, start := c, core := c, vault := v.2 })
end Graupel.Reshare.Moves
