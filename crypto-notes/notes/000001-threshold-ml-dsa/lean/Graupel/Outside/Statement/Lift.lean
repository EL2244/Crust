import Graupel.Outside.Statement.Game
/-! # Outside evaluators: the reductions

lift is the adversary B against Graupel's game. toVouchers plays the game with all vouchers made and tested
below it, and toCollision plays it and searches the inputs of the hash. Each runs the adversary once. -/
noncomputable section
namespace Graupel.Outside.Form
open Classical Finset Function Common Common.Threshold
variable (Λ : Form) (D : Finset Member) (C : Finset Party) {Z : Type} {R : Z → Type}

/-! ## The adversary against the base -/
/-- What B keeps of the bytes that one signer has sent and received, by run or by batch. -/
structure Seen where
  (task : ℕ → Task) (list : ℕ → ByParty Digest) (bound : ℕ → Digest) (bodies : Digest → Bodies)
  (request : ℕ → Finset Party × Digest × Finset Attempt × Bytes) (live : ℕ → ByAttempt Pick)
def Seen.empty : Seen :=
  ⟨fun _ => ⟨∅, 0⟩, fun _ _ => none, 0, fun _ _ => (0, fun _ => none), fun _ => (∅, 0, ∅, []), fun _ _ => none⟩
/-- B notes each step that went through. -/
def Seen.after (v : Seen) (r : ℕ) (live : ByAttempt Pick) : Command types ⊕ Input → Option (Output × List (Note types)) → Seen
  | .inl (.other (.inl t)), some (.coinCommitment _, _) => { v with task := update v.task r t }
  | .inr (.coinCommitments L), some (.coinOpener _, _) => { v with list := update v.list r L }
  | _, some (.commitments rid _, _) => { v with bound := update v.bound r rid }
  | .inr (.bodies x), some (.done, _) => { v with bodies := update v.bodies (v.bound r) x }
  | .inl (.sign ⟨_, S, msg, .inr (rid, I)⟩), some (.openers .., _) => { v with request := update v.request r (S, rid, I, msg) }
  | _, some (.valueShares _, _) => { v with live := update v.live r live }
  | _, _ => v
variable {Λ} in
/-- B makes the added tests of the light signer i itself. If they pass, it hands on the message x without the added fields.
If they fail, it hands on an empty list, which ends the batch in the base. The second part holds the picks of step R2. -/
def check (table : Table) (i : Party) (v : Seen) (r : ℕ) (x : Input) (y : Λ.Added) : Λ.Code (Input × ByAttempt Pick) :=
  match x with
  | .coinOpeners o => do
    let t := v.task r; let L := v.list r
    let tid ← up (Graupel.hash (.task (← up (Graupel.hash (.sharing table.toPublished Λ.T Λ.N))) t))
    up (toss t tid L o) >>= fun
      | none => pure (x, fun _ => none)
      | some coin => do
        let ok ← blocksPass i t (← up (Graupel.hash (.batch tid L coin))) y
        pure (if ok then x else .coinOpeners fun _ => none, fun _ => none)
  | .openers o => if Λ.lists.ahead then pure (x, fun _ => none) else do
    let (S, rid, I, msg) := v.request r
    let μ ← up (digest shake table.pk msg)
    let c ← up (picks table.A S rid μ (v.bodies rid) (fun a => if a ∈ I then some () else none) o)
    let live a := (c a).join.join
    let ok ← ctsPass (fun a => (live a).map fun k => .value rid a k.1) y
    pure (if ok then x else .openers fun _ _ => none, live)
  | .values v' => if Λ.lists.ahead then pure (x, fun _ => none) else do
    let now a := do pure (← v.live r a, ← v' a)
    let ok ← ctsPass (fun a => (now a).map fun k => .verdict (v.request r).2.1 a k.1.1 k.2) y
    pure (if ok then x else .values fun _ => none, fun _ => none)
  | _ => pure (x, fun _ => none)
/-- B's first stage: the deal for vouchers, with the table of G that it leaves. The entries are the free string. -/
abbrev Stage := Λ.W.Dealt × ((z : G) → Option z.Ans)
def stage : PMF Λ.Stage := lawWith (Env.random G.dist).answer Λ.W.deal fun _ => none
/-- The moves of Graupel's game under the name x, and B's own calls of G. -/
abbrev Below (x : Λ.W.Entries) := Prog (Move (Graupel.scheme (Λ.named x) Λ.T Λ.N) ⊕ G) (Two Move.Reply G.Ans)
/-- B's answers. It holds all records k for vouchers, and plays the honest evaluators on the public data. -/
def lifting (k : Λ.W.Dealt) (table : Table) : (x : Move (Λ.scheme D)) → (Party → Seen) × List (Hashed Λ.V Λ.W.Entries) →
    Λ.Below k.1 (x.Reply × (Party → Seen) × List (Hashed Λ.V Λ.W.Entries)) :=
  let ora (z : Oracle) : Λ.Below k.1 z.Ans := call (Sum.inl (Move.oracle z))
  let box (c : Λ.W.Use) : Λ.Below k.1 c.Ans := (Λ.W.answer k c).via fun z => call (Sum.inr z)
  let send (i r x live) (u : (Party → Seen) × _) : Λ.Below k.1 _ :=
    (fun y => (y, update u.1 i ((u.1 i).after r live x y), u.2)) <$> call (Sum.inl (Move.step i r x))
  fun
  | .oracle (.inl z), u => (·, u) <$> ora z
  | .oracle (.inr z), u => (·, u) <$> call (Sum.inr z)
  | .step i r (.inl c), u => send i r (.inl c) (fun _ => none) u
  | .step i r (.inr (x, y)), u => if i ∈ Λ.light then
      (check table i (u.1 i) r x y).via (Λ.calls ora (fun c => box (.test c.1 i c.2.1 c.2.2)) k.1 0) >>= fun z =>
        send i r (.inr z.1) z.2 u
    else send i r (.inr x) (fun _ => none) u
  | .corrupt _, u => pure (none, u)
  | .ideal c x, u => if ∀ i ∈ c, i ∈ C then (fun y => (some y.1, u.1, y.2)) <$>
      Λ.serve D ora box (Λ.W.shown (· ∈ D) (· ∈ C) k) (· ∈ C) c x u.2
    else pure (none, u)
/-- The adversary B against Graupel's game, after its first stage ω. -/
def lift (ω : Λ.Stage) (A : Λ.Adversary D) : Graupel.Adversary (Λ.named ω.1.1) Λ.T Λ.N := fun y =>
  Prod.fst <$> (Prod.fst <$> (A (y.1, fun i => (y.2 i).map (State.first Λ ω.1.1))).serve (Λ.lifting D C ω.1 y.1)
    (fun _ => .empty, [])).serve (keeps G.dist) ω.2

/-! ## False vouchers -/
/-- The game's answers, where box makes and tests vouchers and answers G. -/
def hosting (ora : (z : Oracle) → Prog Z R z.Ans) (box : (c : Λ.W.Use) → Prog Z R c.Ans) (seen : Λ.W.Shown) :
    (x : Move (Λ.scheme D)) → Log (Λ.scheme D) × (Party → Λ.State) × List (Hashed Λ.V Λ.W.Entries) →
      Prog Z R (x.Reply × Log (Λ.scheme D) × (Party → Λ.State) × List (Hashed Λ.V Λ.W.Entries))
  | .oracle (.inl z), g => (·, g) <$> ora z
  | .oracle (.inr z), g => (·, g) <$> box (.label z)
  | .step i r x, (w, s, l) =>
    if ¬ w.Corrupt i ∧ (Λ.model D).allows w i r x ∧ (x.isLeft → ∀ t, ¬ w.Started i r t) then
      (fun y => (some (y.1, notes y.1), w.add (.step i r x y.1 (notes y.1)), update s i y.2, l)) <$> (Λ.move i r x (s i)).via
        (Λ.calls ora (fun c => box (.test c.1 i c.2.1 c.2.2)) (s i).entries (s i).base.secrets.keys)
    else pure (none, w, s, l)
  | .corrupt _, g => pure (none, g)
  | .ideal c x, (w, s, l) => if ∀ i ∈ c, w.Corrupt i then
      (fun y => (some y.1, w, s, y.2)) <$> Λ.serve D ora box seen w.Corrupt c x l
    else pure (none, w, s, l)
/-- The forger of vouchers. It deals Graupel's key, plays all honest machines and keeps Graupel's oracles as its own. -/
def toVouchers (A : Λ.Adversary D) : Λ.W.Forger := fun seen => aside Oracle.dist do
  let d ← (deal (Λ.named seen.1) Λ.T Λ.N).via fun z => call (Sum.inr z)
  let s (i : Party) := State.first Λ seen.1 (d.2 i)
  let _ ← (A (d.1, fun i => if i ∈ C then some (s i) else none)).serve
    (Λ.hosting D (fun z => call (Sum.inr z)) (fun c => call (Sum.inl c)) seen) (⟨d.1, C.toList.map .corrupt⟩, s, [])
  pure ()

/-! ## Collisions -/
abbrev Pair := Hashed Λ.V Λ.W.Entries × Hashed Λ.V Λ.W.Entries
/-- A pair of different inputs in the list with one hash. -/
def search (l : List (Hashed Λ.V Λ.W.Entries)) : Option Λ.Pair := (l ×ˢ l).find? fun x => x.1 ≠ x.2 ∧ Λ.hash x.1 = Λ.hash x.2
/-- A pair of inputs in the list that lie apart and have one hash. -/
def clash (l : List (Hashed Λ.V Λ.W.Entries)) : Option Λ.Pair := (l ×ˢ l).find? fun x => x.1.Apart x.2 ∧ Λ.hash x.1 = Λ.hash x.2
/-- The chance that B finds two inputs with one hash. -/
def collision (B : Closed (Option Λ.Pair)) : ℝ :=
  odds ((fun o => decide (∃ x ∈ o, x.1 ≠ x.2 ∧ Λ.hash x.1 = Λ.hash x.2)) <$> B)
/-- The reduction plays the game. It then evaluates each input on which a signer took bytes, and searches the inputs of the hash in
these evaluations, in the bytes and in the answers of honest evaluators. A request names its group key, so the search returns only
inputs that lie apart. Claim states its work. -/
def toCollision (A : Λ.Adversary D) : Closed (Option Λ.Pair) := aside dist <| Hop.lower do
  let r ← Λ.play D C A
  let own ← each 128 fun i => let s : Λ.State := r.2.1.state i
    s.took.mapM fun x => (·.1 ++ Λ.parts (x.2.map (·.block) id)) <$>
      (Λ.evaluate ⟨s.base.secrets.table.toPublished, Λ.T, Λ.N, Λ.lists, s.entries⟩ x.1).via fun z => call (Sum.inl z)
  pure (Λ.clash (r.2.1.shared.2 ++ (List.ofFn own).flatten.flatten))
/-- A collision of the base's hash under the name x, traced to the inputs behind it. -/
def trace (x : Λ.W.Entries) (o : Option (HashInput Λ.E × HashInput Λ.E)) : Option Λ.Pair :=
  let inputs (y : HashInput Λ.E) := Λ.outer x y :: match y with | .block b => Λ.parts (.inl b) | _ => []
  o.bind fun y => Λ.search (inputs y.1 ++ inputs y.2)
end Graupel.Outside.Form
