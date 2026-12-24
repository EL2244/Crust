import Graupel.Outside.Statement.Signer
import Graupel.Statement.Release.Game
/-! # Outside evaluators: the game

The game is Graupel's (dealer, static corruption, 2 ^ 64 blocks, 2 ^ 60 attempts, classical calls of random oracles), with
light signers beside signers that evaluate. Honest evaluators keep no state between requests, so they stand here as one
resource that holds all records for vouchers. The adversary sends them any request, any number of times, reads the records of
corrupt evaluators and signers, and calls G under the two labels for tags.

An honest evaluator answers for each group key that the request names, under the one record that it holds for this key. So
other keys that the adversary deals are covered if they share the evaluation, its constants and the hash. The group key has
no field for the hash of the form with its constants. An evaluator does not test that it holds a record of the named key, and it answers value and verdict in
the form ahead too. The entries for tags are shown and never tested,
since no load is modelled. The dealer deals once, and its word does not wait for reports. The set D of corrupt evaluators is
fixed at the start, and honest evaluators make no faults. -/
noncomputable section
namespace Graupel.Outside.Form
open Classical Finset Function Common Common.Threshold
variable (Λ : Form) {Z : Type} {R : Z → Type}

/-! ## Honest evaluators -/
/-- Load: the halves and the matrix, from the seeds. -/
def load (pub : Published) : Prog Oracle Oracle.Ans Table := do
  pure ⟨pub, ← call (Oracle.expandA pub.ρ), ← call (Oracle.halvesSk pub.seed), ← call (Oracle.halvesOk pub.seed)⟩
/-- The string for an output, where sid and bid name the batch. -/
def string (sid bid : Digest) : Step → Λ.Block ⊕ Ciphertext → Option (Vouched Λ.V)
  | .block b, .inl B => some (.block sid b (Λ.digests B))
  | .value a ctilde, .inr ct => some (.value bid a ctilde (Λ.both ct))
  | .verdict a ctilde v', .inr ct => some (.verdict bid a ctilde v' (Λ.both ct))
  | _, _ => none
/-- All inputs of the hash behind the digests of a block or a ciphertext. -/
def parts : Λ.Block ⊕ Ciphertext → List (Hashed Λ.V Λ.W.Entries)
  | .inl B => .block (Λ.digests B) :: .rest B.2.1 :: List.ofFn (fun j => .part (B.1 j).1) ++ List.ofFn fun j => .part (B.1 j).2
  | .inr ct => [.part ct.1, .part ct.2]
/-- An evaluator forms the table, sid, the blocks and bid from the group key, task, commitments and coin of the request. The
result holds the inputs that it hashed, and its output with the string. -/
def evaluate (γ : Group Λ.W.Entries) (x : Query) :
    Prog Oracle Oracle.Ans (List (Hashed Λ.V Λ.W.Entries) × Option ((Λ.Block ⊕ Ciphertext) × Vouched Λ.V)) := do
  let table ← load γ.pub; let l ← Λ.blocks table x; let out ← Λ.output table l x.step
  let task := Hashed.base (.task (Λ.hash (.group γ)) x.t)
  let batch := Hashed.base (.batch (Λ.hash task) x.L x.coin)
  let all := Hashed.base (.blocks (Λ.hash batch) (l.map fun B => Λ.hash (.block (Λ.digests B))))
  pure ([.group γ, task, batch, all] ++ out.elim [] Λ.parts,
    out.bind fun y => (Λ.string (Λ.hash batch) (Λ.hash all) x.step y).map (y, ·))
/-- What may be asked of the resource: the entries with the records of corrupt machines, an evaluator's answer to a request, or
the test of a voucher with the caller's own record. -/
inductive Ask | shown | evaluate (e : Member) (γ : Group Λ.W.Entries) (x : Query) | test (c : Λ.Test)
abbrev Ask.Ans {Λ : Form} : Λ.Ask → Type
  | shown => Λ.W.Shown | evaluate .. => Option ((Λ.Block ⊕ Ciphertext) × (Party → Option Λ.W.Word)) | test _ => Prop
variable (D : Finset Member)
/-- The resource, where ora calls Graupel's oracles and box makes and tests vouchers. It lists the inputs that honest
evaluators hashed, and no step reads this list. A corrupt signer tests with the record that it is shown. -/
def serve (ora : (z : Oracle) → Prog Z R z.Ans) (box : (c : Λ.W.Use) → Prog Z R c.Ans) (seen : Λ.W.Shown) (bad : Party → Prop)
    (caller : Option Party) : (x : Λ.Ask) → List (Hashed Λ.V Λ.W.Entries) → Prog Z R (x.Ans × List (Hashed Λ.V Λ.W.Entries))
  | .shown, l => pure (seen, l)
  | .evaluate e γ x, l => if e ∈ Λ.lists.members ∧ e ∉ D then (Λ.evaluate γ x).via ora >>= fun
      | (_, none) => pure (none, l)
      | (h, some y) => (fun w => (some (y.1, w), h ++ l)) <$> box (.vouch e y.2)
    else pure (none, l)
  | .test c, l => (·, l) <$> caller.elim (pure False) fun i => if bad i then pure False else box (.test c.1 i c.2.1 c.2.2)

/-! ## The scheme and the model -/
/-- Graupel's oracles and the two labels of G. -/
abbrev Ans : Oracle ⊕ G → Type := Two Oracle.Ans G.Ans
def dist : (z : Oracle ⊕ G) → PMF (Ans z) | .inl z => z.dist | .inr z => z.dist
/-- The step of party i on a command or a message. -/
def move (i : Party) (r : ℕ) (x : Command types ⊕ Input × Λ.Added) (s : Λ.State) : Λ.Code (Output × Λ.State) :=
  (input s.base.secrets (x.map id Prod.fst)).elim (pure (.refused, s)) fun x' => match x with
    | .inr (_, y) => if i ∈ Λ.light then step s r x' y else asBase s r x'
    | .inl _ => asBase s r x'
/-- How a party's calls are answered: as in Graupel's game under the name of this key, and tests by the resource. -/
def calls (ora : (z : Oracle) → Prog Z R z.Ans) (test : Λ.Test → Prog Z R Prop) (x : Λ.W.Entries) (keys : Party → Key) :
    (c : Call Λ.E ⊕ Λ.Test) → Prog Z R (Two Call.Ans (fun _ => Prop) c)
  | .inl c => (primitives (Λ.named x) keys c).via ora
  | .inr c => test c
def scheme : Scheme types (Oracle ⊕ G) Ans where
  In := Input × Λ.Added
  Out := Output
  State := Λ.State
  Shared := Λ.W.Dealt × List (Hashed Λ.V Λ.W.Entries)
  Ask := Λ.Ask
  Ans := Ask.Ans
  setup := do
    let k ← Λ.W.deal.via fun z => call (Sum.inr z)
    let d ← (deal (Λ.named k.1) Λ.T Λ.N).via fun z => call (Sum.inl z)
    pure (d.1, fun i => State.first Λ k.1 (d.2 i), k, [])
  card _ i := i
  given pub h := h = ⟨pub.pk, committee Λ.T Λ.N⟩
  coins := pure ()
  step i r x _ s := (fun y => ((y.1, notes y.1), y.2)) <$> (Λ.move i r x s).via
    (Λ.calls (fun z => call (Sum.inl (Sum.inl z))) (fun c => call (Sum.inr (Ask.test c))) s.entries s.base.secrets.keys)
  ideal bad caller x z := (fun y => (y.1, z.1, y.2)) <$> Λ.serve D (fun o => call (Sum.inl o))
    (fun c => (Λ.W.answer z.1 c).via fun o => call (Sum.inr o)) (Λ.W.shown (· ∈ D) bad z.1) bad caller x z.2
  verify _ pk msg σ := accepts (fun x => call (Sum.inl (Oracle.H x))) 55 pk msg σ
/-- Blocks and attempts are counted as in Graupel's game. -/
def started (w : Log (Λ.scheme D)) : ℕ :=
  (w.events.map fun | .step _ _ (.inl (.other (.inl t))) .. => t.extra.val + 1 | _ => 0).sum
def attempts (w : Log (Λ.scheme D)) : Set (Digest × Attempt) :=
  {x | ∃ i run r I, w.Started i run (.sign r) ∧ r.aux = .inr (x.1, I) ∧ x.2 ∈ I}
def model : Model (Λ.scheme D) where
  tolerates c B := #B < c.T
  allows w i run x := let w' := w.add (.step i run x Output.refused [])
    Λ.started D w' ≤ 2 ^ 64 ∧ (Λ.attempts D w').ncard ≤ 2 ^ 60
abbrev Adversary := Threshold.Adversary (Λ.scheme D) (Forgery types)

/-! ## Three counts -/
/-- A message counts as signed once it is opened (step R1), answered (step R3) or released (step R3 on the true value with
an accepting bit), as in Graupel/Statement/Game and Release/Game. The counts in section 1 of proofs/graupel.md are the first and the last, with value and bit
read in the clear, where this game reads them from the ciphertexts that step R3 used. -/
inductive Count | opened | answered | released
/-- Graupel's Finished, with any added fields. -/
def Finished (w : Log (Λ.scheme D)) (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4)) (c : Party)
    (r : Request types) : Prop := (∃ a, (y.2.2 a).isSome) ∧ ∃ run x x' z z', w.Started c run (.sign r) ∧
  w.Noted c run (.release y.1) ∧ .step c run (.inr (.openers y.2.1, z)) (.valueShares x) [] ∈ w.events ∧
  .step c run (.inr (.values y.2.2, z')) (.responseShares x') [] ∈ w.events
/-- The record of Release/Game, read on the two ciphertexts that the signer's step R3 used. -/
def entries (g : Config (Λ.scheme D)) : (x : Move (Λ.scheme D)) → x.Reply → List Release.Entry
  | .step i run (.inr (.values v', y)), some (.responseShares _, _) =>
    let s : Λ.State := g.state i; let p := s.base.secrets; let F := Λ.named s.entries
    match s.base.run run with
    | .told t _ view live => (List.finRange 56).filterMap fun a => (live a).bind fun k => (v' a).bind fun l =>
        let taken := i ∈ Λ.light ∧ ¬ Λ.lists.ahead
        let ctv := if taken then s.kept run a else Λ.V.value p.table k.1.block.2.1 a.position k.2.2
        let ctb := if taken then (y.cts a).ct else Λ.V.reject p.table k.1.block.2.1 a.position (rangeOf l)
        let half (j : Fin 5) := (Λ.V.switch p.id p.table j (if j = 4 then ctb else minusValue ctv l)).2
        let read := Release.plaintext (fun j => (g.state j : Λ.State).base) t.signers
        let view' := F.hash (.values view v')
        if read P4 ctv = l ∧ read P ctb = 0 then some (i, run, ⟨view', a, F.hash (.lock (F.hash (.ciphertext ctv))
          fun j => F.hash (.half (half j)))⟩, ⟨view', a, F.hash (.ciphertext (p.table.ctResponse k.2.2))⟩) else none
    | _ => []
  | _, _ => []
def Unsigned : Count → List Release.Entry → Log (Λ.scheme D) → Forgery types → Prop
  | .opened, _, w, f => ∀ y, (Λ.model D).New w (w.Released y) true 4 f
  | .answered, _, w, f => ∀ y, (Λ.model D).New w (Λ.Finished D w y) true 4 f
  | .released, l, w, f => ∀ y z, (Λ.model D).New w
      (fun c r => Λ.Finished D w y c r ∧ ∃ run, w.Started c run (.sign r) ∧ (c, run, z) ∈ l) true 4 f
variable (C : Finset Party)
/-- The run of the game: Model.play with the record. -/
def play {α : Type} (A : Threshold.Adversary (Λ.scheme D) α) :
    Prog (Oracle ⊕ G) Ans (α × Config (Λ.scheme D) × List Release.Entry) := do
  let (pub, state, shared) ← (Λ.scheme D).setup
  (A (pub, fun i => if i ∈ C then some (state i) else none)).serve
    (fun x g => (fun r => (r.1, r.2, Λ.entries D g.1 x r.1 ++ g.2)) <$> (Λ.model D).answer x g.1)
    (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩, [])
/-- The chance that A forges, with the parties of C and the evaluators of D corrupt. -/
def forge (count : Count) (A : Λ.Adversary D) : ℝ := (Env.random dist).Pr do
  let r ← Λ.play D C A
  (Λ.model D).forged 4 (Λ.Unsigned D count r.2.2) r.1 r.2.1

/-! ## True bytes -/
/-- What signer i took are the bytes of the output, at each place that it tests. -/
def Matches (i : Party) (t : Task) : Λ.GivenBlock ⊕ Ciphertext → Option (Λ.Block ⊕ Ciphertext) → Prop
  | .inl g, some (.inl B) => g.digests = Λ.digests B ∧ (∀ j, (g.halves j).2 = (B.1 j).2) ∧
      (IsLeast (t.signers : Set Party) i → ∀ j, (g.halves j).1 = (B.1 j).1) ∧ (Λ.lists.ahead → g.rest = B.2.1)
  | .inr ct, some (.inr ct') => ct = ct'
  | _, _ => False
/-- Some signer took bytes that are not those of the evaluation on its own table and input. -/
def Untrue (state : Party → Λ.State) : Prog Oracle Oracle.Ans Prop :=
  (fun ok => ∃ i, ∃ v ∈ ok i, ¬ v) <$> each 128 fun i => let table := (state i).base.secrets.table
    (state i).took.mapM fun x => Λ.Matches i x.1.t x.2 <$> (Λ.blocks table x.1 >>= fun l => Λ.output table l x.1.step)
/-- The chance ε that an honest light signer passes its tests on bytes that are not true. -/
def untrue (A : Λ.Adversary D) : ℝ := (Env.random dist).Pr do
  let r ← Λ.play D C A
  (Λ.Untrue r.2.1.state).via fun z => call (Sum.inl z)
end Graupel.Outside.Form
