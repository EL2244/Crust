import Aggregate.Statement.QuantumTables
import Aggregate.Statement.Streams
/-! # Module-LWE with samples read in superposition

The tester of `Statement.QuantumTables` reads its challenger's entries in superposition. So the lattice digests need
Module-LWE against programs that read samples, by their indices, in superposition (`qlwe`). This is an assumption of its
own. It is the usual problem on the list of all samples for programs that hold the list in a memory with quantum random
access (`Listed`), and we know no tight reduction to fewer samples. For the module digest on `2^64` places the list has
`2^65` samples, about `2^79.6` bytes, so this memory is part of the cost of a solver of the usual problem. With classical
reads alone it is the usual problem on as many samples as reads (`OnFew`). The reductions below are trees on the
test's registers, and take their coins from keyed functions, at the costs that `Statement.QuantumTables` names. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum Digest.Family
variable {I I' E E' C κ X Place : Type} (p : Params)

/-- A test that reads a table with entries in `E`. -/
abbrev Test (I E : Type) := Attacker Unit I (fun _ => E) Prop
/-- A sample `(a, ⟨k, a⟩ + e)`. -/
abbrev Sample := (Fin p.rank → RP p) × RP p
/-- The advantage of a quantum program that reads samples by their indices. Each index holds one sample for the whole
run, with `a` uniform, and `k` and `e` from centred binomial distributions. -/
def qlwe (A : Test I (Sample p)) : ℝ := Lazy.lwe p (A.shadow ())
/-- **All samples.** It is the advantage of the same program on the list of all samples. -/
def Listed (I : Type) [Fintype I] : Prop := ∀ A : Test I (Sample p), qlwe p A = mlweAdv p fun z : Samples p I =>
  (fun b => decide b) <$> Env.closed.law ((A.shadow ()).via fun i => pure (z i))
/-- **Classical reads.** With no layer and `m` reads, it is an advantage on `m` samples. -/
def OnFew (I : Type) [Fintype I] : Prop := ∀ (A : Test I (Sample p)) j m, A.Caps (fun _ => true) j 0 0 m →
  qlwe p A = mlweAdv p fun z : Samples p (Fin m) =>
    (fun b => decide b) <$> Env.closed.law (Prod.fst <$> (A.shadow ()).serve (Lazy.hand z) (fun _ => none, 0))

/-- Code around a test, which draws `x` and answers each read by the routine `ans x`. -/
abbrev relaying {G : Type} {RG : G → Type} (first : PMF κ) (ans : κ → I → Prog G RG E) :
    Code Unit (fun _ : I => E) Prop Unit RG Prop :=
  ⟨κ, fun _ => .draw first fun x => pure ((), x), fun i x => (·, x) <$> ans x i, fun a _ => pure a⟩
/-- The coins of one entry in a reduction to Module-LWE. -/
abbrev Own := Fin p.width → Fin p.width → Coins p p.ηE × RP p
/-- Reduction `r`, as `Lazy.mix`. It draws its own secrets, reads one sample for each column of an entry, and takes the coins
of the entry from a keyed function. -/
abbrev mixing (r : Fin p.width) : Code Unit (fun _ : Place => KeyMatrix p) Prop Unit
    (Two (fun _ : Place × Fin p.width => Sample p) fun _ : Place => Own p) Prop :=
  relaying (unif (Fin p.width → Secret p)) fun k β => do
    let z ← each _ fun c => call (R := Two _ _) (.inl (β, c))
    let y ← call (R := Two _ _) (.inr β)
    pure (stack p (fun c => (z c).1) fun r' c => if r' < r then Digest.Family.lwe p (k r') (z c).1 (y r' c).1
      else if r' = r then (z c).2 else (y r' c).2)
@[inherit_doc mixing] def mixer (r : Fin p.width) (k : Keyed fun _ : Place => Own p) (A : Test Place (KeyMatrix p)) :
    Test (Place × Fin p.width) (Sample p) := k.serves (A.inside (mixing p r))
/-- A test on streams as a test on matrices. It writes each matrix over a stream of its own. -/
abbrev writing (write : X → E → X) : Code Unit (fun _ : Place => X) Prop Unit (Two (fun _ : Place => E) fun _ : Place => X) Prop :=
  relaying (.pure ()) fun _ β => do
    let G ← call (R := Two _ _) (.inl β); pure (write (← call (R := Two _ _) (.inr β)) G)
@[inherit_doc writing] def writer (write : X → E → X) (k : Keyed fun _ : Place => X) (A : Test Place X) : Test Place E :=
  k.serves (A.inside (writing write))
/-- The advantages of the reductions for a test on matrices, and for a test on streams. -/
def familyQlwe (k : Keyed fun _ : Place => Own p) (A : Test Place (KeyMatrix p)) : ℝ := ∑ r, qlwe p (mixer p r k A)
@[inherit_doc familyQlwe] def streamQlwe (write : X → KeyMatrix p → X) (k : Keyed fun _ : Place => Own p)
    (k' : Keyed fun _ : Place => X) (A : Test Place X) : ℝ := familyQlwe p k (writer write k' A)

variable (Place) [Fintype Place] (t e m : ℕ)
/-- **The family.** Each reduction keeps slots and layers, and reads `width` samples for a slot, out of `width` for each place. -/
def FamilyHides : Prop := ∀ (A : Test Place (KeyMatrix p)) k, A.Caps (fun _ => true) 1 t e m → k.Wise (2 * t + m) →
  Lazy.gap (Lazy.family p Place).make (A.shadow ()) ≤ familyQlwe p k A ∧
    ∀ r, (mixer p r k A).Caps (fun _ => true) p.width t e (p.width * m)
/-- **Streams,** for each source of `Statement.Streams`, and for the module digest. -/
def StreamsHide : Prop :=
  (∀ (S : Streams.Source (KeyMatrix p)) (A : Test Place S.X) k k', A.Caps (fun _ => true) 1 t e m → k.Wise (2 * t + m) →
    k'.Wise (2 * t + m) → Lazy.gap (Streams.pointwise S Place).make (A.shadow ()) ≤ streamQlwe p S.write k k' A ∧
      (writer S.write k' A).Caps (fun _ => true) 1 t e m) ∧
  ∀ (A : Test Place Digest.Stream) k k', A.Caps (fun _ => true) 1 t e m → k.Wise (2 * t + m) → k'.Wise (2 * t + m) →
    Lazy.gap (Lazy.streams Place).make (A.shadow ()) ≤ streamQlwe module Digest.plant k k' A ∧
      (writer (E := KeyMatrix module) Digest.plant k' A).Caps (fun _ => true) 1 t e m
end Aggregate.Quantum.Tables
