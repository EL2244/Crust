import Aggregate.Statement.QuantumTables
/-! # Readers lose no adversary

An adversary of `Statement.Quantum` is a reader that first reads both tables by classical calls. So the bounds for readers
cover it, at as many reads as the tables have places. This is cheap for one proof with no digest and a short salt, where
the tables have two places. For a digest's table of `2^64` entries it is the cost of the whole table again. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common _root_.Quantum
open _root_.Quantum.Extract (Ends)

/-- The same program, among tables that it does not read. -/
def unread {C V W Q Z α : Type} [Fintype C] [Fintype V] [AddCommGroup V] [Fintype W] {K : ℕ} {A : Q → Type} {E : Z → Type} :
    Program C V W K Q A α → Program C V W K (Q ⊕ Z) (Two A E) α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => unread (k b)
  | .ask (.inl x) k => .ask (.inl (.inl x)) fun r => unread (k r)
  | .ask (.inr c) k => .ask (.inr c) fun v => unread (k v)
  | .act m op k => .act m op fun i => unread (k i)
  | .layer l _ k => .layer l query (unread k)
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ} (Y : Layout F)
  [Fintype F.proof.In] [LinearOrder F.proof.In] [Inhabited F.proof.Out] [AddCommGroup F.proof.Out] {W : Type} [Fintype W]
  {K : ℕ} (A : Quantum.Adversary F U W K)
/-- The reader that reads all places first. -/
def readingAll : Reader U Y W K := ⟨A.start, fun pk =>
  after (look (E := Y.Value) (fun z => call (Sum.inl (Sum.inr z))) Finset.univ.toList) fun X : Y.Both =>
    unread (A.tree pk X.table X.salt)⟩
/-- **No adversary is lost.** The reader keeps the counts on the hash, has no layer of reads, and is the adversary again
once the tables are given whole. -/
def Whole : Prop := ∀ q d n L c, A.Meets q d n → (∀ x π, (F.proof.verify x π).Calls (fun _ => true) c) →
  (∀ pk T s, Ends (fun y => (Y.names y.1).length ≤ L) (A.tree pk T s)) →
  (readingAll Y A).Meets ⟨q, d, n, 0, 0, Fintype.card (Place ⊕ Y.J), L, c⟩ ∧ (readingAll Y A).whole = A
end Aggregate.Quantum.Tables
