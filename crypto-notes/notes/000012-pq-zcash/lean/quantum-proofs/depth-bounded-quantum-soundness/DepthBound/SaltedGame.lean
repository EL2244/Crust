import DepthBound.Game
/-! The salted argument and the salted game (Sections A.2 and A.3 of the note). Definitions only. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last Wit K : Type} {h R : ℕ}

/-- The salt positions c 1, …, c u. An input at c (u + 1) attaches at c (att x), and fld x is the salt field of x. -/
structure Salting (F : Format Pos X Sym Dg Y h R) (K : Type) where
  u : ℕ
  c : ℕ → Pos
  att : X → ℕ
  fld : X → K
  c_chain : ∀ i, 1 ≤ i → i ≤ u → c i ∈ F.chain
  c_par : ∀ i, 1 ≤ i → i ≤ u → c i ≠ F.root ∧ F.par (c i) = c (i + 1)
  c_top : F.Below (c (u + 1)) (F.e 0)
  att_mem : ∀ x, 1 ≤ att x ∧ att x ≤ u

namespace Salting
variable {F : Format Pos X Sym Dg Y h R} (σ : Salting F K)
/-- The chain slot of an input at c (u + 1) is the slot for c (att x) instead of c u. -/
def Names (x : X) (b : Pos) (v : Dg) : Prop :=
  (F.Names x b v ∧ b ≠ σ.c σ.u) ∨ (F.pos x = σ.c (σ.u + 1) ∧ b = σ.c (σ.att x) ∧ F.slot x (σ.c σ.u) = v)
/-- The checks on a record. The salt positions above the point of attachment are not part of its tree. -/
structure Accepting (P : Iop F Last Wit) (π : Record Pos X Y Last) : Prop where
  chain : ∀ b ∈ F.chain, (∀ i, σ.att (π.x (σ.c (σ.u + 1))) < i → i ≤ σ.u → b ≠ σ.c i) → b ∈ π.I
  stmt : F.stmt ⊆ π.I
  tag : ∀ a ∈ π.I, F.pos (π.x a) = a
  link : ∀ b ∈ π.I, b ≠ F.root → ∃ a ∈ π.I, σ.Names (π.x a) b (F.dig (π.y b))
  acc : ∀ f, (∀ a ∈ π.I, f a = F.dat (π.x a)) → P.acc f (fun r => π.y (F.e r)) π.last
/-- One of the record's salt fields equals ρ. -/
def Under (π : Record Pos X Y Last) (ρ : K) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ σ.u ∧ σ.c i ∈ π.I ∧ σ.fld (π.x (σ.c i)) = ρ
end Salting

/-- The log of salts and records, read from the memory mem w of a basis state w. salt l m = some (s, ρ) says that
salt l was drawn at stage s and is ρ, and recs s m are the records appended at stage s. Later stages leave these entries alone.
Whatever the state before stage t, no value has more than a fraction δ of the weight with which salt l is drawn there. -/
structure Ledger {W M : Type} [Fintype W] (mem : W → M) (stage : ℕ → Matrix W W ℂ) (K Rec : Type) (n : ℕ) (δ : ℝ) where
  salt : Fin n → M → Option (ℕ × K)
  recs : ℕ → M → Finset Rec
  keep_salt : ∀ t w' w, stage t w' w ≠ 0 → ∀ l, ∀ s < t, ∀ ρ,
    salt l (mem w') = some (s, ρ) ↔ salt l (mem w) = some (s, ρ)
  keep_recs : ∀ t w' w, stage t w' w ≠ 0 → ∀ s < t, recs s (mem w') = recs s (mem w)
  fresh : ∀ t l ρ v, ∑ w with salt l (mem w) = some (t, ρ), ‖(stage t *ᵥ v) w‖ ^ 2
    ≤ δ * ∑ w with ∃ ρ', salt l (mem w) = some (t, ρ'), ‖(stage t *ᵥ v) w‖ ^ 2

namespace Ledger
variable {W M : Type} [Fintype W] {mem : W → M} {stage : ℕ → Matrix W W ℂ} {n : ℕ} {δ : ℝ}
  {F : Format Pos X Sym Dg Y h R}  (Λ : Ledger mem stage K (Record Pos X Y Last) n δ)
/-- At most Q records in stages 0 to S, on every log. -/
def Records (S Q : ℕ) : Prop := ∀ m, ∑ s ∈ range (S + 1), (Λ.recs s m).card ≤ Q
/-- Extraction fails for an accepting record that was appended under a live salt and whose pairs are in the log. -/
def Lost (σ : Salting F K) (P : Iop F Last Wit) (S D : ℕ) (log : Finset (X × Y)) (m : M) (Γ : DB X Y) : Prop :=
  ∃ s ≤ S, ∃ π ∈ Λ.recs s m, σ.Accepting P π ∧ (∀ a ∈ π.I, (π.x a, π.y a) ∈ log) ∧
    (∃ l s0 ρ, Λ.salt l m = some (s0, ρ) ∧ s0 ≤ s ∧ s ≤ s0 + D ∧ σ.Under π ρ) ∧ P.Fail σ.Names π Γ
end Ledger

/-- The bound of Theorem 2. -/
def boundS (N h D T L Q n : ℕ) (ε p δ : ℝ) : ℝ :=
  (√(24 * D * T * ε) + √(4 * (6.03 * N + 27 * h) * D * T ^ 2 * p) + n * √(T * δ)
    + √((6.03 * N + 27 * h) * Q * L * T * p) + √(12 * L * T ^ 2 * p)) ^ 2 + 2 * T * p

end DepthBound
