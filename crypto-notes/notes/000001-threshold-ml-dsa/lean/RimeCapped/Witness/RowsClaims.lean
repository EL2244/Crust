import RimeCapped.Witness.RowsLive
/-! # At each of the eight rows a pair is admitted, and the honest run can sign: the claims -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row

/-- A challenge of weight 49 whose products with its own shifts are small. -/
def flat (k : Fin 256) : ℤ :=
  if k.val ∈ [3, 4, 10, 17, 32, 49, 51, 53, 66, 74, 77, 102, 108, 124, 135, 137, 145, 148, 157, 188, 189, 195, 201, 213, 227, 231, 234, 253] then 1
  else if k.val ∈ [1, 56, 59, 64, 73, 79, 91, 94, 96, 99, 151, 169, 171, 197, 212, 216, 221, 222, 230, 232, 249] then -1 else 0
/-- The first m places of each row of places. -/
def first {m : ℕ} (h : m ≤ 256) : Places m := 
  ⟨univ.filter fun p : Place => p.modNat.val < m, fun r => by convert Early.card_low_places (a := 6) (b := 256) h r⟩
/-- **The widest tests admit a pair.** At each row the challenge flat lies under the peak, and Ω ≤ Ω₀ holds for it on the first m places. -/
def RowsAdmit : Prop := ∀ r ∈ rows, ∀ h : r.m ≤ 256, (widest r).admits (first h) flat
/-- **The honest run can sign at each row.** With the widest tests and samplers within the allowance of Figures, it gives a signature for the stock
verifier with positive chance. The path in the proof has the matrix 0, which is not good, keys and nonces 0 and a constant hash, so no rate follows. -/
def RowsSign : Prop := ∀ r ∈ rows, ∃ D : Draws (r.row (widest r)), D.Near (r.choice (1 / 2 ^ 60) 0) ∧
  ∀ i gid msg, 0 < odds D (answer D i) (honest D i 55 gid msg) (Signed D 55 msg)
end RimeCapped.Wit
