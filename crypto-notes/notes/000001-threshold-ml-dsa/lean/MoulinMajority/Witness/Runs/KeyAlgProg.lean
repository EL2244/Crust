import MoulinMajority.Proof.Programs.MakeVal0
import MoulinMajority.Witness.Runs.KeyAlgSure
import MoulinMajority.Witness.Runs.KeyVal
import MoulinMajority.Witness.Runs.WalkFirst
open Moulin
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

theorem sign_neg_root : (sqrtLow ((-sqrtLow 1) ^ 2))⁻¹ * (-sqrtLow 1) = -1 := by
  have h1 : sqrtLow (1 * 1) * sqrtLow (1 * 1) = 1 * 1 := (Up.root_spec 1).2
  rw [mul_one] at h1
  have hne : sqrtLow 1 ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1
  have hsq : (-sqrtLow 1) ^ 2 = 1 := by rw [neg_sq, sq, h1]
  rw [hsq, mul_neg, inv_mul_cancel₀ hne]

theorem read_bit (v : Dealt) (x : Affine) : read v (bit x) = (2 : Fp)⁻¹ * (1 + read v x) := by
  unfold bit; rw [read_smul]; rfl

def sgTail (n : ℕ) : Fp := if n < 30984 then -sqrtLow 1 else 1

attribute [local irreducible] keygenProgram Num.less keyTest in
theorem program_sure_make {G : Setup} (t : Task G) (ρ : ℕ) (htm : t = .keygen ρ) (o : Party G → PartyState G)
    (hsg : ∀ n, 30720 ≤ n → n < 36616 → seen (Find.totals t o) n = sgTail n) : ProgramSure t o := by
  intro r hr
  have e : Task.plan t = ⟨30984, 6151, 10147, 1301, 44305, 5665, fun e _ => keygenProgram t.row (cell true) e⟩ := by rw [htm]; rfl
  have hsig : t.plan.signs = 30984 := by rw [e]
  show Find.Sure _ ((Task.plan t).program _ _)
  rw [e]
  refine Find.sure_of_sureW (making_sure' t.row _ (fun c hc j hj => ?_) fun j hj => ?_)
  · have hn2 : 30720 + 44 * c + j < 30984 := by omega
    have h := hsg (30720 + 44 * c + j) (by omega) (by omega)
    rw [seen_sign _ hn2, sgTail, if_pos hn2] at h
    rw [read_bit, read_smul]
    show (2 : Fp)⁻¹ * (1 + (sqrtLow (r.sum _).1)⁻¹ * Find.totals t o false _) = 0
    rw [(hr _ (by rw [hsig]; exact hn2)).1, h, sign_neg_root]
    ring
  · have h := hsg (30984 + j) (by omega) (by omega)
    rw [seen_cube, sgTail, if_neg (by omega)] at h
    rw [h]; exact one_ne_zero
end MoulinMajority.Witness
