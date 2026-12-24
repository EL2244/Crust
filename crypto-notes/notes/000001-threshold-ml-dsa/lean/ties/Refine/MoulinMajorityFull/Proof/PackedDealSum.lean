import Refine.MoulinMajorityFull.Proof.StreamXof
open Common MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
variable {G : Setup} (t : MoulinMajority.Task G)

theorem olds_nodup' : t.partyList.Nodup := Finset.sort_nodup _ _
theorem olds_toFinset : t.partyList.toFinset = t.parties := Finset.sort_toFinset _ _

theorem outputs_fst (got : Party G → Vals) (n : ℕ) : (outputs t got n).1 =
    (t.partyList.map fun j => ((G.point j : Twin) ^ (n % Packed.width t)).1 * (got j (n / Packed.width t)).1).sum := by
  unfold outputs
  rw [Prod.fst_sum, ← olds_toFinset t, List.sum_toFinset _ (olds_nodup' t)]
  simp only [Prod.fst_mul]

theorem outputs_snd (got : Party G → Vals) (n : ℕ) : (outputs t got n).2 =
    (t.partyList.map fun j => ((G.point j : Twin) ^ (n % Packed.width t)).2 * (got j (n / Packed.width t)).2).sum := by
  unfold outputs
  rw [Prod.snd_sum, ← olds_toFinset t, List.sum_toFinset _ (olds_nodup' t)]
  simp only [Prod.snd_mul]

theorem twin_pow_fst (x r : ℕ) : ((x : Twin) ^ r).1 = (x : Moulin.Fp) ^ r := by simp
theorem twin_pow_snd (x r : ℕ) : ((x : Twin) ^ r).2 = (x : Fq) ^ r := by simp
end Refine.MoulinMajorityFull.Packed
