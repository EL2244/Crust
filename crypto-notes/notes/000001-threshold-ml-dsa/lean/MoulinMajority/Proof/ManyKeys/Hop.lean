import MoulinMajority.Proof.KemChain
import MoulinMajority.Proof.KemRinged
import MoulinMajority.Proof.ManyKeys.Law
noncomputable section
namespace MoulinMajority.ManyKeys
open Classical Finset Function Shared.Games Common Shared.Gauss.Tool.Hyb MoulinMajority.KemHyb
open Common (Game Nothing Layer)
variable {G : Setup} (k : Kit G) (B : (Party G → Bytes) → Prog (KemCall G) KemCall.Reply Bool)

theorem advantage_eq : advantage k B = |Game.chance (KemHyb.hybrid k fun _ => true) B - Game.chance (uniformRing k) B| := by
  rw [advantage, cca, chance_toMany, chance_toMany]
  rfl

theorem ringed : (kemGame k).chance B ≤ (Linking.apartRing k).chance B +
    (k.m * #{h | k.host h = h} * (k.K.fail + k.m * k.K.clash) + advantage k B) := by
  have h1 := ring_le (k := k) B
  have h2 := uniform_le (k := k) B
  have h3 := le_abs_self (Game.chance (KemHyb.hybrid k fun _ => true) B - Game.chance (uniformRing k) B)
  have e : (k.m : ℝ) * #{h | k.host h = h} * (k.K.fail + k.m * k.K.clash) =
      k.m * #{h | k.host h = h} * k.K.fail + k.m ^ 2 * #{h | k.host h = h} * k.K.clash := by ring
  rw [e, advantage_eq]
  linarith

theorem step_abs (n : ℕ) : |Game.chance (KemHyb.hybrid k fun l => decide (n ≤ l)) B -
    Game.chance (KemHyb.hybrid k fun l => decide (n + 1 ≤ l)) B| ≤ ∑ h with k.host h = h, k.K.cca ((toKem k n h).run B) := by
  have o1 : (fun l => decide (n ≤ l)) = ownAt n true := funext fun l => by
    by_cases h1 : n < l <;> by_cases h2 : l = n <;> simp [ownAt, h1, h2] <;> omega
  have o2 : (fun l => decide (n + 1 ≤ l)) = ownAt n false := funext fun l => by simp [ownAt]
  rw [o1, o2, chance_hybrid k n B, chance_hybrid k n B, Fintype.sum_option, Fintype.sum_option, noted_none_eq,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hz : ∀ h ∈ (univ : Finset (Party G)),
      (noted k n B (ownAt n true) (some h)).toReal - (noted k n B (ownAt n false) (some h)).toReal ≠ 0 → k.host h = h :=
    fun h _ hne => by
      by_contra hh
      simp [noted_off k n B _ hh] at hne
  rw [← Finset.sum_filter_of_ne hz]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun h _ => le_of_eq ?_)
  rw [Kem.cca, chance_toKem, chance_toKem]

theorem summed : Summed := fun G k B => by
  have all (j : ℕ) : |Game.chance (KemHyb.hybrid k fun l => decide (0 ≤ l)) B - Game.chance (KemHyb.hybrid k fun l => decide (j ≤ l)) B| ≤
      ∑ n ∈ range j, ∑ h with k.host h = h, k.K.cca ((toKem k n h).run B) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ]; exact (abs_sub_le ..).trans (add_le_add ih (step_abs k B j))
  have first : (fun l : ℕ => decide (0 ≤ l)) = fun _ => true := funext fun l => by simp
  have last : Game.chance (KemHyb.hybrid k fun l => decide (k.m ≤ l)) B = Game.chance (uniformRing k) B := by
    rw [KemHyb.hybrid, answer_last]; rfl
  rw [advantage_eq, ← last, ← first]
  exact all k.m
end MoulinMajority.ManyKeys
