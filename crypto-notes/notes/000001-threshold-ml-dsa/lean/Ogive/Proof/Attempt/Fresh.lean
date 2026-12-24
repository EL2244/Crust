import Ogive.Proof.Plan.Attempt
import AllLive.Proof.Facts.Input
import Common.Tools.Entropy
/-! # Lemma 1 (c): a late shift makes the challenge inputs fresh -/
noncomputable section
namespace Ogive
open Classical Common Common.Entropy
open Finset hiding image
open scoped ENNReal
open Rime (phase cells)
open AllLive.Proof (added w1_moves div_cast)
set_option exponentiation.threshold 1100

theorem bucket_nat {X X' a : ℕ} (x : X < 8380417) (x' : X' < 8380417)
    (h : ((X * 65536 + 4190208) / 8380417 % 65536 + a) % 65536 / 4096 = ((X' * 65536 + 4190208) / 8380417 % 65536 + a) % 65536 / 4096) :
    ∃ k : ℤ, |(X - X' : ℤ) + k * 8380417| ≤ 600000 := by
  obtain ⟨n, hn⟩ : ∃ n, n = (X * 65536 + 4190208) / 8380417 := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n, n = (X' * 65536 + 4190208) / 8380417 := ⟨_, rfl⟩
  rw [← hn, ← hn'] at h
  have b : 8380417 * n ≤ X * 65536 + 4190208 ∧ X * 65536 + 4190208 < 8380417 * n + 8380417 := by omega
  have b' : 8380417 * n' ≤ X' * 65536 + 4190208 ∧ X' * 65536 + 4190208 < 8380417 * n' + 8380417 := by omega
  clear hn hn'
  have l : n ≤ 65536 := by omega
  have l' : n' ≤ 65536 := by omega
  have d : (n < n' + 4096 ∧ n' < n + 4096) ∨ (n + 65536 < n' + 4096) ∨ (n' + 65536 < n + 4096) := by clear b b'; omega
  clear h
  rcases d with d | d | d
  · exact ⟨0, by rw [abs_le]; omega⟩
  · exact ⟨1, by rw [abs_le]; omega⟩
  · exact ⟨-1, by rw [abs_le]; omega⟩
/-- Two values whose phases fall into one bucket differ by a short value. -/
theorem short_of_bucket {W W' : Vec 6 Fq} {p : Fin (6 * 256)} {a : ZMod (2 ^ 16)}
    (h : (phase W p + a).val / 4096 = (phase W' p + a).val / 4096) : ∃ z : ℤ, |z| ≤ 600000 ∧ (W - W') p = z := by
  rw [phase, phase, ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast] at h
  obtain ⟨k, hk⟩ := bucket_nat (ZMod.val_lt (W p)) (ZMod.val_lt (W' p)) h
  refine ⟨_, hk, ?_⟩
  have z : (8380417 : Fq) = 0 := ZMod.natCast_self q
  push_cast; rw [z, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_zero, add_zero, Pi.sub_apply]
/-- The candidate with the offset and moves a has the high bits w₁. -/
def Bucket (A : Mat) (w1 : Vec 6 (ZMod 16)) (a : Fin 4096 × AllLive.Proof.Moves) (W : Vec 6 Fq) : Prop :=
  ∀ p, (((phase W p + added A a.1 p).val / 4096 : ℕ) : ZMod 16) = w1 p - ((a.2.at p : ℤ) : ZMod 16)
theorem bucket_of {A hid W w1} (h : ∃ j, (cells A hid W).w1 j = w1) : ∃ a, Bucket A w1 a W := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨M, hM⟩ := w1_moves A hid W j
  rw [hj] at hM
  generalize (Rime.phases A W).best hid = κ at hM
  refine ⟨(κ, M), fun p => ?_⟩
  rw [hM p, add_sub_cancel_right]
theorem Bucket.short {A w1 a W W'} (h : Bucket A w1 a W) (h' : Bucket A w1 a W') : Short (W - W') := fun p =>
  short_of_bucket (((div_cast (ZMod.val_lt _) _).1 (h p)).trans ((div_cast (ZMod.val_lt _) _).1 (h' p)).symm)
theorem card_ways : (Fintype.card (Fin 4096 × AllLive.Proof.Moves) : ℝ≥0∞) ≤ 2 ^ 48 := by
  have : Fintype.card (Fin 4096 × AllLive.Proof.Moves) = 4096 * 3073 ^ 3 := by
    simp only [AllLive.Proof.Moves, Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  rw [this]; exact_mod_cast (by norm_num : 4096 * 3073 ^ 3 ≤ 2 ^ 48)
theorem mean_exists_le {ι α : Type} [Fintype ι] (p : PMF α) (E : ι → α → Prop) {c : ℝ≥0∞} (h : ∀ i, mean p (fun a => ind (E i a)) ≤ c) :
    mean p (fun a => ind (∃ i, E i a)) ≤ Fintype.card ι * c :=
  (mean_ind_mono _ fun _ _ ⟨i, e⟩ => ⟨i, mem_univ i, e⟩).trans ((mean_ind_exists_le univ p E).trans
    ((sum_le_card_nsmul _ _ c fun i _ => h i).trans_eq (by rw [card_univ, nsmul_eq_mul])))
theorem freshInputs : FreshInputs := by
  intro hid
  let f (a : Fin (8 + 1)) : Fq := ((-4 + a.val : ℤ) : Fq)
  refine ⟨fun A => 2 ^ 48 * (eps + eps⁻¹ * clash (unif _) f A), ?_, fun A w w1 => ?_⟩
  · rw [mean_mul, mean_add, mean_const, mean_mul]
    refine (mul_le_mul_right ((add_le_add_right (mul_le_mul_right
      (mean_clash _ _ (interval_residue (-4) (by norm_num) (by norm_num [q]))) _) _).trans numbers) _).trans ?_
    rw [show 1000 = 48 + 952 from rfl, pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow, one_mul,
      one_div, ENNReal.inv_pow]
    exact pow_le_pow_right_of_le_one' (by simp) (by norm_num)
  · rw [← mean_ind, boxInt, mean_map', unif_pi]
    refine (mean_ind_mono _ fun v _ => bucket_of).trans ((mean_exists_le _ _ fun a => ?_).trans (mul_le_mul_left card_ways _))
    refine le_of_sq (sq_le_pair _ _ _ fun y y' h h' => ?_) eps_ne_zero eps_ne_top
    have hs := h.short h'
    rwa [add_sub_add_left_eq_sub, ← app_sub] at hs
end Ogive
