import MoulinCores.Proof.Rate.Plan
import Common.Tools.EntropyClash
import Common.Tools.Ring

/-! # Nearly all keys span, and the image of such a key under a uniform matrix is uniform -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.Slots Common.Entropy Function Classical
open Finset hiding image
open Negacyclic (modNat_pair pair_div_mod)
open scoped ENNReal

theorem powers_apart : ∀ a < 9, ∀ b < 9, (a ^ 256 + b ^ 256) % 8380417 = 0 → a = 0 ∧ b = 0 := by decide +kernel

/-- No small multiple of a root is a small number. -/
theorem small_apart {x : Fq} (hx : x ^ 256 = -1) {a b : ℤ} (ha : |a| ≤ 8) (hb : |b| ≤ 8) (h : (a : Fq) + b * x = 0) : a = 0 ∧ b = 0 := by
  have e : (a : Fq) ^ 256 + (b : Fq) ^ 256 = 0 := by
    have : (a : Fq) = -(b * x) := eq_neg_of_add_eq_zero_left h
    rw [this, Even.neg_pow ⟨128, rfl⟩, mul_pow, hx]; ring
  have n (c : ℤ) : ((c.natAbs ^ 256 : ℕ) : Fq) = (c : Fq) ^ 256 := by
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natCast_natAbs, Even.pow_abs ⟨128, rfl⟩, Int.cast_pow]
  rw [← n, ← n, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at e
  rw [abs_le] at ha hb
  have := powers_apart a.natAbs (by omega) b.natAbs (by omega) (Nat.mod_eq_zero_of_dvd e)
  omega

/-- The residues of a vector with entries in `[-4, 4]`. -/
def digits (v : Vec 5 (Fin 9)) : Vec 5 ℤ := fun i => -4 + (v i).val

theorem root_rare (i : Fin 256) : mean (each (5 * 256) fun _ => unif (Fin 9)) (fun v => ind (i ∈ zeros (modq (digits v)))) ≤ (1 / 9) ^ 10 := by
  let Q : Finset (Fin (5 * 256)) := {k | k.modNat.val < 2}
  let W (v w : Vec 5 (Fin 9)) : Prop := i ∈ zeros (modq (digits w)) ∧ ∀ k ∉ Q, w k = v k
  have h := each_events (fun _ : Fin (5 * 256) => unif (Fin 9)) Q (fun v k a => a = epsilon (W v) k) (1 / 9)
    (fun v v' hv => by
      have : W v = W v' := funext fun w => propext (and_congr_right fun _ => forall₂_congr fun k hk => by rw [hv k hk])
      rw [this]) fun _ _ => by rw [mean_ind_eq, unif_apply]; simp
  rw [card_places 5 fun k => k.val < 2, card_low (by norm_num)] at h
  refine le_trans (mean_mono _ fun v _ => ind_mono fun hv k hk => ?_) h
  have hw : W v (epsilon (W v)) := epsilon_spec ⟨v, hv, fun _ _ => rfl⟩
  generalize epsilon (W v) = w at hw ⊢
  have h1 := (mem_filter.1 hv).2 k.divNat
  have h2 := (mem_filter.1 hw.1).2 k.divNat
  let d (e : Fin 256) : ℤ := (v (finProdFinEquiv (k.divNat, e))).val - (w (finProdFinEquiv (k.divNat, e))).val
  have small (e) : |d e| ≤ 8 := by
    have := (v (finProdFinEquiv (k.divNat, e))).2; have := (w (finProdFinEquiv (k.divNat, e))).2
    simp only [d]; rw [abs_le]; omega
  have rest (e : Fin 256) (he : 2 ≤ e.val) : d e = 0 := by
    simp only [d]
    rw [hw.2 _ (by simp only [Q, mem_filter, mem_univ, true_and, modNat_pair]; omega), sub_self]
  have sum : ∑ e : Fin 256, (d e : Fq) * rt i ^ (e : ℕ) = 0 := by
    rw [← sub_self (0 : Fq)]
    nth_rewrite 1 [← h1]
    rw [← h2, ← ev_sub]
    refine sum_congr rfl fun e _ => ?_
    simp only [d, Pi.sub_apply, Slots.elt, modq, digits]; push_cast; ring
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sum_eq_zero fun e _ => by rw [rest _ (by simp)]; simp] at sum
  have two := small_apart (rt_pow i) (small 0) (small 1) (by simpa using sum)
  have hk : k.modNat = 0 ∨ k.modNat = 1 := by
    have := (mem_filter.1 hk).2
    rcases (by omega : k.modNat.val = 0 ∨ k.modNat.val = 1) with e | e
    exacts [.inl (Fin.ext e), .inr (Fin.ext e)]
  have : d k.modNat = 0 := by rcases hk with e | e <;> rw [e]; exacts [two.1, two.2]
  simp only [d, pair_div_mod] at this
  exact Fin.ext (by omega)

theorem spans_of_zeros {s : Vec 5 ℤ} (h : zeros (modq s) = ∅) : Spans s := fun x =>
  (reach (modq s) x).imp fun _ hB => funext fun k => hB k (by simp [h])

theorem rarely_short : mean Stock.key (fun s => ind ¬ Spans s.1) ≤ 1 / 2 ^ 23 := by
  have e : mean Stock.key (fun s => ind ¬ Spans s.1) =
      mean (each (5 * 256) fun _ => unif (Fin 9)) fun v => ind ¬ Spans (digits v) := by
    simp only [Stock.key, boxInt, mean_bind', mean_pure', mean_const, mean_map', ← unif_pi]
    rfl
  rw [e]
  calc _ ≤ mean (each (5 * 256) fun _ => unif (Fin 9)) fun v => ind (∃ i ∈ (univ : Finset (Fin 256)), i ∈ zeros (modq (digits v))) :=
        mean_mono _ fun v _ => ind_mono fun n => by
          by_contra c
          exact n (spans_of_zeros (eq_empty_of_forall_notMem fun i hi => c ⟨i, mem_univ _, hi⟩))
    _ ≤ ∑ _i : Fin 256, ((1 / 9) ^ 10 : ℝ≥0∞) := (mean_ind_exists_le _ _ _).trans (sum_le_sum fun i _ => root_rare i)
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, one_div, ← ENNReal.inv_pow, ← div_eq_mul_inv,
        ENNReal.div_le_iff (by simp) (by simp), ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      exact_mod_cast (by norm_num : 256 * 2 ^ 23 ≤ 9 ^ 10)

theorem image_uniform (s : Pair) (h : Spans s.1) : (unif Mat).map (image · s) = unif (Vec 6 Fq) := by
  choose B hB using h
  refine ext_mean fun g => ?_
  rw [mean_map]
  calc _ = mean (unif (Vec 6 Fq)) fun x => mean (unif Mat) fun A => g (image (A + B x) s) := by
        rw [← mean_const (unif (Vec 6 Fq)) (mean (unif Mat) _)]
        exact mean_congr _ fun x _ => (mean_unif_equiv (Equiv.addRight (B x)) fun A : Mat => g (image A s)).symm
    _ = mean (unif Mat) fun A => mean (unif (Vec 6 Fq)) fun x => g (image A s + x) := by
        rw [mean_comm]
        refine mean_congr _ fun A _ => mean_congr _ fun x _ => ?_
        rw [image, image, add_app, hB, add_right_comm]
    _ = _ := by
        rw [← mean_const (unif Mat) (mean (unif (Vec 6 Fq)) g)]
        exact mean_congr _ fun A _ => mean_unif_equiv (Equiv.addLeft (image A s)) g

theorem keysSpan : KeysSpan := ⟨rarely_short, image_uniform⟩

end MoulinCores.Rate
