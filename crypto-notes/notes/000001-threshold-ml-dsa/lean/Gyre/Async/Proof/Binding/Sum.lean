import Gyre.Async.Proof.Arith.RingEval
import Gyre.Async.Proof.Binding.Low
import Gyre.Async.Proof.Signing.Reduce
open Common Common.Regularity.Ring
noncomputable section
namespace Gyre.Async.Base.Bind
open Gyre.Async.Arith Gyre.Async.Arith.Ring Finset Classical
open Common (mean ind)
open scoped ENNReal

def at' (d : Fin 14 → Fin 256 → ℤ) (j : Fin 14) (i : Fin 256) : Fq := ev (rt i) fun k => (d j k : Fq)
def Kills (d : Fin 14 → Fin 256 → ℤ) (B : Com) : Prop :=
  ∀ i, at' d 0 i + ∑ j ∈ univ.erase 0, ev (rt i) (B 0 j) * at' d j i = 0
def common (d : Fin 14 → Fin 256 → ℤ) : Finset (Fin 256) := univ.filter fun i => ∀ j, at' d j i = 0
theorem mem_common {d : Fin 14 → Fin 256 → ℤ} {i : Fin 256} : i ∈ common d ↔ ∀ j, at' d j i = 0 := by simp [common]
attribute [local irreducible] common ternary zeros

theorem ev_add (x : Fq) (a b : Fin 256 → Fq) : ev x (a + b) = ev x a + ev x b := by
  simp only [ev, Pi.add_apply, add_mul, sum_add_distrib]

theorem kills_le (d : Fin 14 → Fin 256 → ℤ) :
    (q ^ (256 - (common d).card) : ℕ) * mean (unif Com) (fun B => ind (Kills d B)) ≤ 1 := by
  by_cases h0 : ∃ B, Kills d B
  swap
  · rw [(mean_ind_eq_zero _ _).2 fun B _ h => h0 ⟨B, h⟩, mul_zero]
    exact zero_le_one
  obtain ⟨B₀, h0⟩ := h0
  have hJ : ∀ i : {i // i ∉ common d}, ∃ j, j ≠ 0 ∧ at' d j i ≠ 0 := fun i => by
    by_contra hn
    push Not at hn
    refine i.2 (mem_common.2 fun j => ?_)
    by_cases hj : j = 0
    · have := h0 i
      rw [sum_eq_zero fun j hj => by rw [hn j (ne_of_mem_erase hj), mul_zero], add_zero] at this
      rwa [hj]
    · exact hn j hj
  choose J hJ0 hJ using hJ
  let sh (t : {i // i ∉ common d} → Fq) : Com := fun _ j =>
    evE.symm fun i => if h : i ∉ common d then (if J ⟨i, h⟩ = j then t ⟨i, h⟩ else 0) else 0
  have hs : ∀ B t (i : {i // i ∉ common d}), ∑ j ∈ univ.erase 0, ev (rt i) ((B + sh t : Com) 0 j) * at' d j i =
      ∑ j ∈ univ.erase 0, ev (rt i) (B 0 j) * at' d j i + t i * at' d (J i) i := fun B t i => by
    have : ∀ j, ev (rt i) ((B + sh t : Com) 0 j) = ev (rt i) (B 0 j) + if J i = j then t i else 0 := fun j => by
      rw [Pi.add_apply, Pi.add_apply, ev_add, ← evE_apply (sh t 0 j), Equiv.apply_symm_apply, dif_pos i.2]
    simp only [this, add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq, if_pos (mem_erase.2 ⟨hJ0 i, mem_univ _⟩)]
  have hc : Fintype.card ({i // i ∉ common d} → Fq) = q ^ (256 - (common d).card) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  calc _ = ∑ t : {i // i ∉ common d} → Fq, mean (unif Com) fun B => ind (Kills d (B + sh t)) := by
        have he : ∀ t, mean (unif Com) (fun B => ind (Kills d (B + sh t))) =
            mean (unif Com) fun B => ind (Kills d B) :=
          fun t => mean_unif_equiv (Equiv.addRight (sh t)) fun B => ind (Kills d B)
        simp only [he]
        rw [sum_const, card_univ, hc, nsmul_eq_mul]
    _ ≤ 1 := by
        rw [← mean_sum]
        refine mean_le _ fun B _ => ?_
        by_cases h : ∃ t, Kills d (B + sh t)
        · obtain ⟨t, ht⟩ := h
          refine (sum_eq_single t (fun t' _ hne => if_neg fun ht' => hne (funext fun i => ?_))
            fun h => absurd (mem_univ _) h).trans_le (ind_le_one _)
          have := (ht' i).trans (ht i).symm
          rw [hs, hs] at this
          exact mul_right_cancel₀ (hJ i) (add_left_cancel (add_left_cancel this))
        · exact (sum_eq_zero fun t _ => if_neg fun ht => h ⟨t, ht⟩).trans_le zero_le_one

def diffs : Finset (Fin 14 → Fin 256 → ℤ) := (Fintype.piFinset fun _ => ternary).erase 0
theorem mem_diffs {d : Fin 14 → Fin 256 → ℤ} : d ∈ diffs ↔ d ≠ 0 ∧ ∀ j, d j ∈ ternary := by
  rw [diffs, mem_erase, Fintype.mem_piFinset]
attribute [local irreducible] diffs

theorem ev_first (B : Com) (v : Vec 14 Fq) (i : Fin 256) : ev (rt i) (elt (B.app v) 0) =
    ev (rt i) (elt v 0) + ∑ j ∈ univ.erase 0, ev (rt i) (B 0 j) * ev (rt i) (elt v j) := by
  have : elt (B.app v) 0 = fun k => ∑ j, Arith.ringMul (fun e => if j = 0 then (if e = 0 then 1 else 0) else B 0 j e) v j k := by
    funext k
    simp only [elt, Com.app, divNat_pair, modNat_pair]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    funext e
    by_cases hj : j = 0 <;> simp [hj]
  rw [this, ev_sum, ← add_sum_erase _ _ (mem_univ 0), Ring.ev_ringMul (rt_pow i)]
  refine congrArg₂ (· + ·) (by simp [ev]) (sum_congr rfl fun j hj => ?_)
  simp only [Ring.ev_ringMul (rt_pow i), if_neg (ne_of_mem_erase hj)]

theorem clash_kills {B : Com} (h : Clash B) : ∃ d ∈ diffs, Kills d B := by
  obtain ⟨r, r', hne, h⟩ := h
  let d : Fin 14 → Fin 256 → ℤ := fun j k =>
    (if r (finProdFinEquiv (j, k)) then 1 else 0) - if r' (finProdFinEquiv (j, k)) then 1 else 0
  have hd : ∀ j i, at' d j i = ev (rt i) (elt (bits r) j) - ev (rt i) (elt (bits r') j) := fun j i => by
    simp only [at', ev, elt, bits, d, ← sum_sub_distrib, ← sub_mul]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    split <;> split <;> simp
  refine ⟨d, mem_diffs.2 ⟨fun e => hne (funext fun c => ?_), fun j => mem_ternary.2 fun k => ?_⟩,
    fun i => ?_⟩
  · have := congrFun (congrFun e c.divNat) c.modNat
    simp only [d, pair_div_mod, Pi.zero_apply] at this
    cases h1 : r c <;> cases h2 : r' c <;> simp_all
  · simp only [d]
    split <;> split <;> simp
  · have e : elt (B.app (bits r)) 0 = elt (B.app (bits r')) 0 := funext fun k => by
      have := h k k.2
      have hk : (k : ℕ) < 6 * 256 := by omega
      have e2 : finProdFinEquiv ((0 : Fin 6), k) = ⟨k, hk⟩ := Fin.ext (by simp [finProdFinEquiv])
      simpa only [elt, e2, nth, dif_pos hk] using this
    have := congrArg (ev (rt i)) e
    rw [ev_first, ev_first] at this
    simp only [hd, mul_sub, sum_sub_distrib]
    linear_combination this

def most (s : ℕ) : ℕ := if s ≤ 21 then 3 ^ (256 - s) else 2 * 3 ^ 256 / Nat.choose 128 (s - 15)

theorem card_zeros_most {S : Finset (Fin 256)} (hS : S.card ≤ 44) : (zeros S).card ≤ most S.card := by
  unfold most
  split
  · exact card_zeros_le S
  · have far : ∀ s < 45, 21 < s → (2 * (s - 15)) ^ 128 < q ^ s := by decide +kernel
    exact (Nat.le_div_iff_mul_le (Nat.choose_pos (by omega))).2 (pack (far _ (by omega) (by omega)))

def fewer (s v : ℕ) : ℕ := min (most s) (3 ^ (256 - (s + v)))
def weight (v s : ℕ) : ℕ := if s ≤ 44 then fewer s v ^ 14 * q ^ s else 0

theorem levels {S : Finset (Fin 256)} (hS : S.card ≤ 44) : ∀ v ≤ 3, (zeros S).card ^ 14 * q ^ S.card ≤
    weight v S.card + ∑ u ∈ range v, if Bad (S.card + u + 1) S then weight u S.card else 0
  | 0, _ => by
    rw [sum_range_zero, add_zero, weight, if_pos hS]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_min (card_zeros_most hS) (card_zeros_le S)) 14)
  | v + 1, hv => by
    rw [sum_range_succ]
    by_cases h : Bad (S.card + v + 1) S
    · have := levels hS v (by omega)
      rw [if_pos h]
      omega
    · refine le_trans ?_ (Nat.le_add_right _ _)
      rw [weight, if_pos hS]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_min (card_zeros_most hS) (card_zeros_good (by omega) h)) 14)

theorem sum_bad {u : ℕ} (hu : u < 3) :
    ∑ S ∈ (univ : Finset (Fin 256)).powerset, (if Bad (S.card + u + 1) S then weight u S.card else 0) ≤
      ∑ s ∈ range 257, 5 ^ (s + u + 1) * (s + u).choose s * weight u s := by
  rw [sum_powerset, card_univ, Fintype.card_fin]
  refine sum_le_sum fun s _ => ?_
  rw [sum_congr rfl (g := fun S => if Bad (s + u + 1) S then weight u s else 0) fun S hS => by
    rw [(mem_powersetCard.1 hS).2], ← sum_filter, sum_const, smul_eq_mul]
  by_cases hs : s ≤ 44
  · exact Nat.mul_le_mul_right _ (card_bad s (by omega))
  · rw [weight, if_neg hs, mul_zero, mul_zero]

theorem by_size (n : ℕ) (f : ℕ → ℕ) :
    ∑ S ∈ (univ : Finset (Fin n)).powerset, f S.card = ∑ s ∈ range (n + 1), Nat.choose n s * f s := by
  simp only [sum_powerset_apply_card f, card_univ, Fintype.card_fin, smul_eq_mul]

theorem total : (∑ s ∈ range (256 + 1), Nat.choose 256 s * weight 3 s +
    ∑ u ∈ range 3, ∑ s ∈ range 257, 5 ^ (s + u + 1) * (s + u).choose s * weight u s) * 2 ^ 138 ≤ q ^ 256 := by
  simp only [weight, fewer, most, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
attribute [local irreducible] weight Bad

theorem glue {β : Type} {P : Finset β} {f g : β → ℕ} {x a c k y : ℕ} (h : (a + c) * k ≤ y) (h1 : x ≤ ∑ S ∈ P, (f S + g S))
    (h2 : ∑ S ∈ P, f S = a) (h3 : ∑ S ∈ P, g S ≤ c) : x * k ≤ y := by
  rw [sum_add_distrib, h2] at h1
  exact (Nat.mul_le_mul_right _ (h1.trans (Nat.add_le_add_left h3 _))).trans h

theorem sum_diffs : (∑ d ∈ diffs, q ^ (common d).card) * 2 ^ 138 ≤ q ^ 256 := by
  have mem : ∀ d ∈ diffs, ∀ j, d j ∈ zeros (common d) := fun d hd j =>
    mem_zeros.2 ⟨(mem_diffs.1 hd).2 j, fun i hi => mem_common.1 hi j⟩
  have h1 : ∑ d ∈ diffs, q ^ (common d).card ≤ ∑ S ∈ (univ : Finset (Fin 256)).powerset,
      (weight 3 S.card + ∑ u ∈ range 3, if Bad (S.card + u + 1) S then weight u S.card else 0) := by
    rw [← sum_fiberwise_of_maps_to (g := common) (t := univ.powerset) fun d _ => mem_powerset.2 (subset_univ _)]
    refine sum_le_sum fun S _ => ?_
    rw [sum_congr rfl (g := fun _ => q ^ S.card) fun d hd => by rw [(mem_filter.1 hd).2], sum_const, smul_eq_mul]
    by_cases hS : S.card ≤ 44
    · refine (Nat.mul_le_mul_right _ ((card_le_card (t := Fintype.piFinset fun _ : Fin 14 => zeros S) ?_).trans_eq
        ?_)).trans (levels hS 3 le_rfl)
      · intro d hd
        obtain ⟨hd', rfl⟩ := mem_filter.1 hd
        exact Fintype.mem_piFinset.2 (mem d hd')
      · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    · refine (mul_eq_zero_of_left (card_eq_zero.2 (filter_eq_empty_iff.2 ?_)) _).trans_le (Nat.zero_le _)
      rintro d hd rfl
      exact (mem_diffs.1 hd).1 (funext fun j => eq_zero_of_many (mem d hd j) (by omega))
  have h2 := by_size 256 (weight 3)
  have h3 : ∑ S ∈ (univ : Finset (Fin 256)).powerset, ∑ u ∈ range 3,
      (if Bad (S.card + u + 1) S then weight u S.card else 0) ≤
      ∑ u ∈ range 3, ∑ s ∈ range 257, 5 ^ (s + u + 1) * (s + u).choose s * weight u s :=
    sum_comm.trans_le (sum_le_sum fun u hu => sum_bad (mem_range.1 hu))
  exact glue total h1 h2 h3

theorem unbound_le : unbound ≤ 1 / 2 ^ 138 := by
  have hq : ∀ n, ((q ^ n : ℕ) : ℝ≥0∞) ≠ 0 := fun n => Nat.cast_ne_zero.2 (pow_ne_zero _ (by norm_num [q]))
  have h1 : ((q ^ 256 : ℕ) : ℝ≥0∞) * mean (unif Com) (fun B => ind (Clash B)) ≤
      (∑ d ∈ diffs, q ^ (common d).card : ℕ) := by
    calc _ ≤ ((q ^ 256 : ℕ) : ℝ≥0∞) * mean (unif Com) fun B => ∑ d ∈ diffs, ind (Kills d B) := by
          refine mul_le_mul_right (mean_mono _ fun B _ => ?_) _
          by_cases h : Clash B
          · obtain ⟨d, hd, hk⟩ := clash_kills h
            exact (ind_mono fun _ => hk).trans (single_le_sum (f := fun d => ind (Kills d B)) (fun _ _ => zero_le) hd)
          · rw [show ind (Clash B) = 0 from if_neg h]
            exact zero_le
      _ ≤ _ := by
          rw [mean_sum, mul_sum, Nat.cast_sum]
          refine sum_le_sum fun d _ => ?_
          have hz : (common d).card ≤ 256 := by simpa using (common d).card_le_univ
          have hp : q ^ 256 = q ^ (common d).card * q ^ (256 - (common d).card) := by
            rw [← pow_add, Nat.add_sub_cancel' hz]
          rw [hp, Nat.cast_mul, mul_assoc]
          exact (mul_le_mul_right (kills_le d) _).trans (mul_one _).le
  have h2 : mean (unif Com) (fun B => ind (Clash B)) * 2 ^ 138 ≤ 1 := by
    refine (ENNReal.mul_le_mul_iff_right (hq 256) (ENNReal.natCast_ne_top _)).1 ?_
    rw [mul_one, ← mul_assoc]
    refine (mul_le_mul_left h1 _).trans ?_
    exact_mod_cast sum_diffs
  have h3 := ENNReal.toReal_mono ENNReal.one_ne_top h2
  rw [ENNReal.toReal_mul, ← unbound_eq] at h3
  rw [le_div_iff₀ (by positivity)]
  simpa using h3
end Gyre.Async.Base.Bind
