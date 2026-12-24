import Graupel.Proof.Delivery.HintWeighsBase
/-! # Graupel: two rounded uniform values give a place that is almost uniform -/
noncomputable section
namespace Graupel.Luck.Hint.Weighs
open Classical Finset Function Common
open scoped BigOperators

/-- The digit of a value before it is reduced, and the least value with a digit. -/
def digit (x : ℕ) : ℕ := (2 ^ 15 * x + q) / (2 * q)
def first (d : ℕ) : ℕ := min q ((2 * q * d - q + 32767) / 32768)
theorem counts : ∀ p < 1024, 8184 ≤ ∑ b ∈ range 17, (first (p + 1024 * b + 1) - first (p + 1024 * b)) := by
  decide +kernel
theorem digit_eq {x d : ℕ} (h : x ∈ Ico (first d) (first (d + 1))) : digit x = d ∧ x < q := by
  simp only [mem_Ico, first, digit, q] at *
  omega
/-- The digit modulo 1,024. -/
def tick (x : Fq) : ZMod 1024 := digit x.val
theorem many (p : ZMod 1024) : 8184 ≤ #{x : Fq | tick x = p} := by
  refine (counts p.val (ZMod.val_lt p)).trans ?_
  simp only [← Nat.card_Ico]
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun z => (z.2 : Fq)) (fun z hz => ?_) fun z hz z' hz' e => ?_
  · obtain ⟨a, b⟩ := digit_eq (mem_sigma.1 (mem_coe.1 hz)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [tick, ZMod.val_cast_of_lt b, a, Nat.cast_add, Nat.cast_mul, show ((1024 : ℕ) : ZMod 1024) = 0 from rfl, zero_mul,
      add_zero, ZMod.natCast_zmod_val]
  · obtain ⟨a, b⟩ := digit_eq (mem_sigma.1 (mem_coe.1 hz)).2
    obtain ⟨a', b'⟩ := digit_eq (mem_sigma.1 (mem_coe.1 hz')).2
    have same : z.2 = z'.2 := by
      have := congrArg ZMod.val e
      rwa [ZMod.val_cast_of_lt b, ZMod.val_cast_of_lt b'] at this
    obtain ⟨i, x⟩ := z
    obtain ⟨i', x'⟩ := z'
    dsimp only at *
    subst same
    obtain rfl : i = i' := by omega
    rfl
theorem sum_ind {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] : ∑ x, ind (P x) = #{x | P x} := by
  rw [← sum_boole]
  exact sum_congr rfl fun _ _ => by unfold ind; congr
/-- The chance of a digit modulo 1,024. -/
def mass (p : ZMod 1024) : ℝ := 𝔼 x : Fq, ind (tick x = p)
theorem card_Fq : (Fintype.card Fq : ℝ) = 8380417 := by rw [ZMod.card]; norm_num [q]
theorem mass_ge (p : ZMod 1024) : 8184 / 8380417 ≤ mass p := by
  rw [mass, expect_eq_sum_div_card, card_univ, card_Fq]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [sum_ind]
  exact_mod_cast many p
theorem mean_tick (f : ZMod 1024 → ℝ) : 𝔼 x : Fq, f (tick x) = ∑ p, mass p * f p := by
  simp only [mass, expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  simp [ind]
theorem sum_mass : ∑ p, mass p = 1 := by simpa using (mean_tick fun _ => 1).symm
theorem two_ticks (p : ZMod 1024) : 𝔼 z : Fq × Fq, ind (tick z.1 + tick z.2 = p) ≤ (1 + 1 / 10 ^ 8) / 1024 := by
  have e : 𝔼 z : Fq × Fq, ind (tick z.1 + tick z.2 = p) = ∑ u, mass u * mass (p - u) := by
    rw [mean_pair, ← mean_tick fun u => mass (p - u)]
    exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => congrArg ind (propext eq_sub_iff_add_eq'.symm)
  let m : ℝ := 8184 / 8380417
  have back : ∑ u, mass (p - u) = 1 := (Equiv.sum_comp (Equiv.subLeft p) mass).trans sum_mass
  have above : ∑ u : ZMod 1024, (mass u - m) = 1 / 8380417 := by
    rw [sum_sub_distrib, sum_mass, sum_const, card_univ, ZMod.card]; norm_num [m]
  have small (u) : mass u - m ≤ 1 / 8380417 :=
    (single_le_sum (f := fun u => mass u - m) (fun u _ => sub_nonneg.2 (mass_ge u)) (mem_univ u)).trans_eq above
  rw [e]
  calc _ ≤ ∑ u, ((mass u - m) * (1 / 8380417) + m * mass u + m * mass (p - u) - m ^ 2) :=
        sum_le_sum fun u _ => by nlinarith [mul_le_mul_of_nonneg_left (small (p - u)) (sub_nonneg.2 (mass_ge u))]
    _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, above, sum_mass, back,
          sum_const, card_univ, ZMod.card]
    _ ≤ _ := by norm_num [m]

/-- The digit in its ring. -/
def round1 (x : Fq) : ZMod (2 ^ 14) := digit x.val
theorem place_eq (x : ZMod (2 ^ 14)) : place x = ZMod.castHom (show 1024 ∣ 2 ^ 14 by decide) (ZMod 1024) (x + 512) := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]; rfl
theorem near (n : ZMod (2 ^ 14)) (p : Fin 1024) :
    𝔼 z : Fq × Fq, ind (place (round1 z.1 + round1 z.2 + n) = p) ≤ (1 + 1 / 10 ^ 8) / Fintype.card (Fin 1024) := by
  let π := ZMod.castHom (show 1024 ∣ 2 ^ 14 by decide) (ZMod 1024)
  refine le_trans (le_of_eq ?_) ((two_ticks ((show ZMod 1024 from p) - π (n + 512))).trans_eq (by simp))
  refine expect_congr rfl fun z _ => congrArg ind (propext ?_)
  rw [place_eq, add_assoc, map_add, map_add, round1, round1, map_natCast, map_natCast]
  exact eq_sub_iff_add_eq.symm
end Graupel.Luck.Hint.Weighs
