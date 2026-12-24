import Common.LowBits.Proof.SignsPlan
import Common.LowBits.Proof.Chance
import Common.Regularity.Proof.MeanAdj
/-! # The product of a uniform row with a fixed vector, and short vectors with many common roots -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity _root_.Common.Regularity.Ring _root_.Common.Regularity.Slots
open scoped BigOperators
attribute [local irreducible] ideal

/-- Over independent coordinates, means multiply. -/
theorem expect_prod_pi {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] (φ : ι → X → ℝ) :
    𝔼 w : ι → X, ∏ i, φ i (w i) = ∏ i, 𝔼 x, φ i x := by
  simp only [expect_eq_sum_div_card, card_univ, prod_div_distrib, prod_const, Fintype.card_fun, Nat.cast_pow]
  rw [Fintype.prod_sum]

theorem onto_of_card {X Y : Type} [Fintype Y] (S : Finset X) (f : X → Y) (inj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    (h : Fintype.card Y ≤ #S) (w : Y) : ∃ x ∈ S, f x = w :=
  surjOn_of_injOn_of_card_le (t := univ) f (fun _ _ => mem_univ _) inj h (mem_univ w)
theorem chance_le_of_inj {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] (P : X → Prop) (f : X → Y)
    (inj : ∀ x y, P x → P y → f x = f y → x = y) : chance (unif X) P ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
  rw [chance_unif, expect_eq_sum_div_card, sum_boole, card_univ]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
  exact card_le_card_of_injOn (t := univ) f (fun _ _ => mem_univ _) fun x hx y hy =>
    inj x y (mem_filter.1 hx).2 (mem_filter.1 hy).2
theorem chance_all {V X : Type} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] {m : ℕ} (e : V ≃ (Fin m → X))
    (P : X → Prop) : chance (unif V) (fun v => ∀ j, P (e v j)) = chance (unif X) P ^ m := by
  rw [chance_unif, chance_unif, ← expect_parts e]
  refine expect_congr rfl fun v _ => ?_
  rw [Fintype.prod_boole]
  congr
theorem expect_onto {X W : Type} [AddCommGroup X] [AddCommGroup W] [Fintype X] [Fintype W] (f : X →+ W)
    (onto : ∀ w, ∃ x, f x = w) (Φ : W → ℝ) : 𝔼 x, Φ (f x) = 𝔼 w, Φ w :=
  expect_hom f univ (fun w => iff_of_true (mem_univ w) (onto w)) Φ
theorem card_pi (m : ℕ) (X : Type) [Fintype X] : Fintype.card (Fin m → X) = Fintype.card X ^ m := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- The roots at which some element of `v` does not vanish. -/
def alive (v : Vec 5 Fq) : Finset (Fin 256) := {i | ∃ j, ev (rt i) (elt v j) ≠ 0}
theorem mem_alive {v : Vec 5 Fq} {i : Fin 256} : i ∈ alive v ↔ ∃ j, ev (rt i) (elt v j) ≠ 0 := by
  simp only [alive, mem_filter, mem_univ, true_and]

theorem reach (v : Vec 5 Fq) {x : Fin 256 → Fq} (hx : x ∈ ideal (alive v)) :
    ∃ c : Fin 5 → Fin 256 → Fq, (fun e => ∑ j, ringMul (c j) v j e) = x := by
  rw [mem_ideal] at hx
  have pick : ∀ i, ∃ d : Fin 5 → Fq, ∑ j, d j * ev (rt i) (elt v j) = ev (rt i) x := fun i => by
    by_cases hi : i ∈ alive v
    · obtain ⟨r, hr⟩ := mem_alive.1 hi
      refine ⟨Pi.single r (ev (rt i) x / ev (rt i) (elt v r)), ?_⟩
      rw [sum_eq_single r (fun r' _ h => by rw [Pi.single_eq_of_ne h, zero_mul]) (by simp), Pi.single_eq_same,
        div_mul_cancel₀ _ hr]
    · exact ⟨0, by simp only [Pi.zero_apply, zero_mul, sum_const_zero, hx i hi]⟩
  choose d hd using pick
  refine ⟨fun j => evE.symm fun i => d i j, ev_injective (funext fun i => ?_)⟩
  show ev (rt i) _ = ev (rt i) x
  rw [ev_sum, ← hd i]
  refine sum_congr rfl fun j _ => ?_
  rw [ev_ringMul (rt_pow i), ← evE_apply, Equiv.apply_symm_apply]

theorem card_le_ideal {J : Finset (Fin 256)} {m : ℕ} (hJ : #J = m) : Fintype.card (Fin m → Fq) ≤ #(ideal J) := by
  rw [card_pi, ZMod.card, idealCard, hJ]
/-- One of the first 237 places. -/
def early (e : Fin 237) : Fin 256 := ⟨e, by omega⟩
/-- The first 237 coefficients of an element of the ideal take all values. -/
theorem heads {K : Finset (Fin 256)} (hK : 237 ≤ #K) (w : Fin 237 → Fq) : ∃ x ∈ ideal K, ∀ e, x (early e) = w e := by
  obtain ⟨J, sub, hJ⟩ := exists_subset_card_eq hK
  obtain ⟨x, hx, e⟩ := onto_of_card (ideal J) (fun x e => x (early e)) (fun x hx y hy h =>
    sub_eq_zero.1 (determined J 0 (by omega) _ (sub_mem hx hy) fun e _ he =>
      sub_eq_zero.2 (congrFun h ⟨e, by omega⟩))) (card_le_ideal hJ) w
  exact ⟨x, mem_ideal.2 fun i hi => mem_ideal.1 hx i fun h => hi (sub h), congrFun e⟩

/-- The first 237 coefficients of the product of a row with `v`. -/
def head (v : Vec 5 Fq) : (Fin 5 → Fin 256 → Fq) →+ (Fin 237 → Fq) :=
  AddMonoidHom.mk' (fun c e => ∑ j, ringMul (c j) v j (early e)) fun c c' => by
    funext e
    simp only [Pi.add_apply, ringMul_left_add, sum_add_distrib]
theorem head_apply (v : Vec 5 Fq) (c : Fin 5 → Fin 256 → Fq) (e : Fin 237) :
    head v c e = ∑ j, ringMul (c j) v j (early e) := rfl
theorem expect_head {v : Vec 5 Fq} (hv : 237 ≤ #(alive v)) (φ : Fin 237 → Fq → ℝ) :
    𝔼 c, ∏ e, φ e (head v c e) = ∏ e, 𝔼 x, φ e x := by
  rw [← expect_prod_pi]
  refine expect_onto (head v) (fun w => ?_) fun w => ∏ e, φ e (w e)
  obtain ⟨x, hx, h⟩ := heads hv w
  obtain ⟨c, rfl⟩ := reach v hx
  exact ⟨c, funext h⟩

/-- A coefficient of the key, from its index. -/
def digit (d : Fin 9) : Fq := ((-4 + (d.val : ℤ) : ℤ) : Fq)
theorem digit_injective : Function.Injective digit := by decide +kernel
/-- A short polynomial vanishes at 20 given roots with chance at most `9^-20`. -/
theorem vanish_le {J : Finset (Fin 256)} (hJ : #J = 20) :
    chance (unif (Fin 256 → Fin 9)) (fun p => ∀ i ∈ J, ev (rt i) (fun e => digit (p e)) = 0) ≤ 1 / 9 ^ 20 := by
  refine (chance_le_of_inj _ (fun p (e : Fin 236) => p ⟨e + 20, by omega⟩) fun p p' hp hp' h => ?_).trans_eq ?_
  · have z := low_zero J ((fun e => digit (p e)) - fun e => digit (p' e)) (fun k hk => by
      have := congrFun h ⟨k - 20, by omega⟩
      simp only [show (k : ℕ) - 20 + 20 = k by omega] at this
      exact sub_eq_zero.2 (congrArg digit this)) fun i hi => by rw [ev_sub, hp i hi, hp' i hi, sub_zero]
    exact funext fun e => digit_injective (sub_eq_zero.1 (congrFun z e))
  · rw [card_pi, card_pi, Fintype.card_fin]
    norm_num
end Common.LowBits
