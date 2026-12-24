import Ml87.Glaze.JointTest.Statement.Steer
import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Tools.GaussVec
-- A copy of `JointTest.Proof.SteerRare` at the constants of ML-DSA-87.
/-! # A given high part is rarely among the candidates of steering -/
noncomputable section
namespace JointTest.Proof
open Common Common.KeyOnly Function Classical Finset
open scoped ENNReal

/-- An interval of HighBits holds at most 129 of the 2,048 values `4092 x + a`. -/
theorem cell_high (a : Fq) (h : ZMod 16) :
    mean (unif (ZMod (2 ^ 11))) (fun x => ind (useHint false (4092 * (x.val : Fq) + a) = h)) ≤ 129 / 2048 := by
  set b : Fq := a - 523776 * (h.val : Fq) + 261888 with hb
  have lb : b.val < 8380417 := ZMod.val_lt b
  have key : ∀ x : ZMod (2 ^ 11), useHint false (4092 * (x.val : Fq) + a) = h → (4092 * x.val + b.val) % 8380417 ≤ 523776 := by
    intro x e
    obtain ⟨r, r0, r1, hr⟩ := high_low (4092 * (x.val : Fq) + a)
    rw [e] at hr
    have v : ((((4092 * x.val + b.val : ℕ) : Fq).val : ℕ) : ℤ) = r + 261888 :=
      val_of_int (by push_cast; rw [ZMod.natCast_zmod_val, hb]; linear_combination hr) (by omega) (by omega)
    rw [ZMod.val_natCast] at v
    simp only [q] at v
    omega
  have := mean_unif_set {x : ZMod (2 ^ 11) | useHint false (4092 * (x.val : Fq) + a) = h} 129 (by
    have c : ((range 129 : Finset ℕ) : Set ℕ).encard = (129 : ℕ) := by rw [Set.encard_coe_eq_coe_finsetCard, card_range]
    refine c ▸ Set.encard_le_encard_of_injOn (f := fun x => (4092 * x.val + b.val) % 8380417 / 4092) (fun x hx => ?_)
      fun x hx y hy e => ?_
    · have := key x hx
      simp only [coe_range, Set.mem_Iio]; omega
    · have := key x hx
      have := key y hy
      have lx : x.val < 2048 := ZMod.val_lt x
      have ly : y.val < 2048 := ZMod.val_lt y
      have s : ∀ z : ℕ, z < 2048 → (4092 * z + b.val) % 8380417 = 4092 * z + b.val ∨
        (4092 * z + b.val) % 8380417 + 8380417 = 4092 * z + b.val := fun z _ => by omega
      have := s _ lx
      have := s _ ly
      simp only at e
      generalize (4092 * x.val + b.val) % 8380417 = u at *
      generalize (4092 * y.val + b.val) % 8380417 = v at *
      exact ZMod.val_injective _ (by omega))
  rw [ZMod.card] at this
  exact this.trans_eq (by norm_num)

/-- Off a set of at most six places, independent events of chance at most `ε ≤ 1` all hold with chance at most `ε ^ (n - 6)`. -/
theorem all_off {n : ℕ} {α : Type} [Fintype α] [Nonempty α] (E : Fin n → α → Prop) {ε : ℝ≥0∞} (h1 : ε ≤ 1)
    (h : ∀ i, mean (unif α) (fun a => ind (E i a)) ≤ ε) (e : Fin 6 → Fin n) :
    mean (unif (Fin n → α)) (fun x => ind (∀ i, (∀ m, e m ≠ i) → E i (x i))) ≤ ε ^ (n - 6) := by
  have s : ∀ x : Fin n → α, ind (∀ i, (∀ m, e m ≠ i) → E i (x i)) = ∏ i, if i ∈ univ.image e then 1 else ind (E i (x i)) := by
    intro x
    by_cases c : ∀ i, (∀ m, e m ≠ i) → E i (x i)
    · rw [ind_pos c, prod_eq_one fun i _ => ?_]
      split_ifs with hi
      · rfl
      · exact ind_pos (c i (by simpa using hi))
    · rw [ind_neg c]
      push Not at c
      obtain ⟨i, hi, hE⟩ := c
      exact (prod_eq_zero (mem_univ i) (by rw [if_neg (by simpa using hi), ind_neg hE])).symm
  simp only [s]
  rw [unif_pi, Gauss.mean_each_prod (fun _ => unif α) fun i a => if i ∈ univ.image e then 1 else ind (E i a)]
  calc _ ≤ ∏ i, if i ∈ univ.image e then 1 else ε := prod_le_prod' fun i _ => by
        split_ifs
        · exact (mean_const _ _).le
        · exact h i
    _ = ε ^ #(univ.image e)ᶜ := by
        rw [prod_ite, prod_const_one, one_mul, prod_const]
        exact congrArg (ε ^ #·) (Finset.ext fun i => by simp only [mem_filter, mem_univ, true_and, mem_compl])
    _ ≤ ε ^ (n - 6) := by
        refine pow_le_pow_of_le_one zero_le h1 ?_
        have : #(univ.image e) ≤ 6 := card_image_le.trans (by simp)
        rw [card_compl, Fintype.card_fin]; omega

theorem nat_div_le {a b c : ℕ} (hb : b ≠ 0) (hc : c ≠ 0) (h : a * c ≤ b) : (a : ℝ≥0∞) / b ≤ 1 / c := by
  rw [ENNReal.div_le_iff (by exact_mod_cast hb) (ENNReal.natCast_ne_top _), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hc)) (.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast h

theorem rare_figure : ((4096 * 2048 ^ 6 : ℕ) : ℝ≥0∞) * (129 / 2048) ^ (8 * 256 - 6) ≤ 1 / 2 ^ 8000 := by
  have h := nat_div_le (a := 4096 * 2048 ^ 6 * 129 ^ 2042) (b := 2048 ^ 2042) (c := 2 ^ 8000) (pow_ne_zero _ (by decide))
    (pow_ne_zero _ (by decide)) (by decide +kernel)
  rw [Nat.cast_mul, Nat.cast_pow 129, Nat.cast_pow 2048, Nat.cast_pow 2, mul_div_assoc] at h
  rw [show 8 * 256 - 6 = 2042 from rfl, div_eq_mul_inv 129, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
  exact h

theorem union_le {ι α : Type} [Finite ι] (p : PMF α) (E : ι → α → Prop) {ε : ℝ≥0∞} (h : ∀ i, mean p (fun a => ind (E i a)) ≤ ε) :
    mean p (fun a => ind (∃ i, E i a)) ≤ Nat.card ι * ε := by
  haveI := Fintype.ofFinite ι
  refine (mean_ind_mono _ fun a _ ⟨i, e⟩ => ⟨i, mem_univ i, e⟩).trans ((mean_ind_exists_le univ p E).trans ?_)
  exact (sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by rw [nsmul_eq_mul, card_univ, Nat.card_eq_fintype_card])

theorem high_rare' (R : Rules) (p : Public) (w : High) :
    mean (unif (Pad 11)) (fun x => ind (∃ j, R.high p x j = w)) ≤ 1 / 2 ^ 8000 := by
  let E (o : ZMod 512 × Fin 8) (i : Fin (8 * 256)) (a : ZMod (2 ^ 11)) : Prop :=
    useHint false (4092 * (a.val : Fq) + (2046 * R.signers + p.1.2.app (modq (offsetVec o)) i)) = w i
  refine (mean_ind_mono _ (E' := fun x => ∃ u : (ZMod 512 × Fin 8) × (Fin 6 → Fin (8 * 256)),
    ∀ i, (∀ m, u.2 m ≠ i) → E u.1 i (x i)) ?_).trans ?_
  · rintro x - ⟨j, rfl⟩
    refine ⟨(R.offset p x, R.near p x), fun i hi => ?_⟩
    have m : R.move p x j i = 0 := by rw [Rules.move, if_neg fun ⟨n, e, _⟩ => hi n e]
    show _ = highBits (R.point p x) i + (R.move p x j i : ZMod 16)
    rw [m, Int.cast_zero, add_zero, highBits_form]
    exact congrArg (useHint false) (add_assoc ..).symm
  · have h := union_le (unif (Pad 11)) (fun (u : (ZMod 512 × Fin 8) × (Fin 6 → Fin (8 * 256))) x =>
      ∀ i, (∀ m, u.2 m ≠ i) → E u.1 i (x i)) fun u =>
        all_off (E u.1) (ε := 129 / 2048) (ENNReal.div_le_of_le_mul (by norm_num)) (fun i => cell_high _ _) u.2
    rw [Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_fin] at h
    exact h.trans rare_figure
end JointTest.Proof
