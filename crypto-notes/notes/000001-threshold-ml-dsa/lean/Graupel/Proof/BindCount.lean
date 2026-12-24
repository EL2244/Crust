import Graupel.Proof.BindGap
import Graupel.Proof.BindSlot
import Graupel.Proof.RangeUnion
open Common
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Graupel.Reshare.Range
open Common (unif mean ind)
open scoped ENNReal

theorem packing (I : Ideal RQ) (B : ℕ) {g : ℕ} (hg : 0 < g) (h : ∀ v : Coefficients, ringElement v ∈ I → (∀ k, |v k| < g) → v = 0) :
    Nat.card {x // x ∈ I ∧ Small B x} ≤ (2 * B / g + 1) ^ 15360 := by
  choose v hv he using fun x : {x // x ∈ I ∧ Small B x} => small_iff.1 x.2.2
  have hb : ∀ x k, (v x k + B).toNat / g < 2 * B / g + 1 := fun x k =>
    Nat.lt_succ_of_le (Nat.div_le_div_right (by have := abs_lt.1 (hv x k); omega))
  have := Nat.card_le_card_of_injective (fun x k => (⟨_, hb x k⟩ : Fin (2 * B / g + 1))) fun x y hxy => by
    have h0 : v x - v y = 0 := h _ (by rw [red_sub, he, he]; exact I.sub_mem x.2.1 y.2.1) fun k => by
      have e := congrArg Fin.val (congrFun hxy k)
      have a := abs_lt.1 (hv x k)
      have b := abs_lt.1 (hv y k)
      have c := Nat.div_add_mod (v x k + B).toNat g
      have d := Nat.div_add_mod (v y k + B).toNat g
      have c' := Nat.mod_lt (v x k + B).toNat hg
      have d' := Nat.mod_lt (v y k + B).toNat hg
      simp only at e
      rw [e] at c
      generalize g * ((v y k + B).toNat / g) = t at c d
      rw [Pi.sub_apply, abs_lt]; omega
    exact Subtype.ext (by rw [← he, ← he, sub_eq_zero.1 h0])
  rwa [Nat.card_fun, Nat.card_fin, Nat.card_fin] at this
theorem count_le {B : ℕ} (I : Ideal RQ) (hI : ¬ ∀ x ∈ I, Small B x → x = 0) :
    (Nat.card {x // x ∈ I ∧ Small B x} : ℝ) ≤ (3 * (16 * √77) * B / Q) ^ 15360 * Nat.card I := by
  have hex : ∃ M : ℕ, M < B ∧ ∃ v : Coefficients, v ≠ 0 ∧ ringElement v ∈ I ∧ ∀ k, |v k| ≤ M := by
    push Not at hI
    obtain ⟨x, hx, hs, h0⟩ := hI
    obtain ⟨v, hv, rfl⟩ := small_iff.1 hs
    have := (abs_nonneg _).trans_lt (hv 0)
    exact ⟨B - 1, by omega, v, fun e => h0 (e ▸ red_zero), hx, fun k => by have := hv k; omega⟩
  obtain ⟨hgB, v, hv, hvI, hvg⟩ := Nat.find_spec hex
  have hmin := fun m => @Nat.find_min _ _ hex m
  generalize Nat.find hex = g at hgB hvg hmin
  have hg : 0 < g := Nat.pos_of_ne_zero fun h0 => hv (funext fun k => by simpa [h0] using hvg k)
  have h1 := packing I B hg fun w hw hs => by
    by_contra h0
    exact hmin (g - 1) (by omega) ⟨by omega, w, h0, hw, fun k => by have := hs k; omega⟩
  obtain ⟨hfin, h2⟩ := gapAt (I.comap (Ideal.Quotient.mk _)) v g hv hvI hvg
  have h3 := Nat.card_le_card_of_surjective _ (Ideal.quotientMap_surjective (I := I) (H := le_rfl) Ideal.Quotient.mk_surjective)
  have h4 := Submodule.card_eq_card_quotient_mul_card I
  rw [Nat.card_eq_fintype_card, card_RQ] at h4
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h5 : ((2 * B / g + 1 : ℕ) : ℝ) ≤ 3 * B / g := by
    have a : ((2 * B / g : ℕ) : ℝ) ≤ 2 * B / g := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := 2 * B) (n := g)
    have b : (1 : ℝ) ≤ B / g := (one_le_div hg').2 (by exact_mod_cast hgB.le)
    rw [Nat.cast_add, Nat.cast_one, show (3 : ℝ) * B / g = 2 * B / g + B / g by ring]; linarith
  have : Finite (RQ ⧸ I) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hN : (0 : ℝ) < Nat.card (RQ ⧸ I) := by exact_mod_cast Nat.card_pos
  generalize 15360 = n at h1 h2 h4 ⊢
  refine le_of_mul_le_mul_right ?_ hN
  rw [mul_assoc _ (Nat.card I : ℝ), ← Nat.cast_mul (Nat.card I), ← h4, Nat.cast_pow, ← mul_pow, div_mul_cancel₀ _ hQ.ne',
    show 3 * (16 * √77) * B = 3 * B / g * (16 * √77 * g) by field_simp, mul_pow]
  exact mul_le_mul ((Nat.cast_le.2 h1).trans (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) h5 n))
    ((Nat.cast_le.2 h3).trans h2) hN.le (by positivity)
theorem share_le {B : ℕ} (hB : (B : ℝ) ≤ 2 ^ (92.01 : ℝ)) : 3 * (16 * √77) * B / Q ≤ 2 ^ (-66.08 : ℝ) := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 := rpow_lt_nat (Q * 5 / 2106) 15809 100 (e := 158.09) (by norm_num) (by norm_num) (by decide +kernel)
  have h2 : ((Q * 5 / 2106 : ℕ) : ℝ) ≤ Q * 5 / 2106 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := Q * 5) (n := 2106)
  have h3 : (2 : ℝ) ^ (92.01 : ℝ) = 2 ^ (-66.08 : ℝ) * 2 ^ (158.09 : ℝ) := by rw [← Real.rpow_add two_pos]; norm_num
  have h4 : (0 : ℝ) < 2 ^ (-66.08 : ℝ) := by positivity
  rw [div_le_iff₀ hQ]
  calc 3 * (16 * √77) * B ≤ 3 * 140.4 * (2 ^ (-66.08 : ℝ) * (Q * 5 / 2106)) :=
        mul_le_mul (by linarith [kappa_le]) (hB.trans (h3 ▸ mul_le_mul_of_nonneg_left (h1.le.trans h2) h4.le))
          (by positivity) (by norm_num)
    _ = _ := by ring

theorem chance_onto {G H : Type} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f)
    (E : H → Prop) : chance (unif G) (fun g => E (f g)) = chance (unif H) E := by
  have each (b : H) : (unif G).map f b = (unif G).map f 0 := by
    obtain ⟨a, rfl⟩ := hf b
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
    rw [← (Equiv.addRight a).tsum_eq]
    refine tsum_congr fun x => if_congr ?_ rfl rfl
    simp [eq_comm]
  have : (unif G).map f = unif H := by
    ext b
    have one := ((unif G).map f).tsum_coe
    rw [tsum_fintype, sum_congr rfl fun x _ => each x, sum_const, nsmul_eq_mul, card_univ, mul_comm] at one
    rw [each, PMF.uniformOfFintype_apply]
    exact ENNReal.eq_inv_of_mul_eq_one_left one
  rw [← this, chance_eq, chance_eq, mean_map]
theorem nat_le_ennreal {k : ℕ} {e x : ℝ} (h : (k : ℝ) ≤ 2 ^ e * x) : (k : ℝ≥0∞) ≤ 2 ^ e * ENNReal.ofReal x := by
  have := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos two_pos,
    ENNReal.ofReal_ofNat] at this
theorem multiple_chance {B : ℕ} (hB : (B : ℝ) ≤ 2 ^ (92.01 : ℝ)) {G : Type} [AddGroup G] [Fintype G] (f : G →+ RQ)
    (I : Ideal RQ) (hf : ∀ x, x ∈ I ↔ ∃ g, f g = x) (hI : ¬ ∀ x ∈ I, Small B x → x = 0) :
    chance (unif G) (fun g => Multiple B (f g)) ≤ 64 * 2 ^ (-66.08 * 15360 : ℝ) := by
  rw [show chance (unif G) (fun g => Multiple B (f g)) = chance (unif I) fun z => Multiple B z from
    chance_onto (f.codRestrict I fun g => (hf _).2 ⟨g, rfl⟩) (fun z => by
      obtain ⟨g, hg⟩ := (hf _).1 z.2; exact ⟨g, Subtype.ext hg⟩) fun z => Multiple B z]
  refine le_trans (chance_mono _ (E' := fun z : I => ∃ d : Fin 64, Small B ((d.val + 1 : ℕ) * z.1)) fun z _ ⟨d, h1, h2, h3⟩ =>
    ⟨⟨d - 1, by omega⟩, by rwa [show d - 1 + 1 = d by omega]⟩) ((chance_exists_le _ _ (2 ^ (-66.08 * 15360 : ℝ)) fun d => ?_).trans
      (by rw [Fintype.card_fin, Nat.cast_ofNat]))
  have hk : {z : I | Small B ((d.val + 1 : ℕ) * z.1)}.encard ≤ Nat.card {x // x ∈ I ∧ Small B x} := by
    rw [← Set.Finite.cast_ncard_eq (Set.toFinite _), Nat.cast_le, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun z => ⟨(d.val + 1 : ℕ) * z.1.1, I.mul_mem_left _ z.1.2, z.2⟩) fun z z' h =>
      Subtype.ext (Subtype.ext ((isUnit_nat (by omega) (by omega)).mul_left_cancel (congrArg Subtype.val h)))
  rw [chance_eq]
  refine (mean_unif_set _ _ hk).trans (ENNReal.div_le_of_le_mul ?_)
  rw [← Nat.card_eq_fintype_card, ← ENNReal.ofReal_natCast (Nat.card I)]
  refine nat_le_ennreal ((count_le I hI).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  rw [Real.rpow_mul (by norm_num), show (15360 : ℝ) = (15360 : ℕ) by norm_num, Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity) (share_le hB) _

end Graupel.Proof.Bind
