import Aggregate.Flat.Statement.Rounds
import Aggregate.Inner.Proof.Verifier.Mass
open Compressed

/-! # The field of the ring rounds, and the mass of a draw -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Polynomial Aggregate.Iop Aggregate.Iop.Inner IntermediateField

instance primeQ : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

theorem no_root {p k : ℕ} (hk : 8380416 = p * k) (hpow : 7 ^ k % 8380417 ≠ 1) (b : ZMod 8380417) : b ^ p ≠ 7 := by
  intro hb
  have hp : p ≠ 0 := by rintro rfl; omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hp] at hb
    exact absurd hb (by decide)
  have h1 : b ^ (8380417 - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb0
  rw [show 8380417 - 1 = p * k from hk, pow_mul, hb, show (7 : ZMod 8380417) = ((7 : ℕ) : ZMod 8380417) by simp,
    cast_pow_mod, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < 8380417)] at h1
  exact hpow h1

theorem six_irreducible : Irreducible (X ^ 6 - C 7 : (ZMod 8380417)[X]) := by
  have h3 := no_root (p := 3) (k := 2793472) (by norm_num) (by decide +kernel)
  have h2 := no_root (p := 2) (k := 4190208) (by norm_num) (by decide +kernel)
  refine X_pow_mul_sub_C_irreducible (n := 2) (m := 3) (X_pow_sub_C_irreducible_of_prime Nat.prime_three h3) ?_
  intro E _ _ x hx
  have hi : IsIntegral (ZMod 8380417) x := not_not.mp fun h => by
    simpa only [degree_zero, degree_X_pow_sub_C (show 0 < 3 by norm_num), WithBot.natCast_ne_bot] using
      congr_arg degree (hx.symm.trans (dif_neg h))
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => h2 (Algebra.norm _ b) ?_
  rw [← map_pow, hb, ← adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen, hx, hi, adjoin.powerBasis_dim]
  norm_num

instance : Fact (Irreducible (X ^ 6 - C 7 : (ZMod 8380417)[X])) := ⟨six_irreducible⟩

theorem monicF : (X ^ 6 - C 7 : (ZMod 8380417)[X]).Monic := monic_X_pow_sub_C 7 (by norm_num)

section
variable {m : ℕ} [Fact m.Prime] {d : ℕ} {c : ZMod m}
theorem monic_root (hd : 0 < d) : (X ^ d - C c : (ZMod m)[X]).Monic := monic_X_pow_sub_C c hd.ne'
/-- The coefficients of a sum of powers of the root. -/
theorem coeff_root_sum (hd : 0 < d) (v : ℕ → ZMod m) {t : ℕ} (ht : t < d) :
    (AdjoinRoot.modByMonicHom (monic_root (c := c) hd) (∑ t ∈ range d, algebraMap _ (AdjoinRoot (X ^ d - C c)) (v t) *
      AdjoinRoot.root _ ^ t)).coeff t = v t := by
  have h1 : ∑ t ∈ range d, algebraMap _ (AdjoinRoot (X ^ d - C c)) (v t) * AdjoinRoot.root _ ^ t =
      AdjoinRoot.mk _ (∑ t ∈ range d, monomial t (v t)) := by
    rw [map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
    rfl
  have h2 : (∑ t ∈ range d, monomial t (v t)).degree < (X ^ d - C c : (ZMod m)[X]).degree := by
    rw [degree_X_pow_sub_C hd]
    refine lt_of_le_of_lt (degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 ?_)
    exact fun t ht => lt_of_le_of_lt (degree_monomial_le _ _) (WithBot.coe_lt_coe.2 (mem_range.1 ht))
  rw [h1, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (monic_root hd)).2 h2, finsetSum_coeff, sum_eq_single t]
  · simp
  · intro u _ hu; rw [coeff_monomial, if_neg hu]
  · intro h; exact absurd (mem_range.2 ht) h
end
theorem coeff_sum (v : ℕ → ZMod 8380417) {t : ℕ} (ht : t < 6) :
    (AdjoinRoot.modByMonicHom monicF (∑ t ∈ range 6, algebraMap _ F (v t) * AdjoinRoot.root _ ^ t)).coeff t = v t :=
  coeff_root_sum (by norm_num) v ht

theorem ofCoords_eq (v : ℕ → ℕ) :
    ofCoords v = ∑ t ∈ range 6, algebraMap (ZMod 8380417) F (v t) * AdjoinRoot.root _ ^ t :=
  sum_congr rfl fun t _ => by rw [map_natCast]

theorem ofCoords_coord (f : F) : ofCoords (coord f) = f := by
  have hd : (AdjoinRoot.modByMonicHom monicF f).natDegree < 6 := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective f
    have := natDegree_modByMonic_lt g monicF (by
      intro e; have := congrArg natDegree e; rw [natDegree_X_pow_sub_C] at this; simp at this)
    rwa [natDegree_X_pow_sub_C] at this
  conv_rhs => rw [← AdjoinRoot.mk_leftInverse monicF f, as_sum_range' _ 6 hd, map_sum]
  rw [ofCoords_eq]
  refine sum_congr rfl fun t _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, coord, ZMod.natCast_zmod_val]
  rfl

/-- The largest mass of a draw. -/
def epsF : ℚ := (8396808 / 2 ^ 46) ^ 6

theorem word_mass (v : ZMod 8380417) :
    chance {w : Word | ((w.val % 2 ^ 23 + 8191 * (w.val / 2 ^ 32 % 2 ^ 23) : ℕ) : ZMod 8380417) = v} ≤ 8396808 / 2 ^ 46 := by
  let wide (w : Word) : ℕ := w.val % 2 ^ 23 + 2 ^ 23 * (w.val / 2 ^ 32 % 2 ^ 23)
  have same (w : Word) : ((w.val % 2 ^ 23 + 8191 * (w.val / 2 ^ 32 % 2 ^ 23) : ℕ) : ZMod 8380417) = wide w :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by simp only [wide]; omega)
  simp only [same]
  let T : Finset (ℕ × ℕ × ℕ) := range 8396808 ×ˢ range (2 ^ 9) ×ˢ range (2 ^ 9)
  have h : {w : Word | (wide w : ZMod 8380417) = v}.ncard ≤ (↑T : Set (ℕ × ℕ × ℕ)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun w => (wide w / 8380417, w.val / 2 ^ 23 % 2 ^ 9, w.val / 2 ^ 55))
      (fun w _ => ?_) (fun w hw w' hw' hww => ?_) T.finite_toSet
    · have h1 := w.2
      simp only [T, coe_product, coe_range, Set.mem_prod, Set.mem_Iio, wide]
      omega
    · have hmod : wide w % 8380417 = wide w' % 8380417 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hw.trans hw'.symm)
      simp only [Prod.mk.injEq] at hww
      have hwide : wide w = wide w' := by rw [← Nat.div_add_mod (wide w) 8380417, hmod, hww.1, Nat.div_add_mod]
      have h1 := w.2
      have h2 := w'.2
      have h3 := hww.2.1
      have h4 := hww.2.2
      simp only [wide] at hwide
      exact Fin.ext (by omega)
  rw [Set.ncard_coe_finset] at h
  simp only [T, card_product, card_range] at h
  rw [OpFrame.chance_eq, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : (({w : Word | (wide w : ZMod 8380417) = v}.ncard : ℕ) : ℚ) ≤ 8396808 * (2 ^ 9 * 2 ^ 9) := by exact_mod_cast h
  push_cast
  nlinarith

theorem drawF_mass (v : F) : chance {ws : Fin 6 → Word | drawF ws = v} ≤ epsF := by
  let U : Fin 6 → Set Word := fun t => {w | ((w.val % 2 ^ 23 + 8191 * (w.val / 2 ^ 32 % 2 ^ 23) : ℕ) : ZMod 8380417) =
    (AdjoinRoot.modByMonicHom monicF v).coeff t}
  refine le_trans (chance_mono (B := {ws | ∀ t, ws t ∈ U t}) fun ws hws t => ?_) ?_
  · have h := coeff_sum (fun t => (((point ws t).val % 2 ^ 23 + 8191 * ((point ws t).val / 2 ^ 32 % 2 ^ 23) : ℕ) :
      ZMod 8380417)) t.2
    rw [← ofCoords_eq, show ofCoords _ = v from hws] at h
    simpa only [U, point, dif_pos t.2, Set.mem_ofPred_eq] using h.symm
  · rw [chance_pi, epsF]
    refine le_trans (prod_le_prod₀ (fun t _ => chance_nonneg _) fun t _ => word_mass _) (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]

end Aggregate.Flat
