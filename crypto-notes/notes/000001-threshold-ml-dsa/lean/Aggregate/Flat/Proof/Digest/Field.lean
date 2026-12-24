import Aggregate.Flat.Proof.Digest.Ring
import Aggregate.Flat.Statement.DigestRounds
open Compressed

/-! # The fields of the rounds over the two primes -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Polynomial Aggregate.Iop Aggregate.Iop.Inner IntermediateField

/-! ## Extensions by a root of `X^d - c` -/

section Root
variable {m : ℕ} [Fact m.Prime] {d : ℕ} {c : ZMod m}

/-- An extension by a root of `X^d - c`, with coordinates by division, meets the tests of `Ext.Ok`. -/
theorem ext_ok (hd : 0 < d) (A : Ext (AdjoinRoot (X ^ d - C c))) (hA : A.d = d) (hx : A.x = AdjoinRoot.root _)
    (hc : ∀ f t, A.coord f t = ((AdjoinRoot.modByMonicHom (monic_root (c := c) hd) f).coeff t).val) {k : ℕ} (hk : k ≤ d)
    (hm : ∀ f, chance {w | A.draw w = f} ≤ A.ε) : A.Ok m k := by
  unfold Ext.Ok Ext.of
  rw [hA, hx]
  refine ⟨hk, fun f t => by rw [hc]; exact ZMod.val_lt _, fun f => ?_, fun v hv t ht => ?_, hm⟩
  · have hd' : (AdjoinRoot.modByMonicHom (monic_root (c := c) hd) f).natDegree < d := by
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective f
      have := natDegree_modByMonic_lt g (monic_root (c := c) hd) (by
        intro e; have := congrArg natDegree e; rw [natDegree_X_pow_sub_C] at this; simp at this; omega)
      rwa [natDegree_X_pow_sub_C] at this
    conv_rhs => rw [← AdjoinRoot.mk_leftInverse (monic_root (c := c) hd) f, as_sum_range' _ d hd', map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, hc, ← map_natCast
      (algebraMap (ZMod m) (AdjoinRoot (X ^ d - C c))), ZMod.natCast_zmod_val]
    rfl
  · have := coeff_root_sum (c := c) hd v ht
    rwa [hv, map_zero, coeff_zero, eq_comm] at this
end Root

/-- If coordinate `t` of a draw is `g` of word `t`, the mass of a draw is the product of the masses of words. -/
theorem root_mass {m : ℕ} [Fact m.Prime] {d : ℕ} {c : ZMod m} (hd : 0 < d) (g : Word → ℕ) {ε : ℚ}
    (hg : ∀ v : ZMod m, chance {w : Word | (g w : ZMod m) = v} ≤ ε) (f : AdjoinRoot (X ^ d - C c)) :
    chance {ws : Fin d → Word | ∑ t : Fin d, (g (ws t) : AdjoinRoot (X ^ d - C c)) * AdjoinRoot.root _ ^ t.val = f} ≤ ε ^ d := by
  let U : Fin d → Set Word := fun t => {w | (g w : ZMod m) = (AdjoinRoot.modByMonicHom (monic_root (c := c) hd) f).coeff t}
  refine le_trans (chance_mono (B := {ws | ∀ t, ws t ∈ U t}) fun ws hws t => ?_) ?_
  · have h := coeff_root_sum (c := c) hd (fun t => (g (point ws t) : ZMod m)) t.2
    have e : ∑ t ∈ range d, algebraMap (ZMod m) (AdjoinRoot (X ^ d - C c)) (g (point ws t) : ZMod m) *
        AdjoinRoot.root _ ^ t = f := by
      rw [sum_range, ← show _ = f from hws]
      simp only [point, Fin.is_lt, dif_pos, map_natCast]
    rw [e] at h
    simpa only [U, point, dif_pos t.2, Set.mem_ofPred_eq] using h.symm
  · rw [chance_pi]
    refine le_trans (prod_le_prod₀ (fun t _ => chance_nonneg _) fun t _ => hg _) (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]

/-! ## The prime of the digest -/

theorem prime_p : p.Prime := by
  refine lucas_primality 2199021936641 3 (by reduce_mod_char) fun r hr hd => ?_
  have h : r ∣ 2 ^ 13 * 5 * 53687059 := by norm_num at hd ⊢; exact hd
  have h' : r = 2 ∨ r = 5 ∨ r = 53687059 := by
    rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
      · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).1 h))
    · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h))
  rcases h' with rfl | rfl | rfl <;> reduce_mod_char <;> decide
instance : Fact p.Prime := ⟨prime_p⟩

theorem not_square {a : ZMod p} (h0 : a ≠ 0) (ha : a ^ 1099510968320 ≠ 1) (b : ZMod p) : b ^ 2 ≠ a := by
  intro hb
  have hb0 : b ≠ 0 := by rintro rfl; rw [zero_pow two_ne_zero] at hb; exact absurd hb.symm h0
  have h1 : b ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb0
  rw [show p - 1 = 2 * 1099510968320 by norm_num, pow_mul, hb] at h1
  exact ha h1

theorem four_irreducible : Irreducible (X ^ 4 - C 3 : (ZMod p)[X]) := by
  have h3 := not_square (a := 3) (by decide) (by show (3 : ZMod 2199021936641) ^ 1099510968320 ≠ 1; reduce_mod_char; decide)
  have h3' := not_square (a := -3) (by decide) (by show (-3 : ZMod 2199021936641) ^ 1099510968320 ≠ 1; reduce_mod_char; decide)
  refine X_pow_mul_sub_C_irreducible (n := 2) (m := 2) (X_pow_sub_C_irreducible_of_prime Nat.prime_two h3) ?_
  intro E _ _ x hx
  have hi : IsIntegral (ZMod p) x := not_not.mp fun h => by
    simpa only [degree_zero, degree_X_pow_sub_C (show 0 < 2 by norm_num), WithBot.natCast_ne_bot] using
      congr_arg degree (hx.symm.trans (dif_neg h))
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => h3' (Algebra.norm _ b) ?_
  rw [← map_pow, hb, ← adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [minpoly_gen, hx, hi, adjoin.powerBasis_dim]

instance : Fact (Irreducible (X ^ 4 - C 3 : (ZMod p)[X])) := ⟨four_irreducible⟩

/-! ## The two fields at 142 bits -/

theorem six_ok : six.Ok 8380417 6 :=
  ext_ok (by norm_num) six rfl rfl (fun _ _ => rfl) le_rfl drawF_mass

theorem word_mass_p (v : ZMod p) : chance {w : Word | ((w.val : ℕ) : ZMod p) = v} ≤ ((2 ^ 64 / p + 1 : ℕ) : ℚ) / 2 ^ 64 := by
  have h : {w : Word | ((w.val : ℕ) : ZMod p) = v}.ncard ≤ 2 ^ 64 / p + 1 := by
    refine (Set.ncard_le_ncard_of_injOn (fun w : Word => w.val / p) (t := ↑(range (2 ^ 64 / p + 1))) (fun w _ => ?_)
      (fun w hw w' hw' e => Fin.ext ?_) (finite_toSet _)).trans (by rw [Set.ncard_coe_finset, card_range])
    · simp only [coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right w.2.le)
    · have hm : w.val % p = w'.val % p := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hw.trans hw'.symm)
      rw [← Nat.div_add_mod w.val p, ← Nat.div_add_mod w'.val p, hm]
      exact congrArg (p * · + _) e
  rw [OpFrame.chance_eq, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 h) (by positivity)

theorem four_ok : four.Ok p 2 :=
  ext_ok (by norm_num) four rfl rfl (fun _ _ => rfl) (by norm_num) (root_mass (by norm_num) Fin.val word_mass_p)

/-- The rounds over the two primes at 142 bits. -/
theorem ring142 (S : Digested) (z) (hS : S.Ok) (h : (∃ j < S.s, ¬ S.Ring j (z j)) ∨ ¬ S.Opens z) : Circuit.Rounds.Prot.Doomed κ
    (fun o => (∀ y t, o.V y t < 2 ^ 64) → S.Summed six four o z) (S.ringTwo six four 8 8 (some 6)) :=
  (DigestRing.digestRingSound six four S z (1 / 2 ^ 142) 8 8 (some 6) six_ok four_ok hS (by norm_num) (by norm_num) (by simp)
    (by decide +kernel) (by decide +kernel) h).1 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Aggregate.Flat
