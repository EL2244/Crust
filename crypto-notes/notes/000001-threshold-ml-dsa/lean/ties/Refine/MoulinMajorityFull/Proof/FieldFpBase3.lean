import Refine.MoulinMajorityFull.Proof.FieldFpBase2
import Refine.MoulinMajorityFull.Proof.Laws
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

theorem P_eq' : field.P = ok 16476570255361#u64 := by
  obtain ⟨y, hy, hv⟩ := spec_imp_exists P_spec
  rw [hy]; congr 1; exact UScalar.eq_of_val_eq (by rw [hv]; rfl)

@[step] theorem shorter_spec {F : Type} (a b : Slice F) :
    field.shorter a b ⦃ r => r.val = min a.val.length b.val.length ⦄ := by
  unfold field.shorter
  by_cases h : a.len < b.len <;> simp [h] <;> scalar_tac

theorem natAt_cast (l : List field.Fp) (k : ℕ) : ((natAt l k : ℕ) : Fp) = (l.map fpOf).getD k 0 := by
  unfold natAt
  rcases Nat.lt_or_ge k l.length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
      List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]; rfl
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ (by simpa using h)]; simp

theorem fp_dot_spec' (a b : Slice field.Fp) (ha : ∀ x ∈ a.val, FpOk x) (hb : ∀ x ∈ b.val, FpOk x)
    (hn : min a.val.length b.val.length < 2 ^ 32) :
    field.Fp.dot a b ⦃ r => FpOk r ∧ fpOf r = dotOf fpOf a.val b.val ⦄ := by
  unfold field.Fp.dot
  step*
  apply spec_bind (fp_dot_loop_spec a b count 0#u128 0#usize ha hb (by rw [count_post]; exact min_le_left _ _)
    (by rw [count_post]; exact min_le_right _ _) (by omega) (by simp) (by simp [dotNat]))
  intro sum hs
  have hle := dotNat_le ha hb count.val
  step*
  refine ⟨r_post, ?_⟩
  rw [r_post1, hs, count_post, dotOf, dotNat]
  push_cast
  simp only [natAt_cast]

theorem fp_pow_sub_two (y : Fp) : y ^ (16476570255361 - 2) = y⁻¹ := by
  rcases eq_or_ne y 0 with h | h
  · subst h; simp
  · have := ZMod.pow_card_sub_one_eq_one h
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    norm_num at this ⊢
    exact this

theorem fp_inv_spec' (a : field.Fp) (ha : FpOk a) : field.Fp.inv a ⦃ r => FpOk r ∧ fpOf r = (fpOf a)⁻¹ ⦄ := by
  unfold field.Fp.inv
  step*
  refine ⟨r_post, ?_⟩
  rw [r_post1, i1_post, i_post]
  exact fp_pow_sub_two (fpOf a)

theorem hcastP (j : U64) (hj : j.val = 16476570255361) : (UScalar.hcast IScalarTy.I64 j).val = 16476570255361 := by
  rw [UScalar.hcast_val_eq, hj]; decide

theorem fp_from_i64_spec' (x : I64) : field.Fp.from_i64 x ⦃ r => FpOk r ∧ fpOf r = (x.val : Fp) ⦄ := by
  unfold field.Fp.from_i64
  step*
  · rw [i1_post, hcastP i i_post]; decide
  · rw [i2_post, i4_post, hcastP i3 i3_post, i1_post, hcastP i i_post]
    have := Int.lt_tmod_of_pos x.val (show (0 : ℤ) < 16476570255361 by norm_num)
    scalar_tac
  · rw [i2_post, i4_post, hcastP i3 i3_post, i1_post, hcastP i i_post]
    have := Int.tmod_lt_of_pos x.val (show (0 : ℤ) < 16476570255361 by norm_num)
    scalar_tac
  · rw [i7_post, hcastP i6 i6_post]; decide
  · have h1 := Int.lt_tmod_of_pos x.val (show (0 : ℤ) < 16476570255361 by norm_num)
    have h2 := Int.tmod_lt_of_pos x.val (show (0 : ℤ) < 16476570255361 by norm_num)
    have e2 : i2.val = x.val.tmod 16476570255361 := by rw [i2_post, i1_post, hcastP i i_post]
    have e5 : i5.val = x.val.tmod 16476570255361 + 16476570255361 := by
      rw [i5_post, e2, i4_post, hcastP i3 i3_post]
    have e8 : i8.val = (x.val.tmod 16476570255361 + 16476570255361) % 16476570255361 := by
      rw [i8_post, i7_post, hcastP i6 i6_post, e5, Int.tmod_eq_emod_of_nonneg (by omega)]
    have e9 : (i9.val : ℤ) = (x.val.tmod 16476570255361 + 16476570255361) % 16476570255361 := by
      rw [i9_post, IScalar.hcast_val_eq, e8]
      have : 0 ≤ (x.val.tmod 16476570255361 + 16476570255361) % 16476570255361 := Int.emod_nonneg _ (by norm_num)
      have : (x.val.tmod 16476570255361 + 16476570255361) % 16476570255361 < 16476570255361 := Int.emod_lt_of_pos _ (by norm_num)
      simp only [UScalarTy.numBits]
      omega
    refine ⟨?_, ?_⟩
    · unfold FpOk; simp only [P]
      have : (x.val.tmod 16476570255361 + 16476570255361) % 16476570255361 < 16476570255361 := Int.emod_lt_of_pos _ (by norm_num)
      omega
    · unfold fpOf
      have hc : ((i9.val : ℕ) : Fp) = (((i9.val : ℕ) : ℤ) : Fp) := by push_cast; rfl
      rw [hc, e9]
      have key : ((x.val.tmod 16476570255361 + 16476570255361 : ℤ) : Fp) = (x.val : Fp) := by
        have := Int.tmod_add_tdiv_mul x.val 16476570255361
        have h0 : ((16476570255361 : ℤ) : Fp) = 0 := by exact_mod_cast ZMod.natCast_self 16476570255361
        conv_rhs => rw [← this]
        push_cast; ring
      rw [← key]
      exact_mod_cast ZMod.intCast_mod _ P
end Refine.MoulinMajorityFull
