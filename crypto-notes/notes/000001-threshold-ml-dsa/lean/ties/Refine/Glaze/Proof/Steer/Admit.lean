import Refine.Glaze.Proof.Steer.Image
import Refine.Mldsa.Proof.Hash
import Glaze.Proof.Spectrum
/-! # The challenge and its test -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop centre1 Poly intProduct)
open Ans (q_eq get_set)
open Comb (vec_read format_set)

theorem ball_small (X : Fips204.Xof) (B : Fips204.Bound) (tau : ℕ) (h : tau ≤ 64) (x : Bytes) : Small 1 (ballLoop X B tau x).1 := by
  refine small_iff.2 fun j hj => ?_
  have a := (Mldsa.ballLoop_after (X := X) (b := B) (rho := x) h).2 ⟨j, hj⟩
  have b := (Fips204.ballStep_weight tau (X.H x) ((List.range' 8 (B.ball - 8)).map (X.H x)) (fun _ => 0, 256 - tau)
    (by simp) (by simp) (by simp)).1 j
  rw [Fin.getElem_fin] at a
  rw [a, Fips204.ballAfter, abs_lt]
  dsimp only
  omega
theorem tau_le (f : params.Format) : (par (setOf f)).tau ≤ 64 := by cases f <;> decide
theorem centre_small (v : ℤ) (h : |v| < 2 ^ 1) : Common.modpm ((v : Fq).val) q = v := by
  rw [abs_lt] at h
  have e := ZMod.val_intCast (n := q) v
  rw [Common.modpm]
  generalize ((v : Fq).val : ℤ) = n at e ⊢
  rw [q_eq] at e ⊢
  split <;> omega

theorem challenge_spec (f : params.Format) (S : Steering.Key) (hS : S.P = par (setOf f)) (mu) (w : Slice Poly) (W : Vector R S.P.k)
    (hw : Has u32 w.val S.P.k fun k i => (W[k]!)[i]!) (hW : ∀ k < S.P.k, ∀ i < 256, (W[k]!)[i]! < 16) :
    fips.challenge f mu w ⦃ ct c => bytes ct.val = commitment S (bytes mu.val) W ∧ ip c = challenge S (bytes ct.val) ⦄ := by
  obtain ⟨P, _, _, _, _, _⟩ := S
  obtain rfl : P = par (setOf f) := hS
  dsimp only at hw hW W
  have g : (q - 1) / (2 * (par (setOf f)).gamma2) = 16 := by cases f <;> decide
  have lam : (par (setOf f)).lambda / 4 ≤ 64 := by cases f <;> decide
  have eW : vi w.val (par (setOf f)).k = W := Vector.ext fun k hk => by
    rw [vi, Vector.getElem_ofFn]
    refine Mldsa.ri_ext fun j hj => (hw.2 k hk j hj).trans ?_
    dsimp only
    rw [getElem!_pos W k hk, getElem!_pos _ j hj]
  unfold fips.challenge
  simp only [format_set, bind_tc_ok, lift]
  step with Mldsa.commitment_hash_spec (setOf f) mu w ⟨hw.1.ge, fun k hk j hj => by
    have := hw.2 k hk j hj; have := hW k hk j hj; rw [g]; dsimp only [u32] at *; omega⟩ as ⟨ct, ect⟩
  step with Mldsa.challenge_exact (setOf f) ct.to_slice (by simpa using lam) as ⟨c, c1, c2⟩
  rw [eW] at ect
  unfold fips.challenge_loop
  refine spec_bind (fill_loop _ (fun j (v : I64) => v.val = Common.modpm (c.val[j]!).val q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 256 := hi
    simp only [fips.challenge_loop.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec c i hi as ⟨a, ea⟩
    step with Mldsa.centre_spec a (ea ▸ c1 _ hi) as ⟨m, em⟩
    step as ⟨y', ey⟩
    refine ⟨_, ?_, by rw [ey]⟩
    have : (IScalar.cast IScalarTy.I64 m).val = m.val := by scalar_tac
    rw [this, em, ea]
  · intro it it' y e; simp [fips.challenge_loop.body, e]
  · rintro r ⟨h, -⟩
    refine (spec_ok _).2 ⟨ect, ip_ext fun j hj => ?_⟩
    have v := congrArg (fun x : Rq => x[j]) c2
    simp only [rq, toRq, Vector.getElem_ofFn, Vector.getElem_map, to_slice_val] at v
    rw [h j (Nat.zero_le _) hj, ← ZMod.val_cast_of_lt (c1 j hj), v]
    exact centre_small _ (small_iff.1 (ball_small _ _ _ (tau_le f) _) j hj)

theorem adjoint_spec (c : Ints) (hc : Small 1 (ip c)) : ring.adjoint_int c ⦃ r => ip r = adjoint (ip c) ∧ Small 1 (ip r) ⦄ := by
  have hN := N_val
  unfold ring.adjoint_int ring.adjoint_int_loop
  step with Mldsa.read_spec c 0#usize (by decide) as ⟨x, ex⟩
  step as ⟨a1, e1⟩
  refine spec_mono (fill_loop _ (fun j (v : I64) => v.val = -(c.val[256 - j]!).val) _ _ _ (by simp [hN]) hN.le ?_ ?_) ?_
  · intro i it it' y h1 hi e _ _
    have hi : i.val < 256 := hN ▸ hi
    have h1 : 1 ≤ i.val := h1
    simp only [ring.adjoint_int_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step with Mldsa.read_spec c i1 (by show i1.val < 256; omega) as ⟨z, ez⟩
    have := abs_lt.1 (hc.get i1.val (by omega))
    rw [← ez] at this
    step as ⟨z', ez'⟩
    step as ⟨y', ey⟩
    exact ⟨_, by rw [ez', ez, e1, hN], by rw [ey]⟩
  · intro it it' y e; simp [ring.adjoint_int_loop.body, e]
  · rintro r ⟨h, h'⟩
    have all : ∀ j < 256, (r.val[j]!).val = if j = 0 then (c.val[0]!).val else -(c.val[256 - j]!).val := fun j hj => by
      split
      · rename_i d; rw [d, h' 0 (.inl (by decide)), e1, Mldsa.set_get _ _ _ _ (by decide), if_pos (show 0 = (0#usize : Usize).val from rfl), ex]
      · exact h j (by show 1 ≤ j; omega) (hN ▸ hj)
    refine ⟨ip_ext fun j hj => ?_, small_iff.2 fun j hj => ?_⟩
    · rw [all j hj, adjoint, Vector.getElem_ofFn]
      split
      · rw [ip_get]
      · rw [ip_get! _ _ (by dsimp only at *; omega)]
    · rw [ip_get, all j hj]
      split
      · exact hc.get 0 (by decide)
      · rw [abs_neg]; exact hc.get _ (by omega)

theorem sum_toList (a : R) : (a.toList.map (· ^ 2)).sum = ∑ k : Fin 256, a[k] ^ 2 := by
  rw [← List.sum_ofFn]; congr 1
  exact List.ext_getElem (by rw [List.length_map, List.length_ofFn, Vector.length_toList]) fun i _ _ => by
    rw [List.getElem_map, List.getElem_ofFn, Vector.getElem_toList]; rfl
theorem admissible_spec (f : params.Format) (S : Steering.Key) (hS : S.P = par (setOf f) ∧ S.spread = spreadOf f) (c : Ints)
    (hc : Small 1 (ip c)) : steer.admissible f c ⦃ r => r = true ↔ Admits S (ip c) ⦄ := by
  have hN := N_val
  unfold steer.admissible
  refine spec_bind (?_ : WP.spec _ fun r : Usize => r.val = (par (setOf f)).tau) fun tau et => ?_
  · unfold params.Format.tau
    simp only [format_set, bind_tc_ok]
    step as ⟨p, hp⟩
    exact hp.tau
  have tl := tau_le f
  have t' : (UScalar.hcast IScalarTy.I128 tau).val = tau.val := by
    rw [UScalar.hcast_val_eq]
    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
  simp only [lift, bind_tc_ok]
  refine spec_bind (?_ : WP.spec _ fun r : I64 => r.val = spreadOf f ∧ 0 ≤ r.val ∧ r.val < 2 ^ 13) fun sp ⟨es, s0, s1⟩ => ?_
  · cases f <;> exact (spec_ok _).2 (by decide)
  have s' : (IScalar.cast IScalarTy.I128 sp).val = sp.val := by scalar_tac
  generalize UScalar.hcast IScalarTy.I128 tau = T at t' ⊢
  generalize IScalar.cast IScalarTy.I128 sp = Z at s' ⊢
  step with adjoint_spec c hc as ⟨a, ea, sa⟩
  step with mul_sparse_small c a 1 (by decide) hc sa as ⟨u, eu, su⟩
  refine spec_bind (?_ : WP.spec _ fun s : I128 => s.val = ((ip u).toList.map (· ^ 2)).sum ∧ 0 ≤ s.val ∧ s.val ≤ 2 ^ 28) ?_
  · unfold steer.admissible_loop
    refine index_loop _ (fun k (s : I128) => s.val = ∑ j ∈ range k, (u.val[j]!).val ^ 2 ∧ 0 ≤ s.val ∧ s.val ≤ k * 2 ^ 20)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi e ⟨h1, h2, h3⟩
      have hi : i.val < 256 := hN ▸ hi
      simp only [steer.admissible_loop.body, e, bind_tc_ok, lift]
      step with Mldsa.read_spec u i hi as ⟨x, ex⟩
      step with Mldsa.read_spec u i hi as ⟨y, ey⟩
      obtain rfl : x = y := ex.trans ey.symm
      have b := abs_lt.1 (su.get _ hi)
      rw [← ex] at b
      have : 0 ≤ x.val * x.val ∧ x.val * x.val ≤ 2 ^ 20 := ⟨mul_self_nonneg _, by norm_num at b ⊢; nlinarith⟩
      step as ⟨z, ez⟩
      have z' : (IScalar.cast IScalarTy.I128 z).val = z.val := by scalar_tac
      generalize IScalar.cast IScalarTy.I128 z = z2 at z' ⊢
      step as ⟨s', es'⟩
      refine ⟨_, rfl, by rw [sum_range_succ, es', h1, z', ez, ← ex, _root_.sq], by omega, by push_cast; omega⟩
    · rintro it it' s e ⟨h1, h2, h3⟩
      simp only [steer.admissible_loop.body, e, bind_tc_ok]
      rw [hN] at h1 h3
      refine (spec_ok _).2 ⟨_, rfl, h1.trans ?_, h2, by omega⟩
      rw [sum_toList, ← Fin.sum_univ_eq_sum_range (fun j => (u.val[j]!).val ^ 2)]
      exact sum_congr rfl fun j _ => by rw [Fin.getElem_fin, ip_get]
  rintro s ⟨e1, b1, b2⟩
  have : 0 ≤ T.val * T.val ∧ T.val * T.val ≤ 2 ^ 12 := ⟨mul_self_nonneg _, by nlinarith⟩
  step as ⟨i2, e2⟩
  step as ⟨v, ev⟩
  step as ⟨i3, e3⟩
  have : 0 ≤ Z.val * Z.val ∧ Z.val * Z.val ≤ 2 ^ 26 := ⟨mul_self_nonneg _, by nlinarith⟩
  step as ⟨i4, e4⟩
  rw [decide_eq_true_eq, Admits, hS.1, hS.2, ← ea, ← eu, ← e1, ← es, ← s', ← et, ← t', _root_.sq T.val, _root_.sq Z.val, ← e2, ← e4, ← ev]
  show i3.val ≤ i4.val ↔ _
  rw [e3]; rfl

open _root_.Glaze _root_.Glaze.Proof in
theorem admits_iff (S : Steering.Key) (a : R) (h0 : 0 ≤ S.spread) (ht : (a.toList.map (· ^ 2)).sum = (S.P.tau : ℤ)) :
    Admits S a ↔ Admissible S.P.tau (S.spread / 100) fun k => (a[k] : ℤ) := by
  set c : Elt := fun k => ((a[k] : ℤ) : ℝ) with hc
  set d : Elt := fun k => (((adjoint a)[k] : ℤ) : ℝ) with hd
  have dv (j : Fin 256) : value d j = (starRingEnd ℂ) (value c j) := by
    unfold value
    rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => (d k : ℂ) * _root_.Glaze.root j ^ (k : ℕ)]
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply]
    by_cases hk : k = 0
    · subst hk; simp [hc, hd, adjoint]
    · have k0 : k.val ≠ 0 := fun e => hk (Fin.ext e)
      have h1 : (-k).val + k.val = 256 := by have := k.2; rw [Fin.val_neg, if_neg hk]; omega
      have h2 : _root_.Glaze.root j ^ (-k).val * _root_.Glaze.root j ^ k.val = -1 := by rw [← pow_add, h1, root_pow]
      have h3 := conj_root_pow j k
      have : d (-k) = -c k := by
        have := k.2
        simp only [hc, hd, adjoint, Fin.getElem_fin, Vector.getElem_ofFn]
        rw [if_neg (by omega), show 256 - (-k).val = k.val by omega, getElem!_pos a _ k.2, Int.cast_neg]
      rw [this]
      push_cast
      linear_combination (-(c k : ℂ) * (starRingEnd ℂ) (_root_.Glaze.root j ^ k.val)) * h2 + ((c k : ℂ) * _root_.Glaze.root j ^ (-k).val) * h3
  have uu : ((((intProduct (adjoint a) a).toList.map (· ^ 2)).sum : ℤ) : ℝ) = avg fun j => ‖value c j‖ ^ 2 * ‖value c j‖ ^ 2 := by
    have := sq_times d c
    simp only [dv, Complex.norm_conj] at this
    rw [← this, sum_toList]
    push_cast
    refine sum_congr rfl fun k _ => congrArg (· ^ 2) ?_
    simp only [intProduct, Fin.getElem_fin, Vector.getElem_ofFn, Matrix.mulVec, dotProduct, times, hc, hd]
    push_cast
    rfl
  have cc : ∑ k, c k ^ 2 = S.P.tau := by rw [sum_toList] at ht; simp only [hc]; exact_mod_cast ht
  have m := avg_value_sq c
  rw [cc] at m
  have var : (avg fun j => (‖value c j‖ ^ 2 - S.P.tau) ^ 2) =
      (avg fun j => ‖value c j‖ ^ 2 * ‖value c j‖ ^ 2) - (S.P.tau : ℝ) ^ 2 := by
    have : ∀ j, (‖value c j‖ ^ 2 - S.P.tau) ^ 2 = ‖value c j‖ ^ 2 * ‖value c j‖ ^ 2 - 2 * S.P.tau * ‖value c j‖ ^ 2 + (S.P.tau : ℝ) ^ 2 :=
      fun j => by ring
    unfold avg at m ⊢
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linear_combination (-2 * (S.P.tau : ℝ)) * m
  have h0' : (0 : ℝ) ≤ S.spread / 100 := div_nonneg (by exact_mod_cast h0) (by norm_num)
  refine Iff.trans ?_ (and_iff_right cc).symm
  rw [var, Real.sqrt_le_left h0', ← uu, Admits, ← Int.cast_le (R := ℝ)]
  generalize ((intProduct (adjoint a) a).toList.map (· ^ 2)).sum = n
  push_cast
  constructor <;> intro h <;> nlinarith

end Refine.Glaze.Steer
