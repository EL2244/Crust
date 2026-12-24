import Refine.NunatakCores.Proof.View.Limits
/-! # The response -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
open Fips204 (R Rq ml65 real power2Round w1Encode toRq sampleInBall)
open Refine.Mldsa (vi vq rq si centre1 norm1 intProduct AllUnder AllRed used ballLoop)
variable {L : view.Limits} {p : Profile} {t : Vector Rq 6}

@[step] theorem response_spec (W : Words64) (v : view.View) (g : Slice U8) (released : Slice U32) (h : Row p) (hL : IsLimits L p t) (hv : FitView v)
    (hg : 1280 ≤ g.val.length) (hr : 1280 ≤ released.val.length) :
    view.View.response v L g released ⦃ r => r.map (vq ·.val 5) = response p (shown v) (nats g.val) (nats released.val) ∧
      ∀ z ∈ r, AllRed z.val 5 ⦄ := by
  have hn := nonce_val
  have hf := h.f_le
  have hb := release_le h
  have hG : profile.G.val = G := by simp [profile.G]
  let sum (l : ℕ) : ℤ := if p.form = .Coarse then
    (((nats released.val)[l]! + 32 * T p) % 2 ^ (releaseBits p).getD 23 : ℕ) - 32 * T p else (nats released.val)[l]!
  let top (l : ℕ) : ℤ := (place (shown v).psi l).val + (nats g.val)[l]! - sum l
  let I (i : ℕ) (s : Array Mldsa.Poly 5#usize × Bool) : Prop := (∀ l < 1280, wordAt s.1.val l < q ∧
    (l < i → (wordAt s.1.val l : Fq) = (top l / 8 - G + (atNonce p l).centres.1 : ℤ))) ∧ (s.2 = true ↔ ∀ l < i, 8 ∣ top l)
  unfold view.View.response view.View.response_loop
  refine spec_bind (index_loop _ I (I 1280) _ _ _ (by simp) ⟨fun l hl => ⟨?_, by simp⟩, by simp⟩ ?_ ?_) ?_
  · rw [wordAt_zero 5#usize hl]; norm_num
  · rintro l it it' ⟨z, whole⟩ hl e ⟨h1, h2⟩
    rw [hn] at hl
    simp only [view.View.response_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have ex : x.val = (nats released.val)[l.val]! := by rw [hx, getElem!_pos _ _ (by simp; omega)]; simp [nats]
    have : x.val < 2 ^ 32 := x.hBounds
    step with UScalar.hcast_inBounds_spec as ⟨s0, hs0⟩
    refine spec_bind (at_nonce_spec l hL hl) fun r hr' => ?_
    have small := (h.atNonce_small hl).2.2.2.2.1
    obtain ⟨r1, r2, c0, c1⟩ := r
    have ec : c0.val = (atNonce p l.val).centres.1 := congrArg (·.centres.1) hr'
    rw [← ec, abs_lt] at small
    dsimp only
    step as ⟨centre, hcentre⟩
    step as ⟨b, hb'⟩
    rw [hL.profile] at hb' ⊢
    refine spec_bind (Pₘ := fun s : I64 => s.val = sum l.val ∧ -2 ^ 33 < s.val ∧ s.val < 2 ^ 33) ?_ fun s ⟨hs, hs'⟩ => ?_
    · split
      · have ef := hb'.1 ‹_›
        refine spec_bind (t_spec h) fun i3 hi3 => ?_
        have : T p ≤ 9 := by unfold T; omega
        step with UScalar.cast_inBounds_spec as ⟨i4, hi4⟩
        step as ⟨shift, hshift⟩
        refine spec_bind (release_bits_spec W h) fun o ho => ?_
        have eo := unwrap_bits ho
        rw [show lift (core.option.Option.unwrap_or o 23#usize) = ok (core.option.Option.unwrap_or o 23#usize) from rfl, bind_tc_ok]
        step as ⟨y, hy⟩
        rw [← hx] at hy
        subst y
        step with UScalar.cast_inBounds_spec as ⟨i6, hi6⟩
        step as ⟨i7, hi7⟩
        step as ⟨i8, hi8⟩
        have pw : 2 ^ (releaseBits p).getD 23 ≤ 2 ^ 23 := Nat.pow_le_pow_right (by norm_num) hb
        have pp : 0 < 2 ^ (releaseBits p).getD 23 := by positivity
        have e8 : i8.val = 2 ^ (releaseBits p).getD 23 := by
          rw [hi8, eo, Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega)
        step as ⟨i9, hi9⟩
        step as ⟨i10, hi10⟩
        rw [Rust.Scalar.and_low (k := (releaseBits p).getD 23) (by omega)] at hi10
        have := Nat.mod_lt i7.val pp
        step with UScalar.hcast_inBounds_spec as ⟨i11, hi11⟩
        step with UScalar.hcast_inBounds_spec as ⟨i12, hi12⟩
        step as ⟨i13, hi13⟩
        refine ⟨?_, by omega⟩
        simp only [sum, if_pos ef]
        rw [hi13, hi11, hi12, hi10, hi7, hi6, hshift, hi4, hi3, ex]; push_cast; rfl
      · have ef := mt hb'.2 ‹_›
        simp only [spec_ok, sum, if_neg ef]
        exact ⟨by rw [hs0, ex], by omega⟩
    refine read_place v.psi l hl fun y hy => ?_
    have ey : y.val = (place (shown v).psi l.val).val := hy.trans (place_val hv.psi hl).symm
    have : y.val < 2 ^ 32 := y.hBounds
    step with UScalar.hcast_inBounds_spec as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    have e7 : i7.val = (nats g.val)[l.val]! := by rw [hi7, getElem!_pos _ _ (by simp; omega)]; simp [nats]
    have : i7.val < 2 ^ 8 := i7.hBounds
    step with UScalar.hcast_inBounds_spec as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨tp, htp⟩
    have et : tp.val = top l.val := by simp only [top]; rw [htp, hi9, hi6, hi8, hs, ey, e7]
    step as ⟨i10, hi10⟩
    rw [i64_and_seven] at hi10
    step as ⟨i11, hi11⟩
    have e11 : i11.val = tp.val / 8 := by rw [hi11, Rust.Scalar.shr_eq]; rfl
    step as ⟨i12, hi12⟩
    have : G = 523776 := rfl
    refine spec_bind (Mldsa.reduce_signed_spec i12 (by omega)) fun i13 hi13 => ?_
    step as ⟨i14, hi14⟩
    step as ⟨i15, hi15⟩
    step as ⟨a, back, ha, hback⟩
    step as ⟨b', eb⟩
    have hw := wordAt_set (N := 5#usize) hl hi14 hi15 ha hback eb
    refine ⟨_, rfl, fun k hk => ?_, ?_⟩
    · dsimp only
      rw [hw]
      split
      · subst k
        have : (i13.val : ℤ) < q := hi13 ▸ Int.emod_lt_of_pos _ (by norm_num)
        refine ⟨by exact_mod_cast this, fun _ => ?_⟩
        rw [← Int.cast_natCast, hi13, ZMod.intCast_mod, hi12, e11, hcentre, hG, ec, et]
        congr 1; ring
      · exact ⟨(h1 k hk).1, fun u => (h1 k hk).2 (by omega)⟩
    · have e10 : i10 = 0#i64 ↔ 8 ∣ top l.val := by
        rw [← et, Int.dvd_iff_emod_eq_zero, ← hi10]
        exact ⟨fun u => by simp [u], fun u => IScalar.eq_of_val_eq (by simpa using u)⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, h2, e10]
      refine ⟨fun ⟨u, u'⟩ k hk => ?_, fun u => ⟨fun k hk => u k (by omega), u _ (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
      exacts [u k c, u']
  · rintro it it' ⟨z, whole⟩ e hI
    simp only [view.View.response_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, hn ▸ hI⟩
  rintro ⟨z, whole⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  change (if whole = true then _ else _) ⦃ _ ⦄
  split
  · simp only [spec_ok, Option.map_some, Option.mem_def, Option.some.injEq, forall_eq']
    refine ⟨?_, allUnder_iff.2 ⟨by simp, fun l hl => (h1 l hl).1⟩⟩
    rw [response, if_pos (h2.1 ‹_›), vq_eq]
    exact congrArg _ (byPlace_congr fun l hl => (h1 l hl).2 hl)
  · simp only [spec_ok, Option.map_none, Option.mem_def, reduceCtorEq, false_imp_iff, implies_true, and_true]
    rw [response, if_neg (mt h2.2 ‹_›)]

end Refine.NunatakCores.Proof
