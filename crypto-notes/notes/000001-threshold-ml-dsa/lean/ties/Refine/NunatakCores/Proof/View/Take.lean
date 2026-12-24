import Refine.NunatakCores.Proof.View.Tests
import Refine.NunatakCores.Proof.View.New
import Refine.NunatakCores.Proof.View.Response
import Refine.Mldsa.Proof.Hash
import Refine.Mldsa.Proof.Exact
/-! # Replies -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
open Fips204 (R Rq ml65 real power2Round w1Encode toRq sampleInBall)
open Refine.Mldsa (vi vq rq si centre1 norm1 intProduct AllUnder AllRed used ballLoop)
variable {L : view.Limits} {p : Profile} {t : Vector Rq 6}

/-- Bit i of byte k is bit 8 k + i of the number. -/
theorem byte_bit (b : List U8) (k i : ℕ) (hk : k < b.length) (hi : i < 8) : b[k].val >>> i % 2 = ((number (bytes b)).testBit (8 * k + i)).toNat := by
  rw [Take.byte_digit b k hk, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i]
  simp [hi]
theorem digits_loop (reply : Slice U8) (l : Usize) (w : U8) (hr : reply.val.length = 768) (hl : l.val < 1536) (hw : w.val < 16) :
    view.View.take_top_loop0_loop0 ⟨0#usize, 4#usize⟩ reply l w ⦃ r =>
      r.val = w.val + ∑ e ∈ Finset.range 4, 2 ^ e * ((number (bytes reply.val)).testBit (1536 * e + l.val)).toNat ⦄ := by
  have hc := core_val
  have := @usize_big
  unfold view.View.take_top_loop0_loop0
  refine index_loop _ (fun k (r : U8) => r.val < 16 + 2 ^ k ∧
    r.val = w.val + ∑ e ∈ Finset.range k, 2 ^ e * ((number (bytes reply.val)).testBit (1536 * e + l.val)).toNat) _ _ _ _ (by simp)
    ⟨by simp; omega, by simp⟩ ?_ ?_
  · rintro e it it' r he n ⟨h1, h2⟩
    have he : e.val < 4 := he
    simp only [view.View.take_top_loop0_loop0.body, n, bind_tc_ok]
    have : e.val * profile.CORE.val ≤ 3 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i, hi⟩
    rw [hc] at hi
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    rw [Rust.Scalar.and_low (k := 1) (by simp), hi6, hi4, pow_one, byte_bit _ _ _ _ (by omega),
      show 8 * i3.val + i5.val = 1536 * e.val + l.val by omega] at hi7
    have := Bool.toNat_le ((number (bytes reply.val)).testBit (1536 * e.val + l.val))
    have pw : 2 ^ e.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    step as ⟨i8, hi8⟩
    have b8 : i7.val * 2 ^ e.val ≤ 1 * 2 ^ e.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp only [U8.size, U8.numBits, UScalarTy.numBits]; omega)] at hi8
    step as ⟨w1, hw1⟩
    exact ⟨_, rfl, by rw [pow_succ]; omega, by rw [Finset.sum_range_succ, hw1, h2, hi8, hi7]; ring⟩
  · rintro it it' r n ⟨-, h2⟩
    simp only [view.View.take_top_loop0_loop0.body, n, bind_tc_ok]
    exact ⟨_, rfl, h2⟩
theorem top_loop (v : view.View) (reply : Slice U8) (hv : FitView v) (hr : reply.val.length = 768) :
    view.View.take_top_loop0 ⟨0#usize, profile.CORE⟩ v reply ⦃ r => ∃ w1, r = { v with w1 := w1 } ∧ AllUnder 16 w1.val 6 ∧
      vi w1.val 6 = (afterTop (shown v) (bytes reply.val)).w1 ⦄ := by
  have hc := core_val
  unfold view.View.take_top_loop0
  refine index_loop _ (fun k r => ∃ w1, r = { v with w1 := w1 } ∧ ∀ l < 1536, wordAt w1.val l < 16 ∧ (l < k → wordAt w1.val l =
    ((nats v.high.val)[l]! + ∑ e ∈ Finset.range 4, 2 ^ e * ((number (bytes reply.val)).testBit (1536 * e + l)).toNat) % 16)) _ _ _ _ (by simp)
    ⟨v.w1, rfl, fun l hl => ⟨(allUnder_iff.1 hv.w1).2 l hl, by simp⟩⟩ ?_ ?_
  · rintro l it it' _ hl n ⟨w1, rfl, h⟩
    rw [hc] at hl
    simp only [view.View.take_top_loop0.body, n, bind_tc_ok]
    have := hv.high.1
    step as ⟨w, hw⟩
    refine spec_bind (digits_loop reply l w hr hl (hw ▸ hv.high.2 _ (List.getElem_mem _))) fun x hx => ?_
    step with UScalar.cast_inBounds_spec as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨a, back, ha, hback⟩
    step as ⟨i3, hi3⟩
    rw [Rust.Scalar.and_low (k := 4) (by simp), hi, hx] at hi3
    step as ⟨b, eb⟩
    have hs := wordAt_set (N := 6#usize) hl hi1 hi2 ha hback eb
    refine ⟨_, rfl, _, rfl, fun k hk => ?_⟩
    rw [hs]
    split
    · subst k
      refine ⟨by omega, fun _ => ?_⟩
      rw [hi3, hw, getElem!_pos _ _ (by simp; omega)]; simp [nats]
    · exact ⟨(h k hk).1, fun u => (h k hk).2 (by omega)⟩
  · rintro it it' _ n ⟨w1, rfl, h⟩
    simp only [view.View.take_top_loop0.body, n, bind_tc_ok]
    refine ⟨_, rfl, w1, rfl, allUnder_iff.2 ⟨by simp, fun l hl => (h l hl).1⟩, ?_⟩
    rw [vi_eq]
    dsimp only [afterTop]
    refine byPlace_congr fun l hl => ?_
    rw [(h l hl).2 (by omega)]; rfl
theorem take_top_spec (v : view.View) (reply : Slice U8) (hv : FitView v) (hr : reply.val.length = 768) :
    view.View.take_top v reply ⦃ b r => FitView r ∧ shown r = afterTop (shown v) (bytes reply.val) ∧
      b = (sampleInBall ml65 real used ((afterTop (shown v) (bytes reply.val)).ct.take 48)).isSome ⦄ := by
  unfold view.View.take_top
  refine spec_bind (top_loop v reply hv hr) ?_
  rintro _ ⟨w1, rfl, h1, h2⟩
  step as ⟨top, ht⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (Mldsa.commitment_hash_spec .MlDsa65 v.mu w1.to_slice (by simpa [Mldsa.par] using h1)) fun ct hct => ?_
  have hl : (Mldsa.par .MlDsa65).lambda / 4 ≤ ct.to_slice.val.length := by simp [Mldsa.par]
  obtain ⟨⟨c, b⟩, e, g1, g2, g3⟩ := spec_imp_exists (Mldsa.try_challenge_exact .MlDsa65 ct.to_slice hl)
  have g := Mldsa.try_challenge_spec .MlDsa65 ct.to_slice hl
  rw [e] at g ⊢
  obtain ⟨-, g4, g5, -⟩ := spec_ok _ |>.1 g
  have e2 : bytes ct.val = (afterTop (shown v) (bytes reply.val)).ct := by
    rw [hct, Array.val_to_slice]
    exact congrArg (fun x => real.h (bytes v.mu.val ++ w1Encode ml65 x) 48 ++ List.replicate 16 0) h2
  have e3 : (afterTop (shown v) (bytes reply.val)).ct.take 48 =
      real.h ((shown v).mu ++ w1Encode ml65 (afterTop (shown v) (bytes reply.val)).w1) 48 :=
    List.take_left' (by simp [Fips204.Xof.h])
  rw [Array.val_to_slice, e2] at g2 g3
  rw [bind_tc_ok]
  change ok _ ⦃ _ ⦄
  rw [spec_ok]
  exact ⟨⟨hv.x0, hv.high, hv.rest, .inr (ht ▸ hr), h1, ⟨g1, g4, g5⟩, hv.low, hv.psi⟩,
    Shown.ext rfl rfl rfl rfl (congrArg bytes ht) h2 e2 (g2.trans (congrArg (fun x => toRq (ballLoop real used 49 x).1) e3)) rfl rfl, g3⟩

theorem psi_loop (v : view.View) (sums : alloc.vec.Vec U32) (hv : FitView v) (hs : sums.val.length = 1280) (hq : ∀ x ∈ nats sums.val, x < q) :
    view.View.take_loop0 ⟨0#usize, profile.NONCE⟩ v sums ⦃ r => FitView r ∧
      shown r = { shown v with psi := byPlace 5 fun l => ((nats sums.val)[l]! : ℕ) } ⦄ := by
  have hn := nonce_val
  unfold view.View.take_loop0
  refine index_loop _ (fun k r => ∃ w, r = { v with psi := w } ∧ ∀ l < 1280, wordAt w.val l < q ∧ (l < k → wordAt w.val l = (nats sums.val)[l]!))
    _ _ _ _ (by simp) ⟨v.psi, rfl, fun l hl => ⟨(allUnder_iff.1 hv.psi).2 l hl, by simp⟩⟩ ?_ ?_
  · rintro l it it' _ hl n ⟨w, rfl, h⟩
    rw [hn] at hl
    simp only [view.View.take_loop0.body, n, bind_tc_ok]
    step as ⟨x, hx⟩
    have ex : x.val = (nats sums.val)[l.val]'(by simp; omega) := by rw [hx]; simp [nats]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨a, back, ha, hback⟩
    step as ⟨b, eb⟩
    have hw := wordAt_set (N := 5#usize) hl hi1 hi2 ha hback eb
    refine ⟨_, rfl, _, rfl, fun k hk => ?_⟩
    rw [hw]
    split
    · subst k
      exact ⟨ex ▸ hq _ (List.getElem_mem _), fun _ => by rw [ex, getElem!_pos]⟩
    · exact ⟨(h k hk).1, fun u => (h k hk).2 (by omega)⟩
  · rintro it it' _ n ⟨w, rfl, h⟩
    simp only [view.View.take_loop0.body, n, bind_tc_ok]
    refine ⟨_, rfl, ⟨hv.x0, hv.high, hv.rest, hv.top, hv.w1, hv.c, hv.low, allUnder_iff.2 ⟨by simp, fun l hl => (h l hl).1⟩⟩,
      Shown.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_⟩
    dsimp only [shown]
    rw [vq_eq]
    refine byPlace_congr fun l hl => ?_
    rw [(h l hl).2 (by omega)]
theorem low_loop (v : view.View) (sums : alloc.vec.Vec U32) (a b : Usize) (hv : FitView v) (hb : b.val = a.val + sums.val.length) (hc : b.val ≤ 1536)
    (hq : ∀ x ∈ nats sums.val, x < q) : view.View.take_loop1 ⟨a, b⟩ v sums a ⦃ r => FitView r ∧ shown r = { shown v with
      low := byPlace 6 fun l => if a.val ≤ l ∧ l < b.val then ((nats sums.val)[l - a.val]! : ℕ) else place (shown v).low l } ⦄ := by
  unfold view.View.take_loop1
  refine index_loop _ (fun k r => a.val ≤ k ∧ ∃ w, r = { v with low := w } ∧ ∀ l < 1536, wordAt w.val l < q ∧
    wordAt w.val l = if a.val ≤ l ∧ l < k then (nats sums.val)[l - a.val]! else wordAt v.low.val l)
    _ _ _ _ (by omega) ⟨le_rfl, v.low, rfl, fun l hl => ⟨(allUnder_iff.1 hv.low).2 l hl, by rw [if_neg (by omega)]⟩⟩ ?_ ?_
  · rintro l it it' _ hl n ⟨h0, w, rfl, h⟩
    simp only [view.View.take_loop1.body, n, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    have ex : x.val = (nats sums.val)[i.val]'(by simp; omega) := by rw [hx]; simp [nats]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨y, back, ha, hback⟩
    step as ⟨z, eb⟩
    have hw := wordAt_set (N := 6#usize) (hl.trans_le hc) hi1 hi2 ha hback eb
    refine ⟨_, rfl, by omega, _, rfl, fun k hk => ?_⟩
    rw [hw]
    split
    · subst k
      exact ⟨ex ▸ hq _ (List.getElem_mem _), by rw [if_pos (by omega), ex, ← hi, getElem!_pos]⟩
    · refine ⟨(h k hk).1, (h k hk).2.trans (if_congr ?_ rfl rfl)⟩
      omega
  · rintro it it' _ n ⟨-, w, rfl, h⟩
    simp only [view.View.take_loop1.body, n, bind_tc_ok]
    refine ⟨_, rfl, ⟨hv.x0, hv.high, hv.rest, hv.top, hv.w1, hv.c, allUnder_iff.2 ⟨by simp, fun l hl => (h l hl).1⟩, hv.psi⟩,
      Shown.ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl⟩
    dsimp only [shown]
    rw [vq_eq w.val]
    refine byPlace_congr fun l hl => ?_
    rw [(h l hl).2]
    split
    · rfl
    · exact (place_vq _ hl).symm

@[step] theorem take_spec (W : Words64) (v : view.View) (step : Usize) (reply : Slice U8) (h : Row p) (hL : IsLimits L p t) (hv : FitView v) :
    view.View.take v L step reply ⦃ r v' => FitView v' ∧ match take p t (shown v) step.val (bytes reply.val) with
      | .ok (s, b) => r = .Ok b ∧ shown v' = s
      | .error e => r = .Err e ∧ v' = v ⦄ := by
  obtain ⟨b1, -, b3, b4, b5, b6⟩ := h.block_eq
  have hn := nonce_val
  have := @usize_big
  unfold view.View.take
  rw [hL.profile]
  refine spec_bind (block_spec h) fun n en => spec_bind (reply_bytes_spec W step h hL) fun m em => ?_
  split
  · rw [spec_ok, take, if_pos (by rw [bytes_length]; scalar_tac)]
    exact ⟨hv, rfl, rfl⟩
  have hl : reply.val.length = replyBytes p step.val := by scalar_tac
  split
  · have e : step.val = 0 := by scalar_tac
    refine spec_bind (take_top_spec v reply hv (by rw [hl, e]; rfl)) ?_
    rintro ⟨b, v'⟩ ⟨g1, g2, g3⟩
    change ok _ ⦃ _ ⦄
    rw [spec_ok, take, if_neg (by simp [hl]), if_pos e]
    exact ⟨g1, congrArg _ g3, g2⟩
  have e0 : step.val ≠ 0 := by scalar_tac
  split
  · have e : p.stages.val < step.val := by scalar_tac
    refine spec_bind (take_residues_spec W reply _ (by omega)) fun r hr => ?_
    rw [hn] at hr
    rcases Take.cases hr with ⟨rfl, eo⟩ | ⟨sums, l, rfl, eo, rfl⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
      rw [take, if_neg (by simp [hl]), if_neg e0, if_pos e, eo]
      exact ⟨hv, rfl, rfl⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine spec_bind (psi_loop v sums hv (by simpa using Take.unpackQ_length eo) (by simpa using (Option.filter_eq_some_iff.1 eo).2)) ?_
      rintro v' ⟨g1, g2⟩
      refine spec_bind (nonce_passes_spec v' h hL g1) fun b hb => ?_
      rw [spec_ok, take, if_neg (by simp [hl]), if_neg e0, if_pos e, eo]
      exact ⟨g1, congrArg _ (by rw [Bool.eq_iff_iff, hb, decide_eq_true_iff, g2]), g2⟩
  · have e : ¬ p.stages.val < step.val := by scalar_tac
    refine spec_bind (take_residues_spec W reply _ (by omega)) fun r hr => ?_
    rw [en] at hr
    rcases Take.cases hr with ⟨rfl, eo⟩ | ⟨sums, l, rfl, eo, rfl⟩
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
      rw [take, if_neg (by simp [hl]), if_neg e0, if_neg e, eo]
      exact ⟨hv, rfl, rfl⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hs : sums.val.length = block p := by simpa using Take.unpackQ_length eo
    step as ⟨i, hi⟩
    have hk : i.val * block p + block p ≤ 1536 := by rw [← Nat.succ_mul]; exact b1 ▸ Nat.mul_le_mul_right _ (by omega)
    have : i.val * n.val ≤ 1536 := by rw [en]; omega
    step as ⟨a, ha⟩
    rw [en] at ha
    step as ⟨b, hb⟩
    refine spec_bind (low_loop v sums a b hv (by omega) (by omega) (by simpa using (Option.filter_eq_some_iff.1 eo).2)) ?_
    rintro v' ⟨g1, g2⟩
    rw [hb, en, ha, hi] at g2
    have close (x : Bool) (hx : x = true ↔ BlockPasses p (shown v') (step.val - 1) ∧ (step.val < p.stages.val ∨ HintsPass p t (shown v'))) :
        FitView v' ∧ match take p t (shown v) step.val (bytes reply.val) with
        | .ok (s, b) => (core.result.Result.Ok x : core.result.Result Bool seed_engine.Abort) = .Ok b ∧ shown v' = s
        | .error e => core.result.Result.Ok x = .Err e ∧ v' = v := by
      rw [take, if_neg (by simp [hl]), if_neg e0, if_neg e, eo]
      exact ⟨g1, congrArg _ (by rw [Bool.eq_iff_iff, hx, decide_eq_true_iff, g2]), g2⟩
    refine spec_bind (block_passes_spec v' a n i.val h hL g1 (by omega) ha en) fun c hc => ?_
    rw [hi] at hc
    split
    · have := hc.1 ‹_›
      split
      · exact (spec_ok _).2 (close _ ⟨fun _ => ⟨this, .inl (by scalar_tac)⟩, fun _ => rfl⟩)
      · refine spec_bind (hints_pass_spec v' h hL g1) fun d hd => (spec_ok _).2 (close _ ?_)
        exact ⟨fun u => ⟨this, .inr (hd.1 u)⟩, fun u => hd.2 (u.2.resolve_left (by scalar_tac))⟩
    · exact (spec_ok _).2 (close _ ⟨fun u => (by cases u), fun u => absurd (hc.2 u.1) ‹_›⟩)

end Refine.NunatakCores.Proof
