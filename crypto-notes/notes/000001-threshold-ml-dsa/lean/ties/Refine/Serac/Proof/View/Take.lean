import Refine.Serac.Proof.View.Top
/-! # Views and replies -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open Refine.NunatakCores (block atCore runs slotOf pairs byPlace spread inSlot Within Cores ranges place plane)
open Refine.NunatakCores.Proof (block_spec' runs_spec' places_spec' scatter_bits_spec ones mem_inSlot inSlot_nodup inSlot_length range_at
  wordAt allUnder_iff wordAt_set wordAt_zero vi_eq byPlace_congr words_ext place_vi nats_get cast32 castQ)
open Common.Negacyclic (mul conj)
open Fips204 (R Rq ml65 real w1Encode toRq sampleInBall)
open Refine.Mldsa (vi rq si centre1 norm1 AllUnder used ballLoop)
open _root_.MoulinCores (Admitted sideSquares)
variable {p : Profile} {L : view.Limits} {S : ℕ}

theorem high_spec (top : Slice U64) (lead : U32) (l : Usize) (ht : top.val.length = 96) (hl : l.val < 1536) (hw : lead.val < 2 ^ 31) :
    view.high top lead l ⦃ r =>
      r.val = (lead.val + ∑ e ∈ Finset.range 4, 2 ^ e * ((wide top.val).testBit (1536 * e + l.val)).toNat) % 16 ⦄ := by
  have hc := core_val
  have := @usize_big
  unfold view.high view.high_loop
  refine spec_bind (index_loop _ (fun k (r : U32) => r.val < 2 ^ 31 + 2 ^ k ∧
    r.val = lead.val + ∑ e ∈ Finset.range k, 2 ^ e * ((wide top.val).testBit (1536 * e + l.val)).toNat)
    (fun r => r.val = lead.val + ∑ e ∈ Finset.range 4, 2 ^ e * ((wide top.val).testBit (1536 * e + l.val)).toNat) _ _ _ (by simp)
    ⟨by simp; omega, by simp⟩ ?_ ?_) fun w hw => ?_
  · rintro e it it' r he n ⟨h1, h2⟩
    have he : e.val < 4 := he
    simp only [view.high_loop.body, n, bind_tc_ok]
    have : e.val * profile.CORE.val ≤ 3 * 1536 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i, hi⟩
    rw [hc] at hi
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    rw [Rust.Scalar.and_low (k := 1) (by simp), hi5, pow_one, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit, hi3,
      ← getElem!_pos top.val _ (by omega), hi2, show i4.val = i1.val % 64 by omega, ← bit_eq, show i1.val = 1536 * e.val + l.val by omega, bit] at hi6
    have := Bool.toNat_le ((wide top.val).testBit (1536 * e.val + l.val))
    step with UScalar.cast_inBounds_spec as ⟨i7, hi7⟩
    have pw : 2 ^ e.val ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    step as ⟨i8, hi8⟩
    have b8 : i7.val * 2 ^ e.val ≤ 1 * 2 ^ e.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)] at hi8
    step as ⟨w1, hw1⟩
    exact ⟨_, rfl, by rw [pow_succ]; omega, by rw [Finset.sum_range_succ, hw1, h2, hi8, hi7, hi6]; ring⟩
  · rintro it it' r n ⟨-, h2⟩
    simp only [view.high_loop.body, n, bind_tc_ok]
    exact ⟨_, rfl, h2⟩
  rw [spec_ok, Rust.Scalar.and_low (k := 4) (by simp), hw]; rfl

theorem w1_loop (v : view.View) (top : alloc.vec.Vec U64) (h : Row p) (hL : IsLimits L p) (hv : FitView p S v) (ht : top.val.length = 96) :
    view.View.take_top_loop1 ⟨0#usize, profile.CORE⟩ v.difference top v.w1 L ⦃ w1 L' => L' = L ∧ AllUnder 16 w1.val 6 ∧
      vi w1.val 6 = (afterTop p (shown v) (wide top.val)).w1 ⦄ := by
  have hc := core_val
  obtain ⟨-, -, -, -, -, -, -, -, -, k1, k2, -⟩ := h.sizes
  simp only [kept] at k1 k2
  unfold view.View.take_top_loop1
  refine index_loop _ (fun k (w1 : Array (Array U32 256#usize) 6#usize) => ∀ l < 1536, wordAt w1.val l < 16 ∧ (l < k → wordAt w1.val l =
    ((nats v.difference.val)[l]! / 2 ^ p.cores.middle.val + ∑ e ∈ Finset.range 4, 2 ^ e * ((wide top.val).testBit (1536 * e + l)).toNat) % 16))
    _ _ _ _ (by simp) (fun l hl => ⟨(allUnder_iff.1 hv.w1).2 l hl, by simp⟩) ?_ ?_
  · rintro l it it' w1 hl n g
    rw [hc] at hl
    simp only [view.View.take_top_loop1.body, n, bind_tc_ok, hL.profile]
    have := hv.difference
    step as ⟨w, hw⟩
    step as ⟨i1, hi1⟩
    rw [Nat.shiftRight_eq_div_pow] at hi1
    have : w.val / 2 ^ p.cores.middle.val ≤ w.val / 2 ^ 1 := Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
    have : w.val < 2 ^ 32 := w.hBounds
    refine spec_bind (high_spec top.deref i1 l (by simpa using ht) hl (by omega)) fun x hx => ?_
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨a, back, ha, hback⟩
    step as ⟨b, eb⟩
    have hs := wordAt_set (N := 6#usize) hl hi3 hi4 ha hback eb
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [hs]
    split
    · subst k
      refine ⟨by omega, fun _ => ?_⟩
      rw [hx, hi1, hw, nats_get _ (by omega), deref_val]
    · exact ⟨(g k hk).1, fun u => (g k hk).2 (by omega)⟩
  · rintro it it' w1 n g
    simp only [view.View.take_top_loop1.body, n, bind_tc_ok]
    refine ⟨_, rfl, rfl, allUnder_iff.2 ⟨by simp, fun l hl => (g l hl).1⟩, ?_⟩
    rw [vi_eq]
    dsimp only [afterTop]
    refine byPlace_congr fun l hl => ?_
    rw [(g l hl).2 (by omega)]; rfl

theorem afterTop_square (s : Shown) (top : ℕ) : (afterTop p s top).square =
    List.ofFn fun i : Fin 128 => mul (chal (afterTop p s top).c) (conj (chal (afterTop p s top).c)) (i.castLE (by omega)) := by
  simp only [afterTop]

theorem take_top_spec (W : Words64) (v : view.View) (reply : Slice U8) (h : Row p) (hL : IsLimits L p) (hv : FitView p S v)
    (hr : reply.val.length = ((blocks p S).map (topBytes p)).sum) :
    view.View.take_top v L reply ⦃ r v' => FitView p S v' ∧ match tops p (blocks p S) (bytes reply.val) with
      | none => r = .Err .Malformed ∧ v' = v
      | some ns => let s := afterTop p (shown v) (topOf p (blocks p S) ns)
        r = .Ok (decide ((sampleInBall ml65 real used (s.ct.take 48)).isSome ∧ Admitted (chal s.c))) ∧ shown v' = s ⦄ := by
  have hc := core_val
  have := @usize_big
  unfold view.View.take_top
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨top, ht⟩
  refine spec_bind (top_loop W v.parts reply top h hL hv.parts hr (by rw [ht, show i1.val = 96 by omega])) ?_
  rintro ⟨top1, state⟩ ⟨t1, t2⟩
  simp only [uncurry_apply_pair]
  cases eo : tops p (blocks p S) (bytes reply.val) with
  | none =>
    rw [eo] at t2
    subst t2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    exact ⟨hv, rfl, rfl⟩
  | some ns =>
    rw [eo] at t2
    obtain ⟨rfl, t2⟩ := t2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (w1_loop v top1 h hL hv t1) ?_
    rintro ⟨w1, _⟩ ⟨rfl, h1, h2⟩
    rw [t2] at h2
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    generalize es : afterTop p (shown v) (topOf p (blocks p S) ns) = s at h2 ⊢
    refine spec_bind (Mldsa.commitment_hash_spec .MlDsa65 v.mu w1.to_slice (by simpa [Mldsa.par] using h1)) fun ct hct => ?_
    have hl : (Mldsa.par .MlDsa65).lambda / 4 ≤ ct.to_slice.val.length := by simp [Mldsa.par]
    obtain ⟨⟨c, b⟩, e, g1, g2, g3⟩ := spec_imp_exists (Mldsa.try_challenge_exact .MlDsa65 ct.to_slice hl)
    have g := Mldsa.try_challenge_spec .MlDsa65 ct.to_slice hl
    rw [e] at g ⊢
    obtain ⟨-, g4, g5, -⟩ := spec_ok _ |>.1 g
    have e2 : bytes ct.val = s.ct := by
      rw [hct, Array.val_to_slice, ← es]
      exact congrArg (fun x => real.h (bytes v.mu.val ++ w1Encode ml65 x) 48 ++ List.replicate 16 0) (h2.trans (congrArg (·.w1) es.symm))
    have e3 : s.ct.take 48 = real.h ((shown v).mu ++ w1Encode ml65 s.w1) 48 := by
      rw [← es]; exact List.take_left' (by simp [Fips204.Xof.h])
    rw [Array.val_to_slice, e2] at g2 g3
    replace g3 : b = (sampleInBall ml65 real used (s.ct.take 48)).isSome := g3
    have ec : rq c = s.c := g2.trans ((congrArg (fun x => toRq (ballLoop real used 49 x).1) e3).trans (by rw [← es]; rfl))
    simp only [bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Mldsa.centred_spec c g1) fun a ha => ?_
    have ea : coeffs a = chal s.c := funext fun i => by rw [chal, ← ec, ← ha]; exact (Mldsa.si_getElem a i i.isLt).symm
    have small (i : Fin 256) : |chal s.c i| ≤ 1 := by
      have := (Mldsa.norm1_le ..).1 g4 i
      rw [chal, ← ec, Int.abs_eq_natAbs]; exact_mod_cast this
    refine spec_bind (correlation_one _ a (by simp) fun i => ea ▸ (small i).trans (by norm_num)) fun sq hsq => ?_
    rw [ea] at hsq
    have close (x : Bool) (hx : x = true ↔ b = true ∧ Admitted (chal s.c)) :
        FitView p S { v with top := top1, w1 := w1, c_tilde := ct, c := c, square := sq } ∧
        (core.result.Result.Ok x : core.result.Result Bool seed_engine.Abort) =
          .Ok (decide ((sampleInBall ml65 real used (s.ct.take 48)).isSome ∧ Admitted (chal s.c))) ∧
        shown { v with top := top1, w1 := w1, c_tilde := ct, c := c, square := sq } = s := by
      refine ⟨⟨hv.difference, hv.parts, t1, h1, ⟨g1, g4, g5⟩, hv.low, hv.d⟩, ?_, ?_⟩
      · rw [core.result.Result.Ok.injEq, Bool.eq_iff_iff, decide_eq_true_iff, ← g3]; exact hx
      refine Shown.ext (by rw [← es]; rfl) (by rw [← es]; rfl) (by rw [← es]; rfl) (t2.trans (by rw [← es]; simp only [afterTop])) h2 e2 ec ?_
        (by rw [← es]; rfl) (by rw [← es]; rfl)
      have := afterTop_square (p := p) (shown v) (topOf p (blocks p S) ns)
      rw [es] at this
      rw [this]
      have ls : sq.val.length = 128 := sq.property
      refine List.ext_getElem (by rw [List.length_ofFn]; exact (List.length_map _).trans ls) fun i h1 h2 => ?_
      rw [List.length_ofFn] at h2
      have := hsq ⟨i, by omega⟩ h2
      rw [getElem!_pos sq.val _ (h2.trans_eq ls.symm)] at this
      rw [List.getElem_ofFn]
      exact (List.getElem_map _).trans this
    split
    · refine spec_bind (spread_spec sq _ hsq fun i => (self_le small i).trans (by norm_num)) fun x hx => ?_
      split
      · exact (spec_ok _).2 (close _ ⟨fun _ => ⟨‹_›, by rw [Admitted, ← hx]; scalar_tac⟩, fun _ => rfl⟩)
      · unfold rule.ADMITTED
        step as ⟨i4, hi4⟩
        step as ⟨u, hu⟩
        exact close _ ⟨fun d => by simp [hu] at d, fun d => absurd d.2 (by rw [Admitted, ← hx]; scalar_tac)⟩
    · exact (spec_ok _).2 (close _ ⟨fun d => (by cases d), fun d => absurd d.1 ‹_›⟩)

theorem atCore_small (h : Row p) (l : ℕ) : |(atCore p.cores l).block.1| < 2 ^ 12 ∧ |(atCore p.cores l).block.2| < 2 ^ 12 :=
  h.cores.block_small (h.cores.line_lt (Nat.mod_lt _ (by have := h.cores.block_eq; omega)))

theorem take_low_spec (v : view.View) (sums : Slice U32) (a : Usize) (k : ℕ) (h : Row p) (hL : IsLimits L p) (hv : FitView p S v)
    (hs : sums.val.length = block p.cores) (hq : Red sums.val) (ha : a.val = k * block p.cores) (hk : a.val + block p.cores ≤ 1536) :
    view.View.take_low v L sums a ⦃ b v' => FitView p S v' ∧
      shown v' = { shown v with low := (shown v).low.take a.val ++ nats sums.val ++ (shown v).low.drop (a.val + block p.cores) } ∧
      (b = true ↔ ∀ l, a.val ≤ l → l < a.val + block p.cores → InWindow p l (lowPart p (shown v') l)) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, k1, k2, -⟩ := h.sizes
  simp only [kept] at k1 k2
  have := @usize_big
  have hw : L.window.val.length = block p.cores := by simpa using congrArg List.length hL.window
  unfold view.View.take_low
  rw [hL.profile]
  refine spec_bind castQ fun Q hQ => ?_
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e2 : i2.val = ((q - 1) / 2 ^ kept p : ℕ) := by
    rw [hi2, Int.shiftRight_eq_div_pow, hi, hQ, hi1]; push_cast; rfl
  have : (q - 1) / 2 ^ kept p ≤ 2 ^ 23 := (Nat.div_le_self ..).trans (by norm_num)
  step as ⟨cell, hcell⟩
  step as ⟨u, hu⟩
  subst hu
  apply spec_bind (Pₘ := fun m : I64 => m.val = 3136)
  · rw [if_pos rfl]; unfold view.MARGIN
    step as ⟨m, hm⟩
    simpa using hm
  intro m hm
  let P (l : ℕ) : Prop := InWindow p (a.val + l) (((nats sums.val)[l]! + 16 * ((q - 1) / 2 ^ kept p) * (nats v.difference.val)[a.val + l]!) % q)
  unfold view.View.take_low_loop
  refine index_loop _ (fun j (s : view.View × Bool) => (∃ w : alloc.vec.Vec U32, s.1 = { v with low := w } ∧ w.val.length = 1536 ∧
    ∀ l (h : l < w.val.length), w.val[l] = if a.val ≤ l ∧ l < a.val + j then sums.val[l - a.val]! else v.low.val[l]!) ∧
    (s.2 = true ↔ ∀ l < j, P l)) _ _ _ _ (by simp) ⟨⟨v.low, rfl, hv.low.1, fun l hl => by rw [if_neg (by simp), getElem!_pos v.low.val _ hl]⟩, by simp⟩ ?_ ?_
  · rintro l it it' ⟨_, good⟩ hl e ⟨⟨w, rfl, w1, w2⟩, hg⟩
    have hl : l.val < block p.cores := by simpa [hs] using hl
    have := hv.difference
    simp only [view.View.take_low_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨i1, hi1⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨x', hx'⟩
    obtain rfl : x' = x := hx'.trans hx.symm
    have xq : x'.val < q := hq _ (hx ▸ List.getElem_mem _)
    refine spec_bind (cast32 x') fun i3 h3 => ?_
    step as ⟨i4, hi4⟩
    step as ⟨d, hd⟩
    refine spec_bind (cast32 d) fun i6 h6 => ?_
    have db : d.val < 2 ^ 32 := d.hBounds
    have nb : 16 * ((q - 1) / 2 ^ kept p) * d.val ≤ 16 * 2 ^ 23 * 2 ^ 32 := Nat.mul_le_mul (by omega) db.le
    have e7 : cell.val * i6.val = (16 * ((q - 1) / 2 ^ kept p) * d.val : ℕ) := by rw [hcell, e2, h6]; push_cast; ring
    step as ⟨i7, hi7⟩
    rw [e7] at hi7
    unfold q at xq
    step as ⟨i8, hi8⟩
    step as ⟨low, hlow⟩
    have el : low.val = ((x'.val + 16 * ((q - 1) / 2 ^ kept p) * d.val) % q : ℕ) := by
      rw [hlow, hi8, h3, hi7, hQ, Int.tmod_eq_emod_of_nonneg (by omega)]; push_cast; rfl
    have : (x'.val + 16 * ((q - 1) / 2 ^ kept p) * d.val) % q < 8380417 := Nat.mod_lt _ (by norm_num)
    step as ⟨below, above, hy⟩
    have ew : (below.val, above.val) = (atCore p.cores (a.val + l.val)).block := by
      have := List.getElem_of_eq hL.window (i := l.val) (by simpa [hw] using hl)
      simp only [List.getElem_map, List.getElem_range, ← hy] at this
      rw [this, atCore, atCore, ha, Nat.mul_add_mod_self_right]
    obtain ⟨s1, s2⟩ := atCore_small h (a.val + l.val)
    rw [← ew, abs_lt] at s1 s2
    dsimp only at s1 s2
    step as ⟨i9, hi9⟩
    have eP : P l.val ↔ i9.val ≤ low.val ∧ low.val < Q.val - below.val - m.val := by
      simp only [P, InWindow, ← ew]
      rw [nats_get _ (by omega), nats_get _ (by omega), ← hx, show v.difference.val[a.val + l.val]'(by omega) = d by rw [hd]; simp [hi4], ← el, hi9,
        hm, hQ]
      rfl
    apply spec_bind (Pₘ := fun r : alloc.vec.Vec U32 × Bool => r.1 = back x' ∧ (r.2 = true ↔ P l.val))
    · split
      · step as ⟨i10, hi10⟩
        step as ⟨i11, hi11⟩
        rw [decide_eq_true_iff, eP]; scalar_tac
      · exact (spec_ok _).2 ⟨rfl, by rw [eP]; simp only [Bool.false_eq_true, false_iff]; scalar_tac⟩
    rintro ⟨_, b⟩ ⟨rfl, hb'⟩
    refine ⟨_, rfl, ⟨back x', rfl, by simp [hb, w1], fun j hj => ?_⟩, ?_⟩
    · simp only [hb, alloc.vec.Vec.set_val_eq, List.getElem_set]
      split
      · rw [if_pos (by omega), hx, show j - a.val = l.val by omega, getElem!_pos]
      · rw [w2]; exact if_congr (by omega) rfl rfl
    · simp only [Bool.and_eq_true, hg, hb', Nat.forall_lt_succ_right]
  · rintro it it' ⟨_, good⟩ e ⟨⟨w, rfl, w1, w2⟩, hg⟩
    simp only [view.View.take_low_loop.body, e, bind_tc_ok]
    rw [show sums.len.val = block p.cores by simpa using hs] at w2 hg
    have l0 := hv.low.1
    refine ⟨_, rfl, ⟨hv.difference, hv.parts, hv.top, hv.w1, hv.c, ⟨w1, fun x hx => ?_⟩, hv.d⟩,
      Shown.ext rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl, hg.trans ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have : j < 1536 := w1 ▸ hj
      rw [w2]
      split
      · rw [getElem!_pos _ _ (by omega)]; exact hq _ (List.getElem_mem _)
      · rw [getElem!_pos _ _ (by omega)]; exact hv.low.2 _ (List.getElem_mem _)
    · refine congrArg nats (show w.val = v.low.val.take a.val ++ sums.val ++ v.low.val.drop (a.val + block p.cores) from
        List.ext_getElem (by simp; omega) fun j h1 h2 => ?_) |>.trans (by simp [shown, nats])
      rw [w2]
      simp only [List.getElem_append, List.length_append, List.length_take, List.getElem_take, List.getElem_drop,
        Nat.min_eq_left (show a.val ≤ v.low.val.length by omega)]
      split_ifs <;> first | omega | (rw [getElem!_pos _ _ (by omega)]; try (congr 1; omega))
    · have (l : ℕ) (hl : l < block p.cores) : P l ↔ InWindow p (a.val + l) (lowPart p (shown { v with low := w }) (a.val + l)) := by
        simp only [P, lowPart, shown]
        rw [nats_get w.val (by omega), w2, if_pos (by omega), Nat.add_sub_cancel_left, nats_get _ (by omega), getElem!_pos sums.val _ (by omega)]
      exact ⟨fun g l h1 h2 => by have := (this (l - a.val) (by omega)).1 (g _ (by omega)); rwa [show a.val + (l - a.val) = l by omega] at this,
        fun g l hl => (this l hl).2 (g _ (by omega) (by omega))⟩

theorem take_spec (W : Words64) (v : view.View) (step : Usize) (reply : Slice U8) (h : Row p) (hL : IsLimits L p) (hv : FitView p S v) :
    view.View.take v L step reply ⦃ r v' => FitView p S v' ∧ match take p (shown v) step.val (bytes reply.val) with
    | .ok (s, b) => r = .Ok b ∧ shown v' = s
    | .error e => r = .Err e ∧ v' = v ⦄ := by
  obtain ⟨b1, -, b3, b4, b5, b6⟩ := h.cores.block_eq
  have := @usize_big
  have ep : (shown v).parts = blocks p S := hv.parts
  unfold view.View.take
  rw [hL.profile]
  split
  · rw [spec_ok, take, if_pos (.inl (by simp only [stages]; scalar_tac))]
    exact ⟨hv, rfl, rfl⟩
  have hs : step.val ≤ p.cores.stages.val := by scalar_tac
  refine spec_bind (reply_bytes_spec W _ step h hL (by rw [deref_val]; exact hv.parts)) fun m em => ?_
  split
  · rw [spec_ok, take, if_pos (.inr (by rw [bytes_length, ep]; scalar_tac))]
    exact ⟨hv, rfl, rfl⟩
  have hl : reply.val.length = replyBytes p (blocks p S) step.val := by scalar_tac
  have ok1 : ¬ (stages p < step.val ∨ (bytes reply.val).length ≠ replyBytes p (shown v).parts step.val) := by
    rw [ep, bytes_length]; simp only [stages]; omega
  split
  · have e : step.val = 0 := by scalar_tac
    refine spec_mono (take_top_spec W v reply h hL hv (by rw [hl, e]; rfl)) ?_
    rintro ⟨r, v'⟩ ⟨g1, g2⟩
    refine ⟨g1, ?_⟩
    rw [take, if_neg ok1, if_pos e, ep]
    cases eo : tops p (blocks p S) (bytes reply.val) <;> rw [eo] at g2 <;> exact g2
  have e0 : step.val ≠ 0 := by scalar_tac
  rw [replyBytes, if_neg e0] at hl
  refine spec_bind (block_spec' h.cores) fun n en => spec_bind (block_spec' h.cores) fun n' en' =>
    spec_bind (bytes_spec W n' _ (by omega) (by simp)) fun len hlen => ?_
  rw [show (23#usize : Usize).val = 23 from rfl, en'] at hlen
  step as ⟨s1, hs1⟩
  have e1 : bytes s1.val = (bytes reply.val).take ((block p.cores * 23 + 7) / 8) := by rw [hs1, hlen]; simp [bytes, List.map_take]
  refine spec_bind (take_residues_spec W s1 _ (by omega)) fun r hr => ?_
  rw [en, e1] at hr
  rcases Take.cases hr with ⟨rfl, eo⟩ | ⟨sums, l, rfl, eo, rfl⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on, spec_ok]
    rw [take, if_neg ok1, if_neg e0]
    simp only [eo]
    exact ⟨hv, rfl, rfl⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  have ls : sums.val.length = block p.cores := by simpa using Take.unpackQ_length eo
  have rs : Red sums.val := fun x hx => of_decide_eq_true (Option.filter_eq_some_iff.1 eo).2 x.val (List.mem_map_of_mem hx)
  have hk : (step.val - 1) * block p.cores + block p.cores = step.val * block p.cores := by
    rw [← Nat.succ_mul]; congr 1; omega
  have hk' : step.val * block p.cores ≤ 1536 := b1 ▸ Nat.mul_le_mul_right _ hs
  have low (u : view.View) (hu : FitView p S u) (d : ℕ) (eu : shown u = { shown v with d := d })
      (ed : (if step.val = stages p then (unpackP 1 ((bytes reply.val).drop ((block p.cores * 23 + 7) / 8))).map (·[0]!) else some (shown v).d) = some d) :
      (do let i ← step - 1#usize
          let j ← i * n
          let (b, w) ← view.View.take_low u L sums.deref j
          ok ((core.result.Result.Ok b : core.result.Result Bool seed_engine.Abort), w)) ⦃ r v' => FitView p S v' ∧
        match take p (shown v) step.val (bytes reply.val) with
        | .ok (s, b) => r = .Ok b ∧ shown v' = s
        | .error e => r = .Err e ∧ v' = v ⦄ := by
    step as ⟨i, hi⟩
    have : i.val * n.val ≤ 1536 := by rw [hi, en]; omega
    step as ⟨j, hj⟩
    rw [hi, en] at hj
    refine spec_bind (take_low_spec u sums.deref j _ h hL hu (by simpa using ls) (by simpa using rs) hj (by omega)) ?_
    rintro ⟨b, w⟩ ⟨g1, g2, g3⟩
    rw [hj, hk, eu, deref_val] at g2
    rw [hj, hk, g2] at g3
    simp only [uncurry_apply_pair, spec_ok]
    rw [take, if_neg ok1, if_neg e0]
    have := And.intro (congrArg (core.result.Result.Ok (E := seed_engine.Abort)) (Bool.eq_iff_iff.2 (g3.trans decide_eq_true_iff.symm))) g2
    by_cases c : step.val = stages p
    · rw [if_pos c] at ed
      simp only [eo, Option.bind_eq_bind, Option.bind_some, if_pos c, ed]
      exact ⟨g1, this⟩
    · rw [if_neg c] at ed
      cases ed
      simp only [eo, Option.bind_eq_bind, Option.bind_some, if_neg c]
      exact ⟨g1, this⟩
  split
  · have e : step.val = stages p := by simp only [stages]; scalar_tac
    step as ⟨s2, hs2⟩
    have e2 : bytes s2.val = (bytes reply.val).drop ((block p.cores * 23 + 7) / 8) := by rw [hs2, hlen]; simp [bytes, List.map_drop]
    refine spec_bind (takeP_here W s2 1#usize (by simp)) fun r hr => ?_
    rw [e2, show (1#usize : Usize).val = 1 from rfl] at hr
    rcases Take.cases hr with ⟨rfl, ed⟩ | ⟨ds, l, rfl, ed, rfl⟩
    · simp only [bind_tc_ok, Take.passed_on, spec_ok]
      rw [take, if_neg ok1, if_neg e0]
      simp only [eo, ed, if_pos e]
      exact ⟨hv, rfl, rfl⟩
    simp only [bind_tc_ok]
    obtain ⟨u1, u2⟩ := Option.filter_eq_some_iff.1 ed
    have ld : ds.val.length = 1 := by
      unfold unpack at u1
      split at u1
      · simpa [split] using (congrArg List.length (Option.some.inj u1)).symm
      · cases u1
    step as ⟨d, hd⟩
    exact low _ ⟨hv.difference, hv.parts, hv.top, hv.w1, hv.c, hv.low, of_decide_eq_true u2 _ (hd ▸ List.mem_map_of_mem (List.getElem_mem _))⟩ d.val rfl
      (by rw [if_pos e, ed, Option.map_some, nats_get _ (by omega), hd])
  · exact low v hv _ rfl (if_neg (by simp only [stages]; scalar_tac))

theorem newView_spec (W : Words64) (difference : Slice U32) (mu : Array U8 64#usize) (S : U32) (h : Row p) (hL : IsLimits L p)
    (hS : Chosen p S.val) (hd : difference.val.length = 1536) :
    view.View.new L difference mu S ⦃ v => FitView p S.val v ∧ shown v = opening p S.val (nats difference.val) (bytes mu.val) ⦄ := by
  have hc := core_val
  have := @usize_big
  unfold view.View.new
  rw [hL.profile]
  step as ⟨d, ed⟩
  replace ed : d.val = difference.val := by rw [ed]; rfl
  step as ⟨parts, ep⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨top, ht⟩
  step as ⟨low, hlow⟩
  rw [show i1.val = 96 by omega] at ht
  rw [hc] at hlow
  have z0 (j : ℕ) (hj : j < 256) : ((Array.repeat 256#usize 0#u32).val[j]!).val = 0 := by
    have one (n i : ℕ) (h : i < n) : (List.replicate n 0#u32)[i]! = 0#u32 := by simp [h]
    rw [Array.repeat_val, one (256#usize : Usize).val _ hj]; rfl
  have zq : rq (Array.repeat 256#usize 0#u32) = .replicate 256 0 := by
    refine Mldsa.rq_ext fun j => ?_
    rw [Mldsa.fv, z0 j j.isLt]
    simp [Vector.get]
  have zc (j : Fin 256) : (centre1 (rq (Array.repeat 256#usize 0#u32)))[j].natAbs = 0 := by
    rw [zq]; simp [centre1, Fips204.modpm]
  refine ⟨⟨(congrArg List.length ed).trans hd, ep, by rw [ht, List.length_replicate], allUnder_iff.2 ⟨by simp, fun l hl => by rw [wordAt_zero 6#usize hl]; omega⟩,
    ⟨fun j hj => by rw [z0 j hj]; norm_num, (Mldsa.norm1_le ..).2 fun j => (zc j).trans_le (Nat.zero_le _),
      (Finset.sum_eq_zero fun j _ => zc j).trans_le (Nat.zero_le _)⟩,
    ⟨by rw [hlow, List.length_replicate], fun x hx => by rw [hlow] at hx; rw [List.eq_of_mem_replicate hx]; norm_num⟩,
    show 0 < wideP by unfold wideP; omega⟩, Shown.ext rfl (congrArg nats ed) ep ?_ ?_ ?_ zq ?_ ?_ rfl⟩
  · exact Nat.eq_of_testBit_eq fun i => by rw [opening, Nat.zero_testBit, ← zeros 96 i, ← ht]; rfl
  · exact (vi_eq ..).trans (byPlace_congr fun l hl => by rw [wordAt_zero 6#usize hl]; rfl)
  · simp only [shown, opening, Array.repeat_val, bytes, List.map_replicate]; rfl
  · simp only [shown, opening, Array.repeat_val, ints, List.map_replicate]; rfl
  · simp only [shown, opening, hlow, nats, List.map_replicate]; rfl

theorem shown_inj {v v' : view.View} (h : FitView p S v) (h' : FitView p S v') (e : shown v = shown v') : v = v' := by
  have un {ty} {a b : List (UScalar ty)} (e : nats a = nats b) : a = b := List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) e
  have si {ty} {a b : List (IScalar ty)} (e : ints a = ints b) : a = b := List.map_injective_iff.2 (fun _ _ => IScalar.eq_of_val_eq) e
  have pa : Function.Injective part := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ e => by
    simp only [part, Prod.mk.injEq] at e
    rw [UScalar.eq_of_val_eq e.1, UScalar.eq_of_val_eq e.2.1, UScalar.eq_of_val_eq e.2.2]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := Shown.ext_iff.1 e
  have c : v.c = v'.c := by
    refine Std.Array.ext _ _ (List.ext_getElem (by simp) fun j h1 h2 => UScalar.eq_of_val_eq ?_)
    have hj : j < 256 := by simpa using h1
    have := congrArg (fun x : Rq => x[j].val) e7
    simp only [shown, rq, Vector.getElem_ofFn, ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt (h.c.1 j hj), Nat.mod_eq_of_lt (h'.c.1 j hj), getElem!_pos v.c.val _ h1, getElem!_pos v'.c.val _ h2] at this
  have w1 : v.w1 = v'.w1 := words_ext fun l hl => by
    have := congrArg (NunatakCores.place · l) e5
    simp only [shown] at this
    rw [place_vi (n := 6) _ hl, place_vi (n := 6) _ hl] at this
    exact_mod_cast this
  have top := wide_inj (h.top.trans h'.top.symm) e4
  cases v; cases v'
  simp only [view.View.mk.injEq]
  exact ⟨Std.Array.ext _ _ (bytes_injective e1), alloc.vec.Vec.ext _ _ (un e2), alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 pa e3),
    alloc.vec.Vec.ext _ _ top, w1, Std.Array.ext _ _ (bytes_injective e6), c, Std.Array.ext _ _ (si e8), alloc.vec.Vec.ext _ _ (un e9),
    UScalar.eq_of_val_eq e10⟩

end Refine.Serac.Proof
