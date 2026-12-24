import Refine.PingoHelped.Proof.Dealt.Deals
import Refine.PingoHelped.Proof.Dealt.Cells
import Refine.Pingo.Proof.Rows
/-! # Names and lengths -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt

open Rust.Scalar
open Refine.Glaze (rounded mul_div_spec mul_shift_spec)

theorem tests_val_nm : link.TESTS.val = 160 := by simp [link.TESTS]
theorem rows_val_nm : relation.rows.ROWS.val = 96 := by simp [relation.rows.ROWS]
theorem width_le_nm {m : ℕ} (h : m < 2 ^ 20) : 1 ≤ Nat.clog 2 (m + 2) ∧ Nat.clog 2 (m + 2) ≤ 21 :=
  ⟨Nat.clog_pos (by norm_num) (by omega), (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)⟩
theorem levels_le_nm {m : ℕ} (h : m < 2 ^ 20) : levels m ≤ 21 := by
  have := width_le_nm h
  exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (by unfold tested width; omega)
theorem sharings_lt {m : ℕ} (h : m < 2 ^ 20) : 0 < sharings m ∧ sharings m < 2 ^ 13 := by
  have := width_le_nm h; have := levels_le_nm h
  unfold sharings entries width; omega
theorem masks_is : relation.MASKS ⦃ r => r.val = 462 ⦄ := by
  have : relation.FOLD.val = 19 := by simp [relation.FOLD]
  have : relation.ENTRIES.val = 405 := by simp [relation.ENTRIES]
  unfold relation.MASKS; step*
theorem scale_len_is (s : relation.rows.Scale) (h : s.bits.val ≤ 32) : relation.rows.Scale.len s ⦃ r => r.val = 12 * s.bits.val ⦄ := by
  have := rows_val_nm
  have : (UScalar.cast .Usize s.bits).val = s.bits.val := by simp
  unfold relation.rows.Scale.len
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  scalar_tac
theorem body_is : relation.BODY ⦃ r => r.val = 4980 ⦄ := by
  have : relation.FOLD.val = 19 := by simp [relation.FOLD]
  have : relation.ENTRIES.val = 405 := by simp [relation.ENTRIES]
  have : fp.EXT_BYTES.val = 30 := by simp [fp.EXT_BYTES]
  have := bytes10
  have sc : relation.SCALE ⦃ s => s.bits.val = 30 ⦄ := by unfold relation.SCALE; step*
  unfold relation.BODY
  step as ⟨a, ha⟩
  step with sc as ⟨s, hs⟩
  step with scale_len_is s (by omega) as ⟨b, hb⟩
  step*

section
variable (hw : Words64) (m : Usize) (h : m.val < 2 ^ 20)
include hw h
theorem width_is : link.width m ⦃ r => r.val = width m.val ⦄ := by
  have := width_le_nm h
  have := hw.max
  unfold link.width width
  step as ⟨a, ha⟩
  step with depth_spec hw a (by omega) as ⟨d, hd⟩
  rw [ha] at hd
  step*
theorem link_levels_is : link.levels m ⦃ r => r.val = levels m.val ⦄ := by
  have := width_le_nm h
  have := hw.max
  have := tests_val_nm
  unfold link.levels link.bits levels tested
  step as ⟨a, ha⟩
  step with width_is hw m h as ⟨w, e⟩
  unfold width at e ⊢
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step with depth_spec hw d (by scalar_tac) as ⟨x, hx⟩
  rw [hx]; congr 1; scalar_tac
theorem sharings_is : link.sharings m ⦃ r => r.val = sharings m.val ⦄ := by
  have := width_le_nm h
  have := levels_le_nm h
  have := hw.max
  have := tests_val_nm
  have := rows_val_nm
  unfold link.sharings link.entries sharings entries
  step with width_is hw m h as ⟨w, e⟩
  unfold width at e ⊢
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with link_levels_is hw m h as ⟨l, hl⟩
  step*
theorem body_len_is : link.body_len m ⦃ r => r.val = 20 + 10 * sharings m.val + 312 ⦄ := by
  have := sharings_lt h
  have := hw.max
  have := tests_val_nm
  have := bytes10
  have sc : link.SCALE.bits.val = 26 := by simp [link.SCALE]
  unfold link.body_len
  step as ⟨a, ha⟩
  step with sharings_is hw m h as ⟨s, e⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step with scale_len_is link.SCALE (by omega) as ⟨d, hd⟩
  step*
end

variable {g : key.Group} {ℓ : pingo.engine.Layout} {G : Group} (hw : Words64) (hg : IsGroup g G) (hl : IsLayout ℓ G)
include hl in
theorem twins_is : dealt.names.twins ℓ ⦃ r => r.val = G.twins ∧ r.val < 2 ^ 20 ⦄ := by
  have := SCORE_BITS_val
  obtain ⟨l1, -, l3, -⟩ := hl
  unfold dealt.names.twins Group.twins; step*
include hl in
theorem pooled_is : dealt.names.pooled ℓ ⦃ r => r.val = G.pooled ∧ r.val < 2 ^ 21 ⦄ := by
  have : pingo.params.KAPPA.val = 128 := by simp [pingo.params.KAPPA]
  have := tests_val_nm
  unfold dealt.names.pooled Group.pooled
  step with twins_is hl as ⟨a, ha, hb⟩
  step as ⟨b, e1⟩
  step as ⟨c, e2⟩
  omega
include hw hg in
theorem deal_is (pid) (q : Usize) (use) (b n m : Usize) (hq : q.val < 25) (h0 : 0 < n.val) (hn : n.val < 2 ^ 24) (hm : m.val ≤ 64) :
    dealt.names.deal g pid q use b n m ⦃ (IsDeal · ⟨bytes pid.val ++ two q.val ++ bytes [use] ++ two b.val, q.val, G.a, n.val, m.val⟩) ⦄ := by
  obtain ⟨e1, -, e2, -⟩ := hg.facts
  obtain ⟨-, a1, a2, a3⟩ := hg.plan
  unfold dealt.names.deal rows.Plan.impl.receivers
  rw [bind_tc_ok, e1, e2]
  obtain ⟨d, e, -⟩ := spec_imp_exists ((deals hw).1 g.plan.receivers q n m pid use b (a1 ▸ a2) (a1 ▸ a3) hq hn hm)
  rw [e]
  exact (spec_ok _).2 ⟨a2, a3, hq, h0, hn, hm, _, _, _, _, _, _, _, e, by rw [a1]⟩
include hg in
theorem numbers_is : relation.Numbers.new g.d ⦃ IsNumbers G.numbers ⦄ := by
  have hL := LN2_val
  have hb := hg.row.1.Bt
  have c := up128 g.d.b
  have q1 : 1000000 * (ln2w / 2 ^ 26) = 878668439483319573618263538048000000 := by decide +kernel
  have q2 : ln2w / 2 ^ 20 = 56234780126932452711568866435087 := by decide +kernel
  have bt : g.d.b.val = G.numbers.b ∧ (G.numbers = ⟨280166, 13283006, 47014839⟩ ∨ G.numbers = ⟨260197, 11456978, 46066040⟩) := by
    unfold Group.numbers
    rcases hg.facts.2.2.2.1 with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, hb, b]
  obtain ⟨b1, b2⟩ := bt
  have bb : g.d.b.val = 280166 ∨ g.d.b.val = 260197 := by rcases b2 with e | e <;> simp [b1, e]
  unfold relation.Numbers.new
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  have vi : i.val = 2 ^ 65 := hi.trans (shl128 65 (by norm_num))
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have v2 : i2.val = 2 ^ 51 := h2.trans (shl128 51 (by norm_num))
  step with mul_div_spec i1 i2 10000#i128 (by simp) (by rw [h1, v2, c]; rcases bb with e | e <;> rw [e] <;> decide +kernel) as ⟨i3, h3⟩
  rw [h1, v2, c] at h3
  have v3 : i3.val = 232 * g.d.b.val * 2 ^ 51 / 10000 := by rw [h3]; rcases bb with e | e <;> rw [e] <;> decide +kernel
  have b3 : 0 ≤ i3.val ∧ i3.val < 2 ^ 70 := by rw [v3]; rcases bb with e | e <;> rw [e] <;> decide +kernel
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have v5 : i5.val = 12 * 2 ^ 73 := by rw [h5, size128i]; decide +kernel
  step as ⟨i6, h6⟩
  have v6 : i6.val = 2 ^ 100 := h6.trans (shl128 100 (by norm_num))
  step as ⟨i7, h7⟩
  rw [hL, shr_eq] at h7
  have v7 : i7.val = ln2w / 2 ^ 26 := h7
  have w7 : ln2w / 2 ^ 26 = 878668439483319573618263538048 := by decide +kernel
  step as ⟨i8, h8⟩
  have v8 : i8.val = 878668439483319573618263538048000000 := by rw [h8, v7, ← q1]
  step with mul_div_spec i5 i6 i8 (by rw [v8]; norm_num) (by rw [v5, v6, v8]; decide +kernel) as ⟨i9, h9⟩
  have v9 : i9.val = 163510432946311034 := by rw [h9, v5, v6, v8]; decide +kernel
  step as ⟨wide, hwide⟩
  have sq : 0 ≤ (IScalar.cast .I128 g.d.b).val * (IScalar.cast .I128 g.d.b).val ∧ (IScalar.cast .I128 g.d.b).val * (IScalar.cast .I128 g.d.b).val < 2 ^ 40 := by
    rw [c]; rcases bb with e | e <;> rw [e] <;> decide +kernel
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  rw [hL, shr_eq] at h11
  have v11 : i11.val = 56234780126932452711568866435087 := h11.trans q2
  step with mul_shift_spec i10 i11 118#u32 (by simp) (by simp) (by rw [h10, v11, c]; rcases bb with e | e <;> rw [e] <;> decide +kernel) as ⟨i12, h12⟩
  rw [h10, v11, c] at h12
  step as ⟨i14, h14⟩
  rw [shr_eq, hwide, h4, vi, v3, v9] at h14
  refine ⟨b1, ?_, ?_, ?_⟩
  · rw [IScalar.cast_val_eq, h12, b1]; rcases b2 with e | e <;> rw [e] <;> decide +kernel
  · rw [IScalar.cast_val_eq, h14, b1]; rcases b2 with e | e <;> rw [e] <;> decide +kernel
  · rcases b2 with e | e <;> rw [e] <;> decide +kernel
include hg in
theorem passes_is (c : U16) (s : Slice U16) (hs : s.length < 2 ^ 15) : dealt.names.passes g c s ⦃ r => (r = true ↔ G.Passes c.val (nats s.val)) ⦄ := by
  have lf : relation.LIFT ⦃ r => r.val = 4096 ⦄ := by
    unfold relation.LIFT
    step as ⟨a, ha⟩
    rw [ha]; simp [I64.size, I64.numBits]; decide +kernel
  unfold dealt.names.passes
  simp only [lift, bind_tc_ok]
  have l : dealt.names.passes_loop ⟨0#usize, s.len⟩ s (UScalar.cast .U32 c) ⦃ v => v.val = c.val + (nats s.val).sum + 4096 * s.length ⦄ := by
    unfold dealt.names.passes_loop
    refine index_loop _ (fun k (v : U32) => v.val = c.val + (nats (s.val.take k)).sum + 4096 * k ∧ v.val ≤ (k + 1) * 69631) _ _ _ _ (by simp)
      ⟨by simp [nats], by scalar_tac⟩ ?_ ?_
    · intro i it it' v hi e ⟨h1, h2⟩
      have hi : i.val < s.val.length := by simpa using hi
      simp only [dealt.names.passes_loop.body, e, lift, bind_tc_ok]
      step as ⟨x, hx⟩
      have : (UScalar.cast .U32 x).val = x.val := by simp
      step with lf as ⟨y, hy⟩
      have : (IScalar.hcast .U32 y).val = 4096 := by rw [IScalar.hcast_val_eq, hy]; rfl
      have x16 : x.val < 2 ^ 16 := x.hBounds
      have hs : s.val.length < 2 ^ 15 := hs
      generalize IScalar.hcast .U32 y = y' at *
      generalize UScalar.cast .U32 x = x' at *
      step as ⟨z, hz⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_, by omega⟩
      rw [List.take_succ_eq_append_getElem hi, nats_append, List.sum_append, ← hx]
      simp only [nats, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 ⊢
      omega
    · intro it it' v e ⟨h1, _⟩
      simpa [dealt.names.passes_loop.body, e] using h1
  step with l as ⟨v, hv⟩
  refine spec_mono (in_window_spec hg.row.1 v) fun b hb => ?_
  rw [hb, Coin.Row.InWindow, ZMod.val_natCast, hv, Group.Passes, nats_length]
  simp only [Slice.length]
  omega

theorem names' : Names := fun hw g ℓ G hg hl => by
  have m := hw.max
  have b10 := bytes10
  have hl' := hl
  obtain ⟨l1, l2, l3, l4, -⟩ := hl'
  obtain ⟨e1, e2, e3, -⟩ := hg.facts
  refine ⟨?_, ?_, ?_, ?_, cells_len_is hw hg hl, ?_, numbers_is hg, fun pid b q hq => ⟨?_, ?_, ?_⟩, commit_is hw hg hl,
    open_is hw hg hl, passes_is hg⟩
  · unfold dealt.names.request dealt.names.request_loop
    rw [e2]
    refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = List.range k) (fun v : alloc.vec.Vec Usize => nats v.val = List.range 25)
      _ _ _ (by simp) (by simp [nats]) ?_ ?_) fun v hv => ?_
    · intro i it it' v hi e hv
      have : v.val.length = i.val := by simpa using congrArg List.length hv
      simp only [dealt.names.request_loop.body, e, bind_tc_ok]
      step as ⟨w, hw⟩
      exact ⟨w, rfl, by rw [hw, nats_append, hv, List.range_succ]; rfl⟩
    · intro it it' v e hv
      simpa [dealt.names.request_loop.body, e] using hv
    · have : v.val.length = 25 := by simpa using congrArg List.length hv
      refine spec_mono (request_spec hw _ ℓ (by simp [this])) fun r hr => ?_
      rw [hr, deref_val, hv, l1, l2]; rfl
  · unfold dealt.names.rooted_len Group.rootedLength
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with pooled_is hl as ⟨c, hc, hc'⟩
    step*
  · unfold dealt.names.linked_len Group.linkedLength
    step with twins_is hl as ⟨a, ha, ha'⟩
    step with body_len_is hw a ha' as ⟨b, hb⟩
    have := sharings_lt ha'
    rw [← ha]; step*
  · unfold dealt.names.proof_len Group.proofLength
    step with depth_spec hw ℓ.attempts (by omega) as ⟨d, hd⟩
    have : d.val ≤ 16 := hd ▸ (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨e, he⟩
    step with body_is as ⟨f, hf⟩
    rw [← l2]; step*
  · have : fp.EXT_BYTES.val = 30 := by simp [fp.EXT_BYTES]
    have : gf.BYTES.val = 32 := by simp [gf.BYTES]
    have r : pingo.names.RESPONSE ⦃ r => r.val = 3680 ⦄ := by unfold pingo.names.RESPONSE; step*
    unfold dealt.names.answer_len
    rw [e3]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step with r as ⟨d, hd⟩
    step*
  · unfold dealt.names.pool_deal
    step with pooled_is hl as ⟨a, ha, ha'⟩
    refine spec_mono (deal_is hw hg pid q 0#u8 0#usize a 0#usize hq (by unfold Group.pooled at ha; omega) (by omega) (by simp)) fun d hd => ?_
    rw [ha] at hd; exact hd
  · unfold dealt.names.link_deal
    step with twins_is hl as ⟨a, ha, ha'⟩
    step with sharings_is hw a ha' as ⟨n, hn⟩
    have := sharings_lt ha'
    refine spec_mono (deal_is hw hg pid q 1#u8 0#usize n 0#usize hq (by omega) (by omega) (by simp)) fun d hd => ?_
    rw [hn, ha] at hd; exact hd
  · have dg : gf.DEGREE.val = 51 := by simp [gf.DEGREE]
    unfold dealt.names.block_deal
    rw [e3]
    simp only [lift, bind_tc_ok]
    have k : (core.convert.num.FromUsizeBool.from (decide (q ≤ 12#usize))).val = if q.val ≤ 12 then 1 else 0 := by
      by_cases c : q.val ≤ 12
      · rw [if_pos c, decide_eq_true (show q ≤ 12#usize from c)]; rfl
      · rw [if_neg c, decide_eq_false (show ¬ q ≤ 12#usize from c)]; rfl
    generalize core.convert.num.FromUsizeBool.from _ = y at k
    have : y.val ≤ 1 := by split at k <;> omega
    step as ⟨a, ha⟩
    step with masks_is as ⟨c, hc⟩
    step as ⟨n, hn⟩
    step as ⟨s, hs⟩
    refine spec_mono (deal_is hw hg pid q 2#u8 b n s hq (by omega) (by omega) (by scalar_tac)) fun d hd => ?_
    have : n.val = (if q.val ≤ 12 then 465 else 462) ∧ s.val = if q.val ≤ 12 then 51 else 0 := by split at k <;> simp [*]
    rw [this.1, this.2] at hd; exact hd

end Refine.PingoHelped.Dealt
