import Refine.SeedEngine.Proof.Dots.Factors
import Refine.SeedEngine.Proof.Dots.Plain
import Refine.SeedEngine.Proof.CheckBits.Wipe
import Refine.SeedEngine.Proof.Keys
/-! # The joined products of a dot on bits -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.SeedEngine.Proof.Residue

theorem reads_of {l : List U64} {x : List K} {m outer : Usize} {v : View} {count n : ℕ} (hm : Degree m.val) (h : Planes m.val m.val count l x)
    (hc : count < cap) (hv : ViewOk v) (ho : Size outer) (hn : n ≤ 2 ^ 20) : Reads l ⟨m, v, outer⟩ (n * outer.val) := by
  have := hm.bounds.2.1
  have : m.val * ((count + 63) / 64) ≤ 8 * ((count + 63) / 64) := Nat.mul_le_mul_right _ this
  rw [cap_eq] at hc
  exact ⟨hm, ⟨h.words ▸ Nat.dvd_mul_right _ _, by rw [h.words]; omega⟩, hv, ho, Nat.mul_le_mul_right _ hn⟩

theorem bits_spec : JoinsBits := by
  intro W P s L d x u w a b e hP hd hl lw la lb
  have := umax W
  have lw : (asRead d 256).rows.val * d.outer.val ≤ w.val.length := lw
  have ok := hd.sizes.1
  have f := asRead_of hd
  obtain ⟨o1, o2⟩ := ok.sizes.1
  obtain ⟨i1, i2⟩ := ok.sizes.2.2.2
  obtain ⟨⟨r1, r2⟩, ⟨c1, c2⟩, c256⟩ := f.sizes
  obtain ⟨eo, ei, erc⟩ := f.same
  have io : d.inner.val * d.outer.val ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul i2 o2
  have ro : (asRead d 256).rows.val * d.outer.val ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul r2 o2
  have cl := ok.lanes
  rw [← hd.sizes.2.2] at cl
  unfold check.dots.bits
  rw [hd.dot]
  dsimp only
  refine spec_bind (checked_read W d 256#usize ok.sizes.2.2.1.2) ?_
  rintro ⟨_, own⟩ ⟨rfl, ho⟩
  have ho : ReadsOwn d 256 own := ho
  refine spec_bind (small_spec P.terms hP) fun E hE => ?_
  have em : E.m.val = deg P := hE.2.1
  have dm : Degree E.m.val := em ▸ hE.1
  have m1 := dm.bounds.1
  have m8 := dm.bounds.2.1
  have rm : (asRead d 256).rows.val * E.m.val ≤ 2 ^ 20 * 8 := Nat.mul_le_mul r2 m8
  rw [← em] at hd hl f
  simp only [show (256#usize).val = 256 from rfl]
  refine spec_bind (powers_spec E ⟨dm, rfl, em ▸ hE.2.2⟩) fun z hz => ?_
  refine spec_bind (factors_spec W w z E.m _ d.outer (by omega) m8 r2 o2 lw hz) fun fs ⟨lf, hf⟩ => ?_
  refine point_words f.left.1 fun v hv => ?_
  rw [ei]
  step as ⟨i, e0⟩
  step as ⟨i1', e1⟩
  have rd := reads_of dm hv f.left.1.1 f.views.1 ok.sizes.1 i2
  refine spec_bind (weighed_spec W v ⟨E.m, _, d.outer⟩ _ i fs.deref i1' a (e0 ▸ rd) r2 (by
    have : (d.outer.val - 1) * i1'.val + i1'.val = d.outer.val * i1'.val := by rw [← Nat.succ_mul]; congr 1; omega
    rw [deref_val, lf, ← e1]; dsimp only; omega) (by omega)) fun a' ha => ?_
  refine point_words f.right.1 fun v' hv' => ?_
  step as ⟨i2', e2⟩
  have rd' := reads_of dm hv' f.right.1.1 f.views.2 ok.sizes.1 i2
  refine spec_bind (packed_spec W v' ⟨E.m, _, d.outer⟩ _ i2' z b (e2 ▸ rd') c256 hz (by omega)) fun b' hb => ?_
  refine spec_bind (plain_bits_spec W E.m dm cl hl) fun p hp => ?_
  step as ⟨i3, _⟩
  step as ⟨i4, e4⟩
  have rp := reads_of dm hp cl ho.1 ok.sizes.1 r2
  refine spec_bind (packed_spec W p.deref ⟨E.m, own, d.outer⟩ _ i4 z _ (by rw [deref_val, e4]; exact rp) c256 hz (by simp)) fun rows hr => ?_
  have hr : elsK rows.val = (List.range i4.val).map fun n => ∑ c ∈ range (asRead d 256).cols.val,
    gen ^ c * sidePt p.val ⟨E.m, own, d.outer⟩ c n := by simpa [elsK] using hr
  have lr : rows.val.length = (asRead d 256).rows.val * d.outer.val := by simpa [elsK, e4] using congrArg List.length hr
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ w (by simp; omega)) fun k ⟨hk, lk⟩ => ?_
  have hk : k.val = w.val.take rows.val.length := by simpa [List.slice] using hk
  refine spec_bind (dotK_spec k _ (by rw [deref_val, hk, List.length_take]; omega)) fun o hout => ?_
  refine spec_bind (Bits.wipe_vec _ (fun _ => (spec_ok _).2 trivial) p) fun _ _ => ?_
  refine spec_bind (Bits.wipe_vecK rows) fun _ _ => (spec_ok _).2 ⟨?_, ?_, ?_⟩
  · rw [deref_val, hk, lr, hr, e4, elsK, List.map_take, over_dot] at hout
    refine hout.trans (sum_congr rfl fun r hr => sum_congr rfl fun o ho' => congrArg _ (sum_congr rfl fun c hc => congrArg _ ?_))
    have hr := mem_range.1 hr
    have ho' := mem_range.1 ho'
    have hc := mem_range.1 hc
    rw [sidePt_eq (s := ⟨E.m, own, d.outer⟩) hp (by show 0 < E.m.val; omega) o1 (hd.sizes.2.2 ▸ Nat.dvd_mul_left _ _)]
    dsimp only
    rw [(split_div ho').1, (split_div ho').2, ho.lane o1 (by simp [hd.sizes.2.2]) hr hc, getD_range_map, if_pos (ho.lt hd.sizes.2.2 hr hc ho')]
  · refine ha.trans (congrArg _ ?_)
    rw [joinedLeft, e0, show e.inner = d.inner from ei, show e.outer = d.outer from eo]
    refine List.map_congr_left fun n _ => ?_
    dsimp only
    rw [SeedEngine.Proof.Check.sum_blocks]
    refine sum_congr rfl fun r hr => ?_
    rw [← sidePt_eq (s := ⟨E.m, (asRead d 256).left, d.outer⟩) hv (by show 0 < E.m.val; omega) o1 f.left.2, sidePt, mul_sum]
    refine sum_congr rfl fun c hc => ?_
    have hc : c < E.m.val := mem_range.1 hc
    have lt := block_lt (show r < (asRead d 256).rows.val from mem_range.1 hr) hc
    have md := Nat.mod_lt n o1
    have := block_lt md lt
    rw [deref_val, e1, elsK_getD _ (by omega), hf _ md _ lt, (split_div hc).1, (split_div hc).2]
    ring
  · refine hb.trans (congrArg _ ?_)
    rw [joinedRight, e2, show e.inner = d.inner from ei, show e.outer = d.outer from eo]
    exact List.map_congr_left fun n _ => sum_congr rfl fun c _ => congrArg _
      (sidePt_eq (s := ⟨E.m, (asRead d 256).right, d.outer⟩) hv' (by show 0 < E.m.val; omega) o1 f.right.2 c n)

end Refine.SeedEngine.Batch.Check.Proof.Dots
