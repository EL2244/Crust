import Refine.SeedEngine.Proof.Draw.ShortSums
import Refine.SeedEngine.Proof.Draw.ShortParts
import Refine.SeedEngine.Proof.Draw.Keep
import Refine.SeedEngine.Proof.Draw.Spread
/-! # The wires of a short region from its sums -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

theorem finish_spec (W : Words64) [Ext] [PrimeSums] {aes P k u rid streams} (C : Ready P k u rid streams)
    (N : WideCalls aes P k u rid streams) {r : ℕ} (hr : r < P.regions.val.length)
    (un : (region P r).unit = .Word ∨ (region P r).unit = .String ∨ (region P r).unit = .Prime)
    (hu : (region P r).stream = u) (h0 : 0 < (region P r).len.val) (hz0 : (region P r).unit = .String → (region P r).slot.val = 0)
    (wires : Slice Usize) (hw : nats wires.val = wiresOf P r) (sum : draw.short.Sums) {c}
    (ha : Summed aes k streams (region P r) k.sets.val.length c sum) {s x} (h : Stands P s x) :
    draw.short.finish P (region P r) wires sum s ⦃ s' => Stands P s' (drawnOn aes P k rid (· = r) x) ⦄ := by
  obtain ⟨slot, hc, -⟩ := C.ok.regions _ (region_mem hr)
  have big := umax W
  have hm := C.ok.deg_bounds
  rw [cap_eq] at hc
  unfold draw.short.finish
  step with small_spec _ C.ok.terms as ⟨e, he⟩
  have em : e.m.val = deg P := he.2.1
  rw [unit_eq, bind_tc_ok]
  rcases un with u' | u' | u'
  · rw [if_neg (by simp [u']), unit_eq, bind_tc_ok, if_pos (by simp [u'])]
    obtain ⟨l, p⟩ := ha.words u'
    step as ⟨i, hi⟩
    have : i.val * (region P r).len.val ≤ 9 * (region P r).len.val := Nat.mul_le_mul_right _ (by omega)
    step as ⟨i1, hi1⟩
    step with fromElem_spec as ⟨v, hv⟩
    step as ⟨z, hz⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
      alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
    have dk : degreeOf k.terms = deg P := by rw [C.terms]; rfl
    rw [dk] at l p
    have lz : z.val.slice.val = .replicate i1.val 0#u64 := by rw [hz]; exact hv
    refine spec_bind (join_spec W _ _ _ _ (by omega) h0 (by rw [lz, List.length_replicate, hi1, hi]) (by rw [deref_val, l, em])) ?_
    rintro run ⟨l1, p1⟩
    refine spec_bind (parts_spec W C.ok core.marker.CopyU64 core.default.DefaultU64 rfl rfl wires hw (.inl (.inl u')) e.m (by omega) sum.own
      (WordSum (deg P) (inFamily k (region P r)) (weightE k (region P r).slot.val)
        (fun i => longTape aes k.terms.long (keyAt streams i)) (2 * (region P r).start.val))) ?_
    rintro ps ⟨hl, hs⟩
    rw [lz, List.length_replicate, hi1, hi] at l1
    refine spec_bind (spread_spec W _ ps.slice 0#usize _ e.m _ 0#usize _ hs (by omega) (by simp; omega) (by simp [l1])
      (by rw [hi] at this; simp only [deref_val, vec_mk_val, l1]; omega) (by omega) le_rfl fun c hc _ t ht _ => ?_) ?_
    · have := p1 c hc t ht
      rw [lz, zero_get, bitsK_zero, zero_add, em] at this
      simp only [deref_val, vec_mk_val, WordSum]
      refine this.trans ((by_weight (S := inFamily k (region P r)) (e := weightE k (region P r).slot.val) (fun i hi => ?_)
        (fun i => bitsK (wordAt (longTape aes k.terms.long (keyAt streams i)) (2 * (region P r).start.val + t))) _ c fun a ha => ?_).trans (by simp))
      · exact dk ▸ (weightE_spec C.fit (C.terms ▸ slot) (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)).1
      · rw [deref_val, p a ha t ht, Finset.sum_filter]; rfl
    · rintro ⟨next, ps'⟩ hs'
      exact keep_words_spec W C hr hu u' _ _ ha.own hl (em ▸ hs') (by simp) h
  · rw [if_pos (by simp [u'])]
    obtain ⟨l, p⟩ := ha.strings u'
    step as ⟨i, hi⟩
    step with fromElem_spec as ⟨v, hv⟩
    step as ⟨z, hz⟩
    step with parts_spec W C.ok core.marker.CopyU32 core.default.DefaultU32 rfl rfl wires hw (.inl (.inr (.inl u'))) 1#usize (by simp) sum.own
      (StringSum (inFamily k (region P r)) (weightQ k (region P r).slot.val)
        (fun i => residueAt aes k.terms.long (keyAt streams i)) (4 * (region P r).start.val)) as ⟨ps, hl, hs⟩
    step as ⟨i1, hi1⟩
    step with finish_loop_spec as ⟨run, l1, p1⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
    refine spec_bind (spread_spec W _ ps.slice 0#usize _ 1#usize _ 0#usize _ hs (by omega) (by simp; omega) (by simp [l1, hi1])
      (by simp only [deref_val, l1]; omega) (by simp) le_rfl fun c hc o t ht _ => ?_) ?_
    · have hc : c ≤ 1 := hc
      have lt := Nat.mod_lt (sum.narrow.val.val[c * (region P r).len.val + t]!).val (show 0 < q by decide)
      have le := Nat.mul_le_mul_right (region P r).len.val hc
      rw [deref_val, StringSum, IsQ, res, p1 _ (by omega), ZMod.natCast_mod, hz0 u']
      refine ⟨lt, ?_⟩
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · simpa [upTo, inFamily] using (p t ht).1.1
      · simpa [upTo, inFamily] using ((p t ht).2 (o rfl)).1
    · rintro ⟨next, ps'⟩ hs'
      exact keep_residues_spec W C hr hu u' _ _ ha.own hl hs' (by simp) h
  · rw [if_neg (by simp [u']), unit_eq, bind_tc_ok, if_neg (by simp [u'])]
    exact N.finish r hr u' hu h0 wires sum c s x hw ha.own (ha.primes u') h

end Refine.SeedEngine.Batch.Proof.Draw
