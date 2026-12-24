import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.MovedBase
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

def movedWideAt (w : List I128) (j : ℕ) : ℤ := (w.getD j 0#i128).val
def WideOk (w : List I128) : Prop := ∀ a ∈ w, (Moulin.P : ℤ) - 2 ^ 62 ≤ a.val ∧ a.val < 2 ^ 62

theorem movedWideAt_getElem (w : List I128) {j : ℕ} (h : j < w.length) : movedWideAt w j = (w[j]).val := by
  simp [movedWideAt, List.getD_eq_getElem?_getD, h]

theorem wide_lo_p {a : I128} (h : (Moulin.P : ℤ) - 2 ^ 62 ≤ a.val) : -((2 ^ 62 - Moulin.P : ℕ) : ℤ) ≤ a.val := by
  have : Moulin.P ≤ 2 ^ 62 := by norm_num [Moulin.P]
  have e : ((2 ^ 62 - Moulin.P : ℕ) : ℤ) = 2 ^ 62 - Moulin.P := by rw [Nat.cast_sub this]; push_cast
  rw [e]; linarith
theorem wide_lo_q {a : I128} (h : (Moulin.P : ℤ) - 2 ^ 62 ≤ a.val) : -((2 ^ 62 - Common.q : ℕ) : ℤ) ≤ a.val := by
  have : Common.q ≤ 2 ^ 62 := by norm_num [Common.q]
  have hq : (Common.q : ℤ) ≤ Moulin.P := by norm_num [Common.q, Moulin.P]
  have e : ((2 ^ 62 - Common.q : ℕ) : ℤ) = 2 ^ 62 - Common.q := by rw [Nat.cast_sub this]; push_cast
  rw [e]; linarith

theorem hidden_loop0_spec (s1 : Slice field.Fp) (wide : Slice I128) (p : field.Fp) (x : alloc.vec.Vec field.Fp)
    (hp : FpOk p) (hs : ∀ a ∈ s1.val, FpOk a) (hl : s1.val.length ≤ wide.val.length) (hw : WideOk wide.val)
    (hx : x.val.length = 0) :
    moved.hidden_entry_loop0 ⟨0#usize, Slice.len s1⟩ s1 wide p x ⦃ r => r.val.length = s1.val.length ∧
      (∀ a ∈ r.val, FpOk a) ∧ ∀ j < s1.val.length,
        valAt fpOf r.val j = fpOf p * valAt fpOf s1.val j - (movedWideAt wide.val j : Fp) ⦄ := by
  unfold moved.hidden_entry_loop0
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fp) => s.val.length = k ∧ (∀ a ∈ s.val, FpOk a) ∧
    ∀ j < k, valAt fpOf s.val j = fpOf p * valAt fpOf s1.val j - (movedWideAt wide.val j : Fp)) _ _ _ _ (by simp)
    ⟨by simpa using hx, fun a ha => by simp [List.length_eq_zero_iff.1 hx] at ha, by simp⟩ ?_ ?_
  · intro i it it' s hi e ⟨h1, h2, h3⟩
    have hi' : i.val < s1.val.length := by simpa using hi
    unfold moved.hidden_entry_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨f, hf⟩
    have gf : FpOk f := hf ▸ hs _ (List.getElem_mem _)
    step with fp_mul_spec p f hp gf as ⟨f1, g1, v1⟩
    step as ⟨w, hwv⟩
    have hwr := hw w (hwv ▸ List.getElem_mem _)
    step with of_wide_spec fpLaws w (by norm_num [Moulin.P]) (by norm_num [Moulin.P]) (wide_lo_p hwr.1) hwr.2 as ⟨f2, g2, v2⟩
    step with fp_sub_spec f1 f2 g1 g2 as ⟨f3, g3, v3⟩
    step with svec_push_spec _ s f3 (by scalar_tac) as ⟨s', hs'⟩
    refine ⟨s', rfl, by simp [hs', h1], fun a ha => ?_, fun j hj => ?_⟩
    · rw [hs'] at ha
      rcases List.mem_append.1 ha with g | g
      · exact h2 a g
      · rw [List.mem_singleton.1 g]; exact g3
    · rw [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [valAt_append_lt _ _ (by omega)]; exact h3 j hj
      · rw [valAt_concat _ _ h1, v3, v1, hf, valAt_getElem _ _ hi', movedWideAt_getElem _ (by omega), ← hwv]
        simp only [fpLaws_val] at v2
        rw [v2]
  · intro it it' s e h
    unfold moved.hidden_entry_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem hidden_loop1_spec (s1 mb : Slice field.Fp) (wide : Slice I128) (p : field.Fp) (x : alloc.vec.Vec field.Fp)
    (b : Usize) (hp : FpOk p) (hm : ∀ a ∈ mb.val, FpOk a) (hb1 : s1.val.length ≤ b.val) (hb2 : b.val ≤ wide.val.length)
    (hb3 : b.val - s1.val.length ≤ mb.val.length) (hw : WideOk wide.val) (hx : x.val.length = s1.val.length)
    (gx : ∀ a ∈ x.val, FpOk a) :
    moved.hidden_entry_loop1 ⟨Slice.len s1, b⟩ s1 mb wide p x ⦃ r => r.val.length = b.val ∧ (∀ a ∈ r.val, FpOk a) ∧
      (∀ j < s1.val.length, valAt fpOf r.val j = valAt fpOf x.val j) ∧ ∀ j, s1.val.length ≤ j → j < b.val →
        valAt fpOf r.val j = fpOf p * valAt fpOf mb.val (j - s1.val.length) - (movedWideAt wide.val j : Fp) ⦄ := by
  unfold moved.hidden_entry_loop1
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fp) => s1.val.length ≤ k ∧ s.val.length = k ∧
    (∀ a ∈ s.val, FpOk a) ∧ (∀ j < s1.val.length, valAt fpOf s.val j = valAt fpOf x.val j) ∧ ∀ j, s1.val.length ≤ j →
      j < k → valAt fpOf s.val j = fpOf p * valAt fpOf mb.val (j - s1.val.length) - (movedWideAt wide.val j : Fp)) _ _ _ _
    (by simpa using hb1) ⟨by simp, by simpa using hx, gx, fun _ _ => rfl, fun j h1 h2 => by simp at h2; omega⟩ ?_ ?_
  · intro i it it' s hi e ⟨hi0, h1, h2, h3, h4⟩
    unfold moved.hidden_entry_loop1.body
    simp only [e, bind_tc_ok]
    step as ⟨i2, hi2⟩
    step as ⟨f, hf⟩
    have gf : FpOk f := hf ▸ hm _ (List.getElem_mem _)
    step with fp_mul_spec p f hp gf as ⟨f1, g1, v1⟩
    step as ⟨w, hwv⟩
    have hwr := hw w (hwv ▸ List.getElem_mem _)
    step with of_wide_spec fpLaws w (by norm_num [Moulin.P]) (by norm_num [Moulin.P]) (wide_lo_p hwr.1) hwr.2 as ⟨f2, g2, v2⟩
    step with fp_sub_spec f1 f2 g1 g2 as ⟨f3, g3, v3⟩
    step with svec_push_spec _ s f3 (by scalar_tac) as ⟨s', hs'⟩
    refine ⟨s', rfl, by omega, by simp [hs', h1], fun a ha => ?_, fun j hj => ?_, fun j j1 j2 => ?_⟩
    · rw [hs'] at ha
      rcases List.mem_append.1 ha with g | g
      · exact h2 a g
      · rw [List.mem_singleton.1 g]; exact g3
    · rw [hs', valAt_append_lt _ _ (by omega)]; exact h3 j hj
    · rw [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 j2 with j2 | rfl
      · rw [valAt_append_lt _ _ (by omega)]; exact h4 j j1 j2
      · simp only [fpLaws_val] at v2
        rw [valAt_concat _ _ h1, v3, v1, hf, v2, hwv, valAt_getElem _ _ (by scalar_tac), movedWideAt_getElem _ (by scalar_tac)]
        congr 3
        scalar_tac
  · intro it it' s e h
    unfold moved.hidden_entry_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩

theorem hidden_loop2_spec (mq : Slice field.Fq) (wide : Slice I128) (q : field.Fq) (y : alloc.vec.Vec field.Fq) (b : Usize)
    (hq : FqOk q) (hm : ∀ a ∈ mq.val, FqOk a) (hb1 : b.val ≤ mq.val.length) (hb2 : b.val ≤ wide.val.length)
    (hw : WideOk wide.val) (hy : y.val.length = 0) :
    moved.hidden_entry_loop2 ⟨0#usize, b⟩ mq wide q y ⦃ r => r.val.length = b.val ∧ (∀ a ∈ r.val, FqOk a) ∧
      ∀ j < b.val, valAt fqOf r.val j = (movedWideAt wide.val j : Fq) - fqOf q * valAt fqOf mq.val j ⦄ := by
  unfold moved.hidden_entry_loop2
  refine Turns.span_loop _ (fun k (s : alloc.vec.Vec field.Fq) => s.val.length = k ∧ (∀ a ∈ s.val, FqOk a) ∧
    ∀ j < k, valAt fqOf s.val j = (movedWideAt wide.val j : Fq) - fqOf q * valAt fqOf mq.val j) _ _ _ _ (by simp)
    ⟨by simpa using hy, fun a ha => by simp [List.length_eq_zero_iff.1 hy] at ha, by simp⟩ ?_ ?_
  · intro i it it' s hi e ⟨h1, h2, h3⟩
    unfold moved.hidden_entry_loop2.body
    simp only [e, bind_tc_ok]
    step as ⟨w, hwv⟩
    have hwr := hw w (hwv ▸ List.getElem_mem _)
    step with of_wide_spec fqLaws w (by norm_num [Common.q]) (by norm_num [Common.q]) (wide_lo_q hwr.1) hwr.2
      as ⟨f, gf, vf⟩
    step as ⟨f1, hf1⟩
    have g1 : FqOk f1 := hf1 ▸ hm _ (List.getElem_mem _)
    step with fq_mul_spec q f1 hq g1 as ⟨f2, g2, v2⟩
    step with fq_sub_spec f f2 gf g2 as ⟨f3, g3, v3⟩
    step with svec_push_spec _ s f3 (by scalar_tac) as ⟨s', hs'⟩
    refine ⟨s', rfl, by simp [hs', h1], fun a ha => ?_, fun j hj => ?_⟩
    · rw [hs'] at ha
      rcases List.mem_append.1 ha with g | g
      · exact h2 a g
      · rw [List.mem_singleton.1 g]; exact g3
    · rw [hs']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [valAt_append_lt _ _ (by omega)]; exact h3 j hj
      · simp only [fqLaws_val] at vf
        rw [valAt_concat _ _ h1, v3, v2, vf, hf1, hwv, valAt_getElem _ _ (by scalar_tac), movedWideAt_getElem _ (by scalar_tac)]
  · intro it it' s e h
    unfold moved.hidden_entry_loop2.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.MoulinMajorityFull
