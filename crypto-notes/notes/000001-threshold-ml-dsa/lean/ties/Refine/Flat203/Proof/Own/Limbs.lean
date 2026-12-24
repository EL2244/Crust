import Refine.Flat203.Proof.Same.E
import Rust.FlatVerify203.Funs.TranscriptWhole
/-! # Elements from the words of a message -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_203

/-- The count of words of an element, as the code names it. -/
abbrev NW : Usize := 4#usize
theorem WORDS'_val : e.E.WORDS.val = nw := by unfold e.E.WORDS; exact WORDS_val
theorem ofWords_congr {u v : ℕ → Word} (h : ∀ l < nw, u l = v l) : ofWords u = ofWords v :=
  Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.1 hl)]
theorem wds_getD (w : List U64) {i : ℕ} (h : i < w.length) : (wds w).getD i 0 = wd w[i] := by simp [wds, h]
theorem toL_make (w : List U64) (f : ℕ → ℕ) (hf : ∀ l < nw, f l < w.length) (x0 x1 x2 x3 : U64)
    (h0 : x0 = w[f 0]'(hf 0 (by decide))) (h1 : x1 = w[f 1]'(hf 1 (by decide))) (h2 : x2 = w[f 2]'(hf 2 (by decide))) (h3 : x3 = w[f 3]'(hf 3 (by decide))) :
    toL (Array.make NW [x0, x1, x2, x3]) = ofWords fun l => (wds w).getD (f l) 0 := by
  refine ofWords_congr fun l hl => ?_
  rw [wds_getD w (hf l hl)]
  interval_cases l <;> simp [*]

theorem in_turn_spec (N : Usize) (w : Slice U64) (hw : w.length = nw * N.val) : transcript.whole.in_turn N w ⦃ r =>
    ∀ i < N.val, toL r.val[i]! = ofWords fun l => (wds w.val).getD (nw * i + l) 0 ⦄ := by
  have hW := WORDS'_val
  unfold transcript.whole.in_turn transcript.whole.in_turn_loop
  refine WP.spec_mono (Rust.fill_loop _ (fun i x => toL x = ofWords fun l => (wds w.val).getD (nw * i + l) 0) 0#usize N _
    (by simp) le_rfl ?_ ?_) fun r hr i hi => hr.1 i (by simp) hi
  · intro i it it' x _ hi e _ _
    simp only [transcript.whole.in_turn_loop.body, e, bind_tc_ok]
    simp only [Slice.length, nw] at hw hW
    step*
    exact ⟨_, toL_make w.val (fun l => nw * i.val + l) (fun l hl => by simp only [nw] at hl ⊢; omega) i3 i6 i9 i12
      (by simp only [*, nw]) (by simp only [*, nw]) (by simp only [*, nw]) (by simp only [*, nw]) , by rw [a_post]⟩
  · intro it it' x e
    simp only [transcript.whole.in_turn_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 rfl

theorem by_limbs_spec (w : Slice U64) (n : Usize) (hw : w.length = nw * n.val) : transcript.whole.by_limbs w n ⦃ r =>
    Pt IsL r.val n.val fun i => ofWords fun l => (wds w.val).getD (l * n.val + i) 0 ⦄ := by
  unfold transcript.whole.by_limbs transcript.whole.by_limbs_loop
  refine Rust.range_loop _ n.val (fun k (s : alloc.vec.Vec e.E) =>
    Pt IsL s.val k fun i => ofWords fun l => (wds w.val).getD (l * n.val + i) 0) _ _ _ rfl (by simp) Pt.nil ?_ ?_
  · intro i it it' s hi e hI
    have hl := hI.1
    simp only [transcript.whole.by_limbs_loop.body, e, bind_tc_ok]
    simp only [Slice.length, nw] at hw
    step*
    refine ⟨_, rfl, ?_⟩
    rw [out1_post]
    refine (hI.push (toL_make w.val (fun l => l * n.val + i.val) (fun l hl => by interval_cases l <;> omega) _ _ _ _ 
      (by simp only [*]) (by simp only [*]) (by simp only [*]) (by simp only [*]) )).congr fun j _ => ?_
    rw [Function.update_apply]
    split <;> simp [*]
  · intro it s e hI
    simp only [transcript.whole.by_limbs_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

end Refine.Flat203.Code
