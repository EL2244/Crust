import Refine.Nunatak.Proof.AdderPlanes
import Refine.Nunatak.Statement.Total
/-! # The planes of several items side by side (engine's join) -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar _root_.Nunatak nunatak
open nunatak.adder (Side Planes)

theorem join_loop0_spec (items : Slice Planes) (w : ℕ) (hw : ∀ P ∈ items.val, P.words.val = w)
    (hcap : items.val.length * w ≤ Usize.max) :
    nunatak.engine.join_loop0 ⟨0#usize, items.len⟩ items 0#usize ⦃ r => r.val = items.val.length * w ⦄ := by
  unfold nunatak.engine.join_loop0
  refine index_loop (fun y : Span × Usize => nunatak.engine.join_loop0.body items y.1 y.2) (fun i s => s.val = i * w) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi en hs
    have hi' : i.val < items.val.length := by simpa using hi
    simp only [nunatak.engine.join_loop0.body, en, bind_tc_ok]
    step as ⟨P, hP⟩
    have pw : P.words.val = w := hw P (by rw [hP]; exact List.getElem_mem hi')
    step as ⟨s', hs'⟩
    · rw [hs, pw]
      have : (i.val + 1) * w ≤ items.val.length * w := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · exact ⟨_, rfl, by rw [hs', hs, pw]; ring⟩
  · rintro it it' s en hs
    simp only [nunatak.engine.join_loop0.body, en, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, by simpa using hs⟩

theorem join_inner_spec (items : Slice Planes) (n w W : ℕ) (i : Usize) (p offset : Usize) (out : Planes) (Q : Planes)
    (hQ : items.val[i.val]? = some Q) (hit : Shaped Q n w) (ho : Shaped out n W) (hp : p.val < n)
    (hoff : offset.val + w ≤ W) (hW : W ≤ Usize.max) :
    nunatak.engine.join_loop1_loop0_loop0 ⟨0#usize, Q.words⟩ items out offset i p ⦃ out' =>
      Shaped out' n W ∧ ∀ p' w', w' < W → wd out' p' w' =
        if p' = p.val ∧ offset.val ≤ w' ∧ w' < offset.val + w then wd Q p.val (w' - offset.val)
        else wd out p' w' ⦄ := by
  unfold nunatak.engine.join_loop1_loop0_loop0
  have hw : Q.words.val = w := hit.1
  have hi : i.val < items.val.length := (List.getElem?_eq_some_iff.1 hQ).1
  refine index_loop (fun y : Span × Planes => nunatak.engine.join_loop1_loop0_loop0.body items offset i p y.1 y.2)
    (fun x o => Shaped o n W ∧ ∀ p' w', w' < W → wd o p' w' =
      if p' = p.val ∧ offset.val ≤ w' ∧ w' < offset.val + x then wd Q p.val (w' - offset.val)
      else wd out p' w') _ _ _ _ (by simp) ⟨ho, fun p' w' _ => by rw [if_neg (fun e => by simp at e; omega)]⟩ ?_ ?_
  · rintro x it it' o hx en ⟨so, ro⟩
    rw [hw] at hx
    simp only [nunatak.engine.join_loop1_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨P, hP⟩
    have hP' : P = Q := by
      have := (List.getElem?_eq_some_iff.1 hQ).2; rw [hP]; exact this
    subst hP'
    step with planes_get_spec hit p x hp hx as ⟨v, hv⟩
    step with planes_set_spec so p k v hp (by omega) as ⟨o', so', ro'⟩
    refine ⟨_, rfl, so', fun p' w' hw' => ?_⟩
    rw [ro' p' w' hw', ro p' w' hw', hk, hv]
    by_cases c : p' = p.val ∧ w' = offset.val + x.val
    · obtain ⟨rfl, rfl⟩ := c
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, by omega, by omega⟩]; simp
    · rw [if_neg c]
      by_cases d : p' = p.val ∧ offset.val ≤ w' ∧ w' < offset.val + x.val
      · rw [if_pos d, if_pos ⟨d.1, d.2.1, by omega⟩]
      · rw [if_neg d]
        have : ¬ (p' = p.val ∧ offset.val ≤ w' ∧ w' < offset.val + (x.val + 1)) := fun e => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 (show w' < offset.val + x.val + 1 by omega) with q | q
          · exact d ⟨e.1, e.2.1, q⟩
          · exact c ⟨e.1, q⟩
        rw [if_neg this]
  · rintro it it' o en h
    simp only [nunatak.engine.join_loop1_loop0_loop0.body, en, bind_tc_ok, WP.spec_ok]
    rw [hw] at h
    exact ⟨_, rfl, h⟩

theorem join_mid_spec (items : Slice Planes) (n w W : ℕ) (count i offset : Usize) (out : Planes) (Q : Planes)
    (hn : count.val = n) (hQ : items.val[i.val]? = some Q) (hit : Shaped Q n w) (ho : Shaped out n W)
    (hoff : offset.val + w ≤ W) (hW : W ≤ Usize.max) :
    nunatak.engine.join_loop1_loop0 ⟨0#usize, count⟩ items out offset i ⦃ out' =>
      Shaped out' n W ∧ ∀ p' w', w' < W → wd out' p' w' =
        if p' < n ∧ offset.val ≤ w' ∧ w' < offset.val + w then wd Q p' (w' - offset.val) else wd out p' w' ⦄ := by
  unfold nunatak.engine.join_loop1_loop0
  refine index_loop (fun y : Span × Planes => nunatak.engine.join_loop1_loop0.body items offset i y.1 y.2)
    (fun p o => Shaped o n W ∧ ∀ p' w', w' < W → wd o p' w' =
      if p' < p ∧ offset.val ≤ w' ∧ w' < offset.val + w then wd Q p' (w' - offset.val) else wd out p' w') _ _ _ _
    (by simp) ⟨ho, fun p' w' _ => by rw [if_neg (fun e => by simp at e)]⟩ ?_ ?_
  · rintro p it it' o hp en ⟨so, ro⟩
    rw [hn] at hp
    have hi : i.val < items.val.length := (List.getElem?_eq_some_iff.1 hQ).1
    simp only [nunatak.engine.join_loop1_loop0.body, en, bind_tc_ok]
    step as ⟨P, hP⟩
    have hP' : P = Q := by
      have := (List.getElem?_eq_some_iff.1 hQ).2; rw [hP]; exact this
    subst hP'
    step with join_inner_spec items n w W i p offset o P hQ hit so hp hoff hW as ⟨o', so', ro'⟩
    refine ⟨_, rfl, so', fun p' w' hw' => ?_⟩
    rw [ro' p' w' hw', ro p' w' hw']
    by_cases c : p' = p.val ∧ offset.val ≤ w' ∧ w' < offset.val + w
    · rw [if_pos c, if_pos ⟨by omega, c.2⟩, c.1]
    · rw [if_neg c]
      by_cases d : p' < p.val ∧ offset.val ≤ w' ∧ w' < offset.val + w
      · rw [if_pos d, if_pos ⟨by omega, d.2⟩]
      · rw [if_neg d, if_neg fun e => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 e.1 with q | q
          · exact d ⟨q, e.2⟩
          · exact c ⟨q, e.2⟩]
  · rintro it it' o en h
    simp only [nunatak.engine.join_loop1_loop0.body, en, bind_tc_ok, WP.spec_ok]
    rw [hn] at h
    exact ⟨_, rfl, h⟩
theorem join_outer_spec (items : Slice Planes) (n w : ℕ) (count : Usize) (out : Planes) (hn : count.val = n)
    (hit : ∀ Q ∈ items.val, Shaped Q n w) (ho : Shaped out n (items.val.length * w))
    (hW : items.val.length * w ≤ Usize.max) :
    nunatak.engine.join_loop1 ⟨0#usize, items.len⟩ items count out 0#usize ⦃ out' =>
      Shaped out' n (items.val.length * w) ∧ ∀ j < items.val.length, ∀ Q, items.val[j]? = some Q →
        ∀ p < n, ∀ x < w, wd out' p (j * w + x) = wd Q p x ⦄ := by
  unfold nunatak.engine.join_loop1
  refine index_loop (fun y : Span × Planes × Usize => nunatak.engine.join_loop1.body items count y.1 y.2.1 y.2.2)
    (fun i y => y.2.val = i * w ∧ Shaped y.1 n (items.val.length * w) ∧ ∀ j < i, ∀ Q, items.val[j]? = some Q →
      ∀ p < n, ∀ x < w, wd y.1 p (j * w + x) = wd Q p x) _ _ _ _ (by simp) ⟨by simp, ho, fun j hj => by simp at hj⟩ ?_ ?_
  · rintro i it it' ⟨o, off⟩ hi en ⟨hoff, so, ro⟩
    have hi' : i.val < items.val.length := by simpa using hi
    obtain ⟨Q, hQ⟩ : ∃ Q, items.val[i.val]? = some Q := ⟨_, List.getElem?_eq_getElem hi'⟩
    have sQ := hit Q (List.mem_of_getElem? hQ)
    have hle : off.val + w ≤ items.val.length * w := by
      rw [hoff]; have := Nat.mul_le_mul_right w (show i.val + 1 ≤ items.val.length by omega); nlinarith
    simp only [nunatak.engine.join_loop1.body, en, bind_tc_ok]
    step with join_mid_spec items n w (items.val.length * w) count i off o Q hn hQ sQ so hle hW as ⟨o', so', ro'⟩
    step as ⟨P, hP⟩
    have hP' : P = Q := by have := (List.getElem?_eq_some_iff.1 hQ).2; rw [hP]; exact this
    subst hP'
    step as ⟨off', hoff'⟩
    refine ⟨_, rfl, by rw [hoff', hoff, sQ.1]; ring, so', fun j hj Q' hQ' p hp x hx => ?_⟩
    have lt : j * w + x < items.val.length * w := by
      have := Nat.mul_le_mul_right w (show j + 1 ≤ items.val.length by omega); nlinarith
    rw [ro' p _ lt]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with q | rfl
    · rw [if_neg fun e => by rw [hoff] at e; nlinarith [e.2.1, e.2.2]]
      exact ro j q Q' hQ' p hp x hx
    · obtain rfl : P = Q' := Option.some.inj (hQ.symm.trans hQ')
      rw [if_pos ⟨hp, by rw [hoff]; omega, by rw [hoff]; omega⟩, hoff, Nat.add_sub_cancel_left]
  · rintro it it' ⟨o, off⟩ en ⟨-, so, ro⟩
    simp only [nunatak.engine.join_loop1.body, en, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl, so, fun j hj => ro j (by simpa using hj)⟩
/-- **join** puts the planes of the items side by side: word x of item j stands at word j w + x of each plane. -/
theorem join_spec (items : Slice Planes) (n w : ℕ) (hl : 0 < items.val.length) (hw : 0 < w) (hn0 : 0 < n)
    (hit : ∀ Q ∈ items.val, Shaped Q n w) (hW : n * (items.val.length * w) ≤ Usize.max) :
    nunatak.engine.join items ⦃ out =>
      Shaped out n (items.val.length * w) ∧ ∀ j < items.val.length, ∀ Q, items.val[j]? = some Q →
        ∀ p < n, ∀ x < w, wd out p (j * w + x) = wd Q p x ⦄ := by
  have hW' : items.val.length * w ≤ Usize.max := le_trans (Nat.le_mul_of_pos_left _ hn0) hW
  unfold nunatak.engine.join
  obtain ⟨Q0, hQ0⟩ : ∃ Q, items.val[0]? = some Q := ⟨_, List.getElem?_eq_getElem hl⟩
  have s0 := hit Q0 (List.mem_of_getElem? hQ0)
  step as ⟨P, hP⟩
  have hP' : P = Q0 := by have := (List.getElem?_eq_some_iff.1 hQ0).2; rw [hP]; simpa using this
  subst hP'
  have count_spec : nunatak.adder.Planes.count P ⦃ c => c.val = n ⦄ := by
    unfold nunatak.adder.Planes.count
    step as ⟨c, hc⟩
    rw [hc]
    show P.data.val.length / P.words.val = n
    rw [s0.2, s0.1, Nat.mul_div_cancel _ hw]
  step with count_spec as ⟨cnt, hcnt⟩
  step with join_loop0_spec items w (fun Q hQ => (hit Q hQ).1) hW' as ⟨W, hW2⟩
  step with planes_zero_spec cnt W (by rw [hcnt, hW2]; exact hW) as ⟨o, so, zo⟩
  rw [hcnt, hW2] at so
  exact join_outer_spec items n w cnt o hcnt hit so hW'

end Refine.Nunatak
