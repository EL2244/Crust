import Gyre.Async.Proof.Model.OutputList
import Gyre.Async.Statement.Model.Claims
import Gyre.Async.Statement.Plan.Use

set_option linter.unusedSectionVars false

namespace Gyre.Async.Plan

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem sum_binary {n : ℕ} {u : ℕ → A} (hu : ∀ y < n, ∀ y' < n, u y * u y' = if y = y' then u y else 0) {b : ℕ → A}
    (hb : ∀ y < n, b y * b y = b y) :
    (∑ y ∈ Finset.range n, b y * u y) * ∑ y ∈ Finset.range n, b y * u y = ∑ y ∈ Finset.range n, b y * u y := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy := Finset.mem_range.1 hy
  rw [Finset.sum_eq_single y (fun y' hy' hne => by
      rw [mul_mul_mul_comm, hu y hy y' (Finset.mem_range.1 hy'), if_neg hne.symm, mul_zero])
    (fun h => absurd (Finset.mem_range.2 hy) h), mul_mul_mul_comm, hb y hy, hu y hy y hy, if_pos rfl]

variable {c : Ctx K A P} {z : Sizes P A} {W : Ways K A} {base : Circ K A P} (h : Fits c z W base)
include h

theorem kept_square {s : Sid P A} {η : Shape} {x : Wire → A} {vals : List (Step × List A)} (hs : s.hd.kind ≠ .sign)
    (ha : Allowed s η) (hv : ∀ y ∈ vals, c.PreOn s η x y.1 y.2) {w : A × ℕ} (hw : w ∈ z.kept s vals) :
    w.1 = algebraMap K A
      (W.sc (onFirst x (wireAt (placeIn 1 η.eta (z.start1 s (z.tau s η) η.proved .bits + w.2)))) ^ 2) := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hw
  have hlt := kept_lt hn
  have e := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hw).1
  rw [List.getElem?_take_of_lt hlt, List.getElem?_drop, valsAt] at e
  cases hl : vals.lookup (.pre 0) with
  | none => simp [hl] at e
  | some xs =>
    obtain ⟨l1, l2, e1, -⟩ := List.lookup_eq_some_iff.1 hl
    cases hv (.pre 0, xs) (by simp [e1]) with
    | @pre _ vals' _ _ _ hx =>
      obtain ⟨hm, hq⟩ := h.squares s η vals' hs ha
      obtain ⟨p, hp, hsq⟩ := hq w.2 hlt
      have e2 := Output.padded_getD s.f (c.preVals s η vals' 0 x) ((if s.hd.kind = .keygen then z.slots else 0) + w.2)
      rw [← hx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at e2
      rw [hl, Option.getD_some] at e
      rw [e, Ctx.preVals, h.circ] at e2
      simpa [circ, hm, hp, hsq] using e2

theorem bitsOk : c.BitsOk := fun s η x vals _ hv hr j hj => by
  obtain ⟨ha, hm, -⟩ := allowed_of_runs h hr
  have hs : s.hd.kind ≠ .sign := fun e => by simp [mayRun, e] at hm
  simp only [mayRun, if_neg hs, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_or, bitsPass,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
  simp only [binaryOpenings, Ctx.newShare, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
  rintro _ ⟨k, hk, rfl⟩
  have hex : ∀ y < z.obits, ∃ w, (z.kept s vals)[z.bitNo s k j y]? = some w := fun y hy =>
    ⟨_, List.getElem?_eq_getElem (by have := bitNo_lt (z := z) hk hj hy; unfold Sizes.nbits at this; omega)⟩
  choose! w hw using hex
  have e : (c.newChunk s η vals x k j).2 = ∑ y ∈ Finset.range z.obits, algebraMap K A (W.slope (w y).1 *
      W.sc (onFirst x (wireAt (placeIn 1 η.eta (z.start1 s (z.tau s η) η.proved .bits + (w y).2)))) + W.half) *
        W.unit y := by
    simp only [Ctx.newChunk, h.circ, circ, bitsForm, Form.ev, LinearMap.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [hw y (Finset.mem_range.1 hy), Option.map_some, Option.getD_some, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.smulRight_apply, Algebra.smul_def, map_add, map_mul]
    ring
  rw [e]
  refine sum_binary h.apart fun y hy => ?_
  have hmem := List.mem_of_getElem? (hw y hy)
  have h1 := hm.2 _ hmem
  have h2 := congrArg (algebraMap K A) h.half
  have h3 := kept_square h hs ha hv hmem
  generalize W.slope (w y).1 = t at h1 ⊢
  generalize W.sc _ = a at h3 ⊢
  rw [h3] at h1
  simp only [Algebra.smul_def, map_add, map_mul, map_pow, map_one, mul_one, map_ofNat] at h1 h2 ⊢
  linear_combination h1 + (algebraMap K A t * algebraMap K A a + algebraMap K A W.half) * h2

end Gyre.Async.Plan
