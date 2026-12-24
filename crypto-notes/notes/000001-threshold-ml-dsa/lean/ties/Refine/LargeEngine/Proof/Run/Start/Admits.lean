import Refine.LargeEngine.Proof.Run.Start.Fits
/-! The tests of the caller's vectors and of the request. -/
noncomputable section
namespace Refine.LargeEngine.Start
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Calls Proof
set_option linter.unusedSimpArgs false

/-! ## The numbers under k that pass a test -/
section
variable {p : ℕ → Bool} {k n : ℕ}
theorem filter_yes (h : p k = true) : (List.range (k + 1)).filter p = (List.range k).filter p ++ [k] := by simp [List.range_succ, List.filter_append, h]
theorem filter_no (h : p k = false) : (List.range (k + 1)).filter p = (List.range k).filter p := by simp [List.range_succ, List.filter_append, h]
theorem filter_prefix (h : k ≤ n) : (List.range k).filter p <+: (List.range n).filter p :=
  List.IsPrefix.filter _ (by simpa [List.take_range, h] using List.take_prefix k (List.range n))
theorem filter_split (h : k < n) (hp : p k = true) : ∃ t, (List.range n).filter p = (List.range k).filter p ++ k :: t := by
  obtain ⟨t, e⟩ := filter_prefix (p := p) (show k + 1 ≤ n from h)
  exact ⟨t, by rw [← e, filter_yes hp]; simp⟩
theorem filter_idx (h : k < n) (hp : p k = true) : ((List.range n).filter p).idxOf k = ((List.range k).filter p).length := by
  obtain ⟨t, e⟩ := filter_split h hp
  simp [e, List.idxOf_append]
theorem filter_lt (h : k < n) (hp : p k = true) : ((List.range k).filter p).length < ((List.range n).filter p).length := by
  obtain ⟨t, e⟩ := filter_split h hp
  simp [e]
theorem filter_at (h : k < n) (hp : p k = true) : ((List.range n).filter p)[((List.range k).filter p).length]'(filter_lt h hp) = k := by
  obtain ⟨t, e⟩ := filter_split h hp
  simp [e]
theorem filter_le (p : ℕ → Bool) (k : ℕ) : ((List.range k).filter p).length ≤ k := (List.length_filter_le ..).trans (by simp)
end
theorem forall₂_next {α β : Type} {R : α → β → Prop} (a : α) : ∀ (l : List α) (x : List β),
    List.Forall₂ R (l ++ [a]) (x.take (l.length + 1)) ↔ List.Forall₂ R l (x.take l.length) ∧ ∃ d ∈ x[l.length]?, R a d
  | [], [] => by simp
  | [], d :: x => by simp
  | b :: l, [] => by simp
  | b :: l, d :: x => by simp [forall₂_next a l x, and_assoc]
theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {x y} (k : R x y) :
    List.Forall₂ R (a ++ [x]) (b ++ [y]) := List.rel_append h (.cons k .nil)

/-! ## Given and chosen vectors -/
def isGiven (P : Plan) (i : ℕ) : Bool := (nodeAt P i).op = .Given
def isChosen (P : Plan) (i : ℕ) : Bool := ∃ run, (nodeAt P i).op = .Chosen run
theorem givenAt_eq (P : Plan) : givenAt P = (List.range P.nodes.val.length).filter (isGiven P) := rfl
theorem chosenAt_eq (P : Plan) : chosenAt P = (List.range P.nodes.val.length).filter (isChosen P) := rfl
theorem node_idx {P : Plan} {i : Usize} (h : i.val < P.nodes.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Node) P.nodes i = ok (nodeAt P i.val) := by
  rw [Build.idx _ _ h, Build.nodeAt_lt h]
/-- The planes of values of a chosen vector. -/
def valuesOf (P : Plan) (n : Node) : ℕ := if n.shape = .Equal then 1 else P.terms.slots.val * lanes n.ring
def FitsGiven (P : Plan) (i : ℕ) (d : base.Data) : Prop := Fits d (nodeAt P i).ring (coords (nodeAt P i).ring) (nodeAt P i).count.val
def FitsChosen (P : Plan) (i : ℕ) (d : base.Data) : Prop := Fits d (nodeAt P i).ring (valuesOf P (nodeAt P i)) (nodeAt P i).count.val
/-- The caller's data have readings in the sizes of the plan. -/
def Admitted (P : Plan) (given chosen : List base.Data) : Prop :=
  List.Forall₂ (FitsGiven P) (givenAt P) given ∧ List.Forall₂ (FitsChosen P) (chosenAt P) chosen
theorem fits_read {ι : Type} {ρ : ι → Ring} {a b : ι → ℕ} {l : List ι} {d : List base.Data} {v : List Vector} (h : AreData d v) :
    List.Forall₂ (fun i x => Fits x (ρ i) (a i) (b i)) l d ↔ List.Forall₂ (fun i x => Sized x (ρ i) (a i) (b i)) l v := by
  induction h generalizing l with
  | nil => simp
  | cons h _ ih => cases l <;> simp [h.fits, ih]
theorem admitted_iff {P : Plan} {given chosen : List base.Data} {G C : List Vector} (hg : AreData given G) (hc : AreData chosen C) :
    Admitted P given chosen ↔ Supplies P G C := and_congr (fits_read hg) (fits_read hc)
theorem fits_some {ι : Type} {ρ : ι → Ring} {a b : ι → ℕ} {l : List ι} {d : List base.Data}
    (h : List.Forall₂ (fun i x => Fits x (ρ i) (a i) (b i)) l d) : ∃ v, AreData d v := by
  induction h with
  | nil => exact ⟨_, .nil⟩
  | cons h _ ih => exact h.elim fun _ h => ih.elim fun _ k => ⟨_, .cons h.1 k⟩
theorem Admitted.read {P : Plan} {given chosen : List base.Data} (h : Admitted P given chosen) : ∃ G C, AreData given G ∧ AreData chosen C :=
  (fits_some h.1).elim fun G a => (fits_some h.2).elim fun C b => ⟨G, C, a, b⟩

variable [Fact Words64]
theorem planes_of_values (P : Plan) (h : Valid P.terms) (n : Node) :
    run.values P.terms n ⦃ r => r.val = valuesOf P n ∧ r.val < 2 ^ 16 ⦄ := by
  have := h.small
  simp only [run.values, Build.shapeEq, bind_tc_ok, valuesOf, decide_eq_true_eq]
  split
  · simp
  · refine spec_mono (Calls.Terms.values_spec _ _ h) fun r e => ⟨e, ?_⟩
    rw [e]; cases n.ring <;> simp only [lanes] <;> omega

theorem admits_spec (P : Plan) (hP : Formed P) (given chosen : Slice base.Data) :
    run.admits P given chosen ⦃ b => (b = true ↔ Admitted P given.val chosen.val) ⦄ := by
  have um := Calls.wide
  have := hP.mass
  have := Build.nodes_le P
  have key : run.admits_loop ⟨0#usize, P.nodes.len⟩ P.terms P.nodes given chosen 0#usize 0#usize true ⦃ a b good =>
      a.val = (givenAt P).length ∧ b.val = (chosenAt P).length ∧ (good = true ↔ List.Forall₂ (FitsGiven P) (givenAt P) (given.val.take a.val) ∧
        List.Forall₂ (FitsChosen P) (chosenAt P) (chosen.val.take b.val)) ⦄ := by
    unfold run.admits_loop
    refine index_loop _ (fun k (s : Usize × Usize × Bool) => s.1.val = ((List.range k).filter (isGiven P)).length ∧
      s.2.1.val = ((List.range k).filter (isChosen P)).length ∧ (s.2.2 = true ↔
        List.Forall₂ (FitsGiven P) ((List.range k).filter (isGiven P)) (given.val.take s.1.val) ∧
        List.Forall₂ (FitsChosen P) ((List.range k).filter (isChosen P)) (chosen.val.take s.2.1.val))) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨a, b, good⟩ hi e ⟨h1, h2, h3⟩
      have hi' : i.val < P.nodes.val.length := by simpa using hi
      have ok := hP.nodes _ hi'
      have := Build.count_le P i.val
      have := filter_le (isGiven P) i.val
      have := filter_le (isChosen P) i.val
      dsimp only at h1 h2 h3
      simp only [run.admits_loop.body, e, bind_tc_ok, uncurry_apply_pair, node_idx hi']
      cases eo : (nodeAt P i.val).op <;> simp only [NodeOk, eo] at ok <;> dsimp only
      case Given =>
        step as ⟨w, ew⟩
        step with fits_at_spec given a _ w (nodeAt P i.val).count ok.2.2.2.2.1 (by rw [ew]; cases (nodeAt P i.val).ring <;> simp [coords]) (by omega) as ⟨f, hf⟩
        step as ⟨a', ea⟩
        refine ⟨_, rfl, ?_⟩
        rw [filter_yes (p := isGiven P) (by simp [isGiven, eo]), filter_no (p := isChosen P) (by simp [isChosen, eo])]
        refine ⟨by simp [ea, h1], h2, ?_⟩
        simp only [ea, Bool.and_eq_true, h3, hf, h1, forall₂_next, ew, FitsGiven]
        tauto
      case Chosen =>
        step with planes_of_values P hP.terms as ⟨w, ew, lw⟩
        step with fits_at_spec chosen b _ w (nodeAt P i.val).count ok.2.2.2.2.1 lw (by omega) as ⟨f, hf⟩
        step as ⟨b', eb⟩
        refine ⟨_, rfl, ?_⟩
        rw [filter_yes (p := isChosen P) (by simp [isChosen, eo]), filter_no (p := isGiven P) (by simp [isGiven, eo])]
        refine ⟨h1, by simp [eb, h2], ?_⟩
        simp only [eb, Bool.and_eq_true, h3, hf, h2, forall₂_next, ew, FitsChosen]
        tauto
      all_goals
        simp only [spec_ok]
        refine ⟨_, rfl, ?_⟩
        rw [filter_no (p := isChosen P) (by simp [isChosen, eo]), filter_no (p := isGiven P) (by simp [isGiven, eo])]
        exact ⟨h1, h2, h3⟩
    · rintro it it' ⟨a, b, good⟩ e h
      simp only [run.admits_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [givenAt_eq, chosenAt_eq] using h⟩
  unfold run.admits
  step with key as ⟨a, b, good, h1, h2, h3⟩
  have back : Admitted P given.val chosen.val → good = true ∧ a = given.len ∧ b = chosen.len := fun h => by
    have l1 := h.1.length_eq
    have l2 := h.2.length_eq
    exact ⟨h3.2 (by rw [h1, h2, l1, l2, List.take_length, List.take_length]; exact h), by scalar_tac, by scalar_tac⟩
  split
  · split
    · simp only [spec_ok, decide_eq_true_eq]
      refine ⟨fun e => ?_, fun h => (back h).2.2⟩
      have := h3.1 ‹_›
      rwa [show a.val = given.val.length by scalar_tac, show b.val = chosen.val.length by scalar_tac, List.take_length, List.take_length] at this
    · simpa using fun h => ‹¬ _› (back h).2.1
  · simpa using fun h => ‹¬ _› (back h).1

theorem names_spec (k : Keys) (t : Terms) (q : Request) (s : Salt) (hk : Fit k) : run.names k t q s ⦃ b => (b = true ↔ Names k t q s) ⦄ := by
  obtain ⟨r, e, hr⟩ := spec_imp_exists (Calls.Terms.eq_spec k.terms t)
  have hm := hk.me
  unfold run.names Names
  have named : (if decide (q.kid = s.kid) = true then if decide (q.setup = s.setup) = true then ok (k, decide (q.setup = k.«name»))
      else ok (k, false) else ok (k, false)) = ok (k, decide (q.kid = s.kid ∧ q.setup = s.setup ∧ q.setup = k.«name»)) := by
    by_cases a : q.kid = s.kid <;> by_cases b : q.setup = s.setup <;> simp [a, b]
  simp only [array_eq, bind_tc_ok]
  rw [named]
  simp only [bind_tc_ok, uncurry_apply_pair, e, hr, decide_eq_true_eq]
  split_ifs with a b c
  · have hl : q.salts.val.length = t.n.val := by scalar_tac
    have hi : k.me.val < q.salts.val.length := by rw [hl, ← a]; exact hm
    simp [Build.idx _ _ hi, a, b.1, ← b.2.1, ← b.2.2, hl, List.getElem?_eq_getElem hi]
  · have hl : q.salts.val.length ≠ t.n.val := by scalar_tac
    simp [hl]
  · simp only [spec_ok, Bool.false_eq_true, false_iff]; tauto
  · simp [a]

end Refine.LargeEngine.Start
