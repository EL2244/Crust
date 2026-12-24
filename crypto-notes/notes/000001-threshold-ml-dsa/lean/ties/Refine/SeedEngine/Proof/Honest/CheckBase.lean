import Refine.SeedEngine.Statement.HonestCheck
import Refine.SeedEngine.Proof.Honest.Curve
import Refine.SeedEngine.Proof.Check.Levels
/-! # Lists and claims on polynomials -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
variable {R : Type} [CommRing R] {C : Checks R} {pt slot : ℕ → R} {S s d : ℕ}

/-! ## Lists -/
theorem on_nil : ListOn pt slot S s d (fun _ => []) [] := ⟨fun _ _ => rfl, fun _ => by simpa using OnCurve.zero ..⟩
theorem on_map {α : Type} (l : List α) {g : ℕ → α → R} {e : α → R} (h : ∀ a ∈ l, OnCurve pt (slot s) S d (g · a) (e a)) :
    ListOn pt slot S s d (fun j => l.map (g j)) (l.map e) := by
  refine ⟨fun _ _ => by simp, fun i => ?_⟩
  by_cases hi : i < l.length
  · simpa [List.getD_eq_getElem?_getD, hi] using h l[i] (List.getElem_mem hi)
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)] using OnCurve.zero ..
theorem on_append {y y' : ℕ → List R} {v v' : List R} (h : ListOn pt slot S s d y v) (h' : ListOn pt slot S s d y' v') :
    ListOn pt slot S s d (fun j => y j ++ y' j) (v ++ v') := by
  refine ⟨fun j hj => by simp [h.1 j hj, h'.1 j hj], fun i => ?_⟩
  by_cases hi : i < v.length
  · exact (h.2 i).congr (fun j hj => (List.getD_append _ _ _ _ (by rw [h.1 j hj]; exact hi)).symm) (List.getD_append _ _ _ _ hi).symm
  · exact (h'.2 (i - v.length)).congr (fun j hj => by rw [List.getD_append_right _ _ _ _ (by rw [h.1 j hj]; omega), h.1 j hj])
      (List.getD_append_right _ _ _ _ (by omega)).symm
theorem on_flatMap {α : Type} (l : List α) {g : ℕ → α → List R} {e : α → List R} (h : ∀ a ∈ l, ListOn pt slot S s d (g · a) (e a)) :
    ListOn pt slot S s d (fun j => l.flatMap (g j)) (l.flatMap e) := by
  induction l with
  | nil => exact on_nil
  | cons a l ih => exact on_append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
theorem on_congr {y y' : ℕ → List R} {v : List R} (h : ListOn pt slot S s d y v) (e : ∀ j ∈ members S, y j = y' j) : ListOn pt slot S s d y' v :=
  ⟨fun j hj => e j hj ▸ h.1 j hj, fun i => (h.2 i).congr (fun j hj => by rw [e j hj]) rfl⟩

/-! ## Claims -/
section Parts
variable {p : ℕ → Parts R} {v : Parts R} (h : PartsOn pt slot S s d p v)
include h
theorem on_sizes (b : ℕ) {j} (hj : j ∈ members S) :
    (p j).near C b = v.near C b ∧ (p j).far b = v.far b ∧ (p j).size C b = v.size C b := by
  simp [Parts.size, Parts.near, Parts.far, h.1.1 j hj, h.2.2.1.1 j hj]
theorem on_X (b k : ℕ) : OnCurve pt (slot s) S d (fun j => ((p j).laid C b).X () k) ((v.laid C b).X () k) := by
  refine OnCurve.congr (y := fun j => lay (v.near C b) (v.far b) (p j).xs (p j).xw k) ?_
    (fun j hj => by simp only [Parts.laid, (on_sizes (C := C) h b hj).1, (on_sizes (C := C) h b hj).2.1]) rfl
  simp only [Parts.laid, lay]
  split
  · exact h.1.2 _
  · exact h.2.2.1.2 _
theorem on_Y (b k : ℕ) : OnCurve pt (slot s) S d (fun j => ((p j).laid C b).Y () k) ((v.laid C b).Y () k) := by
  refine OnCurve.congr (y := fun j => lay (v.near C b) (v.far b) (p j).ys (p j).yw k) ?_
    (fun j hj => by simp only [Parts.laid, (on_sizes (C := C) h b hj).1, (on_sizes (C := C) h b hj).2.1]) rfl
  simp only [Parts.laid, lay]
  split
  · exact h.2.1.2 _
  · exact h.2.2.2.1.2 _
theorem on_foldX (b B : ℕ) (z : R) (k : ℕ) :
    OnCurve pt (slot s) S d (fun j => fold C.nodes b B (((p j).laid C b).X ()) z k) (fold C.nodes b B ((v.laid C b).X ()) z k) :=
  OnCurve.sum _ fun _ _ => (on_X h b _).mul_left _
theorem on_foldY (b B : ℕ) (z : R) (k : ℕ) :
    OnCurve pt (slot s) S d (fun j => fold C.nodes b B (((p j).laid C b).Y ()) z k) (fold C.nodes b B ((v.laid C b).Y ()) z k) :=
  OnCurve.sum _ fun _ _ => (on_Y h b _).mul_left _
theorem on_values (b : ℕ) : ListOn pt slot S s (2 * d) (fun j => (p j).values C b) (v.values C b) := by
  refine on_map _ fun m _ => ?_
  refine OnCurve.congr (y := fun j => ((p j).laid C b).part C.nodes b (v.size C b) (C.nodes m) ()) ?_
    (fun j hj => by rw [(on_sizes (C := C) h b hj).2.2]) rfl
  rw [two_mul]
  simp only [Triple.part, SeedEngine.inner]
  exact OnCurve.sum _ fun k _ => (on_foldX h b _ _ k).mul (on_foldY h b _ _ k)
theorem on_error : OnCurve pt (slot s) S (2 * d) (fun j => (p j).error C) (v.error C) := by
  refine OnCurve.congr (y := fun j => ((p j).laid C 1).error (v.size C 1)) ?_
    (fun j hj => by rw [Parts.error, (on_sizes (C := C) h 1 hj).2.2]) rfl
  simp only [Parts.error, Triple.error, univ_unique, sum_singleton]
  refine OnCurve.sub ?_ (h.2.2.2.2.mono (by omega))
  rw [two_mul]
  exact OnCurve.sum _ fun k _ => (on_X h ..).mul (on_Y h ..)
theorem on_bare (h0 : v.size C 1 = 0) : OnCurve pt (slot s) S d (fun j => (p j).error C) (v.error C) :=
  h.2.2.2.2.neg.congr (fun j hj => by simp [Parts.error, (on_sizes (C := C) h 1 hj).2.2, h0, Triple.error, SeedEngine.inner, Parts.laid])
    (by simp [Parts.error, h0, Triple.error, SeedEngine.inner, Parts.laid])
theorem on_next (b : ℕ) (apart : Bool) {kept : ℕ → List R} {e : List R}
    (hk : ∀ i, OnCurve pt (slot s) S d (fun j => (kept j).getD i 0) (e.getD i 0)) (z : R) :
    PartsOn pt slot S s d (fun j => (p j).next C b apart (kept j) z) (v.next C b apart e z) := by
  have a (j) (hj : j ∈ members S) := on_sizes (C := C) h b hj
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact on_congr (on_map _ fun k _ => on_foldX h b _ z k) fun j hj => by simp only [Parts.next, Triple.next, (a j hj).1, (a j hj).2.2]
  · exact on_congr (on_map _ fun k _ => on_foldY h b _ z k) fun j hj => by simp only [Parts.next, Triple.next, (a j hj).1, (a j hj).2.2]
  · exact on_congr (on_map _ fun k _ => on_foldX h b _ z k) fun j hj => by simp only [Parts.next, Triple.next, (a j hj).1, (a j hj).2.2]
  · exact on_congr (on_map _ fun k _ => on_foldY h b _ z k) fun j hj => by simp only [Parts.next, Triple.next, (a j hj).1, (a j hj).2.2]
  · simp only [Parts.next, Triple.next, if_true]
    exact (h.2.2.2.2.mul_left _).add ((OnCurve.sum _ fun m _ => (hk _).mul_left _).sub ((OnCurve.sum _ fun m _ => hk _).mul_left _))
end Parts

/-- True kept values keep the error zero. -/
theorem next_zero (hn : Nodes C.nodes) (p0 : 0 < C.pack) {v : Parts R} {b : ℕ} (h1 : 1 ≤ b) (h8 : b ≤ 8) (hd : C.pack ∣ v.xs.length)
    (h0 : v.error C = 0) (apart : Bool) (z : R) : (v.next C b apart (v.values C b) z).error C = 0 := by
  obtain ⟨e1, e2⟩ := layouts_holds R C v b p0 h1 hd
  rw [(e2 apart _ z).2, SeedEngine.Proof.Check.error_next_true hn h1 h8, e1, h0, mul_zero]
  intro m hm
  have := mem_Ico.1 hm
  rw [univ_unique, sum_singleton, Parts.values, List.range'_eq_map_range, List.map_map, getD_range_map, if_pos (by omega)]
  simp only [Function.comp]
  rw [show 1 + (m - 1) = m by omega]

/-! ## The two check rings -/
/-- What the proofs need of a check ring with its points. -/
structure Sited (C : Checks R) (pt slot : ℕ → R) (P : Plan) : Prop where
  pack : 0 < C.pack
  ne : C.small ≠ C.whole
  plain : PlainRing C.small ∧ PlainRing C.whole
  simple : Simple P
  nodes : Nodes C.nodes
  values : ∀ l, C.values (C.wrap l) = l
  reads : ∀ {ring c s S d y v}, Shares P ring c s S d y v → (C.lanes v).length ≤ c ∧ ∀ i,
    OnCurve pt (slot s) S d (fun j => (C.lanes (y j)).getD i 0) ((C.lanes v).getD i 0) ∧
    OnCurve pt (slot s) S d (fun j => (C.values (y j)).getD i 0) ((C.values v).getD i 0)
  wrap : ∀ {s S d y v}, ListOn pt slot S s d y v → Shares P C.whole v.length s S d (fun j => C.wrap (y j)) (C.wrap v)
theorem sitedK {P : Plan} (h : Simple P) : Sited checkK (pointE (deg P)) (slotE P.terms) P where
  pack := by decide
  ne := by simp [checkK]
  plain := ⟨.inl rfl, .inr (.inr (.inl rfl))⟩
  simple := h
  nodes := nodes_K
  values _ := rfl
  reads := fun {ring c s S d y v} h => ⟨by have := h.1; cases v <;> simp_all [Vec.Fills, checkK, Vec.ks], fun i => ⟨(h.2.2 i).1, (h.2.2 i).1⟩⟩
  wrap h := ⟨⟨rfl, .inl rfl⟩, fun j hj => ⟨h.1 j hj, .inl rfl⟩, fun i => ⟨h.2 i, OnCurve.zero .., OnCurve.zero ..⟩⟩
theorem getD_inF (l : List Fq) (i : ℕ) : (l.map inF).getD i 0 = toF (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [← toF_eq]
theorem sitedF {P : Plan} (h : Simple P) : Sited checkF pointF slotF P where
  pack := by decide
  ne := by simp [checkF]
  plain := ⟨.inr (.inl rfl), .inr (.inr (.inr rfl))⟩
  simple := h
  nodes := nodes_F
  values _ := rfl
  reads := fun {ring c s S d y v} h => ⟨by have := h.1; cases v <;> simp_all [Vec.Fills, checkF, Vec.qs], fun i =>
    ⟨((h.2.2 i).2.2.map toF).congr (fun _ _ => (getD_inF ..).symm) (getD_inF ..).symm, (h.2.2 i).2.1⟩⟩
  wrap h := ⟨⟨rfl, rfl⟩, fun j hj => ⟨h.1 j hj, rfl⟩, fun i => ⟨OnCurve.zero .., h.2 i, OnCurve.zero ..⟩⟩
/-- A claim holds in both rings if it follows from these laws. -/
theorem inEach {X : ∀ {R : Type} [CommRing R], Checks R → (ℕ → R) → (ℕ → R) → Plan → Folds → ℕ → Prop}
    (h : ∀ (R : Type) [CommRing R] (C : Checks R) pt slot P f S, Sited C pt slot P → FoldsOk C P f →
      (P.parties.folds = true → P.terms.slots.val = 1) → X C pt slot P f S) : InEach X := fun P hP c f hf S => by
  split
  · next r => exact h _ _ _ _ _ _ _ (sitedK hP.simple) (foldsK c hf r) c.1
  · next r => exact h _ _ _ _ _ _ _ (sitedF hP.simple) (foldsF c hf ((hP.rings_whole (List.mem_map_of_mem hf)).resolve_left r)) c.1

end Refine.SeedEngine.Batch.Check.Proof
