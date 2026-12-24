import GyreHelped.Engine.Proof.Circuit.Rounds
/-! # The circuit in the clear

Run in the clear on lanes, each round of the chain answers its shows by their values. This file gives the answers as a
function of the tape (`clearAns`), the openings and the result of the run through them (`opened_prepareBy`, `run_prepareBy`), and
a test for a set of answers to be the run's (`clearAns_eq`): each round's answers are the values of its shows along them. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace)

section Run
variable {κ : ℕ}
/-- The answers of a round in the clear: the value of each named show, and 0 for a name outside the round. -/
def ansOf {P : Type} [DecidableEq P] (l : List P) (sh : P → Show (Fin κ → Fq)) : P → Fin κ → Fq :=
  fun p => (l.map (Show.value ∘ sh)).getD (l.idxOf p) 0

theorem ansOf_mem {P : Type} [DecidableEq P] {l : List P} {sh : P → Show (Fin κ → Fq)} {p : P} (hp : p ∈ l) :
    ansOf l sh p = (sh p).value := by
  have hi : l.idxOf p < l.length := List.idxOf_lt_length_iff.2 hp
  rw [ansOf, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_idxOf]
  rfl

theorem ansOf_congr {P : Type} [DecidableEq P] {l : List P} {sh sh' : P → Show (Fin κ → Fq)}
    (h : ∀ p ∈ l, (sh p).value = (sh' p).value) : ansOf l sh = ansOf l sh' := by
  funext p
  rw [ansOf, ansOf, List.map_congr_left fun p hp => show (Show.value ∘ sh) p = (Show.value ∘ sh') p from h p hp]

theorem run_opens_bind {P α : Type} [DecidableEq P] (l : List P) (sh : P → Show (Fin κ → Fq))
    (k : (P → Fin κ → Fq) → Circ κ (Fin κ → Fq) α) :
    (opens l sh >>= k).run = ((if l = [] then [] else [l.map sh]) ++ (k (ansOf l sh)).run.1, (k (ansOf l sh)).run.2) := by
  by_cases hl : l = []
  · subst hl
    have : ansOf ([] : List P) sh = fun _ => 0 := by funext p; simp [ansOf]
    rw [this]
    simp [opens]
    rfl
  · simp only [opens, hl, if_false]
    show (Circ.bind (Circ.ask (l.map sh) fun o => Circ.ret fun p => o.getD (l.idxOf p) 0) k).run = _
    simp only [Circ.bind, Circ.run, List.singleton_append, List.map_map]
    rfl

/-- The answers of the run in the clear. -/
def clearAns (step : Fin 3 → Fq → Fq → Fq → Fq) (A : Mat) (τ : ℕ → Fin κ → Fq) : Ans κ :=
  let o1 := ansOf l1 (sh1 (κ := κ) τ)
  let o2 := ansOf (l2 κ) (sh2 LinearMap.id τ ⟨o1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  let o3 := ansOf l3 (sh3 LinearMap.id τ ⟨o1, o2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  let o4 := ansOf cands (sh4 LinearMap.id τ ⟨o1, o2, o3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  let o5 := ansOf (l5 κ) (sh5 LinearMap.id τ ⟨o1, o2, o3, o4, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  let o6 := ansOf lK (sh6 LinearMap.id A τ ⟨o1, o2, o3, o4, o5, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  let o7 := ansOf (lS κ) (sh7 LinearMap.id τ ⟨o1, o2, o3, o4, o5, o6, 0, 0, 0, 0, 0, 0, 0⟩)
  let o8 := ansOf lK (sh8 LinearMap.id τ ⟨o1, o2, o3, o4, o5, o6, o7, 0, 0, 0, 0, 0, 0⟩)
  let o9 := ansOf (lS κ) (sh9 LinearMap.id step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, 0, 0, 0, 0, 0⟩)
  let o10 := ansOf lK (sh10 LinearMap.id step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, 0, 0, 0, 0⟩)
  let o11 := ansOf (lS κ) (sh11 LinearMap.id step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, 0, 0, 0⟩)
  let o12 := ansOf lK (sh12 LinearMap.id step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, 0, 0⟩)
  let o13 := ansOf (lS κ) (sh13 LinearMap.id step τ ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, 0⟩)
  ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13⟩

/-- The openings along answers: each round's answers in the order of its names, with no entry for a round that falls away. -/
def listOf (an : Ans κ) : List (List (Fin κ → Fq)) :=
  [l1.map an.o1, (l2 κ).map an.o2, l3.map an.o3, cands.map an.o4] ++ (if κ = 1 then [] else [(l5 κ).map an.o5]) ++
  [lK.map an.o6] ++ (if κ = 1 then [] else [(lS κ).map an.o7]) ++ [lK.map an.o8] ++
  (if κ = 1 then [] else [(lS κ).map an.o9]) ++ [lK.map an.o10] ++ (if κ = 1 then [] else [(lS κ).map an.o11]) ++
  [lK.map an.o12] ++ (if κ = 1 then [] else [(lS κ).map an.o13])
end Run

section Cons
variable {κ : ℕ} (step : Fin 3 → Fq → Fq → Fq → Fq) (A : Mat) (τ : ℕ → Fin κ → Fq)
/-- Each round's answers are the values of its shows along the answers. -/
def Cons (an : Ans κ) : Prop :=
  an.o1 = ansOf l1 (sh1 (κ := κ) τ) ∧
  an.o2 = ansOf (l2 κ) (sh2 LinearMap.id τ an) ∧
  an.o3 = ansOf l3 (sh3 LinearMap.id τ an) ∧
  an.o4 = ansOf cands (sh4 LinearMap.id τ an) ∧
  an.o5 = ansOf (l5 κ) (sh5 LinearMap.id τ an) ∧
  an.o6 = ansOf lK (sh6 LinearMap.id A τ an) ∧
  an.o7 = ansOf (lS κ) (sh7 LinearMap.id τ an) ∧
  an.o8 = ansOf lK (sh8 LinearMap.id τ an) ∧
  an.o9 = ansOf (lS κ) (sh9 LinearMap.id step τ an) ∧
  an.o10 = ansOf lK (sh10 LinearMap.id step τ an) ∧
  an.o11 = ansOf (lS κ) (sh11 LinearMap.id step τ an) ∧
  an.o12 = ansOf lK (sh12 LinearMap.id step τ an) ∧
  an.o13 = ansOf (lS κ) (sh13 LinearMap.id step τ an)

set_option maxRecDepth 100000 in
theorem cons_clearAns : Cons step A τ (clearAns step A τ) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- Answers that are the values of their shows are the run's. -/
theorem clearAns_eq {an : Ans κ} (h : Cons step A τ an) : clearAns step A τ = an := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := an
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have e1 : ansOf l1 (sh1 (κ := κ) τ) = a1 := h1.symm
  have e2 : ansOf (l2 κ) (sh2 LinearMap.id τ ⟨a1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) = a2 := h2.symm
  have e3 : ansOf l3 (sh3 LinearMap.id τ ⟨a1, a2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) = a3 := h3.symm
  have e4 : ansOf cands (sh4 LinearMap.id τ ⟨a1, a2, a3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) = a4 := h4.symm
  have e5 : ansOf (l5 κ) (sh5 LinearMap.id τ ⟨a1, a2, a3, a4, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) = a5 := h5.symm
  have e6 : ansOf lK (sh6 LinearMap.id A τ ⟨a1, a2, a3, a4, a5, 0, 0, 0, 0, 0, 0, 0, 0⟩) = a6 := h6.symm
  have e7 : ansOf (lS κ) (sh7 LinearMap.id τ ⟨a1, a2, a3, a4, a5, a6, 0, 0, 0, 0, 0, 0, 0⟩) = a7 := h7.symm
  have e8 : ansOf lK (sh8 LinearMap.id τ ⟨a1, a2, a3, a4, a5, a6, a7, 0, 0, 0, 0, 0, 0⟩) = a8 := h8.symm
  have e9 : ansOf (lS κ) (sh9 LinearMap.id step τ ⟨a1, a2, a3, a4, a5, a6, a7, a8, 0, 0, 0, 0, 0⟩) = a9 := h9.symm
  have e10 : ansOf lK (sh10 LinearMap.id step τ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, 0, 0, 0, 0⟩) = a10 := h10.symm
  have e11 : ansOf (lS κ) (sh11 LinearMap.id step τ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, 0, 0, 0⟩) = a11 := h11.symm
  have e12 : ansOf lK (sh12 LinearMap.id step τ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, 0, 0⟩) = a12 := h12.symm
  have e13 : ansOf (lS κ) (sh13 LinearMap.id step τ ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, 0⟩) = a13 := h13.symm
  unfold clearAns
  simp only []
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]
end Cons

section Runs
variable {κ : ℕ}

theorem map_value {P : Type} [DecidableEq P] (l : List P) (sh : P → Show (Fin κ → Fq)) :
    (l.map sh).map Show.value = l.map (ansOf l sh) := by
  rw [List.map_map]; exact List.map_congr_left fun p hp => (ansOf_mem hp).symm

theorem opened_opens_bind {P α : Type} [DecidableEq P] (l : List P) (sh : P → Show (Fin κ → Fq))
    (k : (P → Fin κ → Fq) → Circ κ (Fin κ → Fq) α) :
    (opens l sh >>= k).opened = (if l = [] then [] else [l.map (ansOf l sh)]) ++ (k (ansOf l sh)).opened := by
  unfold Circ.opened
  rw [run_opens_bind, List.map_append]
  congr 1
  split_ifs
  · rfl
  · simp only [List.map_cons, List.map_nil, map_value]

theorem run2_opens_bind {P α : Type} [DecidableEq P] (l : List P) (sh : P → Show (Fin κ → Fq))
    (k : (P → Fin κ → Fq) → Circ κ (Fin κ → Fq) α) : (opens l sh >>= k).run.2 = (k (ansOf l sh)).run.2 := by
  rw [run_opens_bind]

theorem opened_pure {α : Type} (a : α) : (pure a : Circ κ (Fin κ → Fq) α).opened = [] := rfl
theorem run2_pure {α : Type} (a : α) : (pure a : Circ κ (Fin κ → Fq) α).run.2 = a := rfl

theorem l1_ne : l1 ≠ [] := List.ne_nil_of_mem (a := Sum.inl (BitPlace.m' 0)) (by simp [l1, bitList])
theorem l2_ne : l2 κ ≠ [] := List.ne_nil_of_mem (a := Sum.inl (TritPlace.m 0 0)) (by simp [l2, tritList])
theorem l3_ne : l3 ≠ [] := List.ne_nil_of_mem (a := (Sum.inl 0, 0)) (by simp [l3, cands])
theorem cands_ne : cands ≠ [] := List.ne_nil_of_mem (a := Sum.inl 0) (by simp [cands])
theorem lK_ne : lK ≠ [] := List.ne_nil_of_mem (a := 0) (by simp [lK])
theorem l5_nil : (l5 κ = []) = (κ = 1) := by
  apply propext; unfold l5; split_ifs with h
  · simp [h]
  · exact iff_of_false (List.ne_nil_of_mem (a := Sum.inl 0) (by simp)) h
theorem lS_nil : (lS κ = []) = (κ = 1) := by
  apply propext; unfold lS; split_ifs with h
  · simp [h]
  · exact iff_of_false (List.ne_nil_of_mem (a := 0) (by simp)) h

variable (step : Fin 3 → Fq → Fq → Fq → Fq) (A : Mat) (τ : ℕ → Fin κ → Fq)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- The result of the run in the clear. -/
theorem run_prepareBy : (prepareBy LinearMap.id step A τ).run.2 = outOf LinearMap.id step τ (clearAns step A τ) := by
  rw [prepareBy_eq]
  simp only [run2_opens_bind, run2_pure]
  rfl

set_option maxRecDepth 100000 in
theorem clearAns_o1 : (clearAns step A τ).o1 = ansOf l1 (sh1 (κ := κ) τ) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o2 : (clearAns step A τ).o2 = ansOf (l2 κ) (sh2 LinearMap.id τ ⟨(clearAns step A τ).o1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o3 : (clearAns step A τ).o3 = ansOf l3 (sh3 LinearMap.id τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o4 : (clearAns step A τ).o4 = ansOf cands (sh4 LinearMap.id τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, (clearAns step A τ).o3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o5 : (clearAns step A τ).o5 = ansOf (l5 κ) (sh5 LinearMap.id τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, (clearAns step A τ).o3, (clearAns step A τ).o4, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o6 : (clearAns step A τ).o6 = ansOf lK (sh6 LinearMap.id A τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, (clearAns step A τ).o3, (clearAns step A τ).o4, (clearAns step A τ).o5, 0, 0, 0, 0, 0, 0, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o7 : (clearAns step A τ).o7 = ansOf (lS κ) (sh7 LinearMap.id τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, (clearAns step A τ).o3, (clearAns step A τ).o4, (clearAns step A τ).o5, (clearAns step A τ).o6, 0, 0, 0, 0, 0, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o8 : (clearAns step A τ).o8 = ansOf lK (sh8 LinearMap.id τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, (clearAns step A τ).o3, (clearAns step A τ).o4, (clearAns step A τ).o5, (clearAns step A τ).o6, (clearAns step A τ).o7, 0, 0, 0, 0, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o9 : (clearAns step A τ).o9 = ansOf (lS κ) (sh9 LinearMap.id step τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, (clearAns step A τ).o3, (clearAns step A τ).o4, (clearAns step A τ).o5, (clearAns step A τ).o6, (clearAns step A τ).o7, (clearAns step A τ).o8, 0, 0, 0, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o10 : (clearAns step A τ).o10 = ansOf lK (sh10 LinearMap.id step τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, (clearAns step A τ).o3, (clearAns step A τ).o4, (clearAns step A τ).o5, (clearAns step A τ).o6, (clearAns step A τ).o7, (clearAns step A τ).o8, (clearAns step A τ).o9, 0, 0, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o11 : (clearAns step A τ).o11 = ansOf (lS κ) (sh11 LinearMap.id step τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, (clearAns step A τ).o3, (clearAns step A τ).o4, (clearAns step A τ).o5, (clearAns step A τ).o6, (clearAns step A τ).o7, (clearAns step A τ).o8, (clearAns step A τ).o9, (clearAns step A τ).o10, 0, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o12 : (clearAns step A τ).o12 = ansOf lK (sh12 LinearMap.id step τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, (clearAns step A τ).o3, (clearAns step A τ).o4, (clearAns step A τ).o5, (clearAns step A τ).o6, (clearAns step A τ).o7, (clearAns step A τ).o8, (clearAns step A τ).o9, (clearAns step A τ).o10, (clearAns step A τ).o11, 0, 0⟩) := rfl
set_option maxRecDepth 100000 in
theorem clearAns_o13 : (clearAns step A τ).o13 = ansOf (lS κ) (sh13 LinearMap.id step τ ⟨(clearAns step A τ).o1, (clearAns step A τ).o2, (clearAns step A τ).o3, (clearAns step A τ).o4, (clearAns step A τ).o5, (clearAns step A τ).o6, (clearAns step A τ).o7, (clearAns step A τ).o8, (clearAns step A τ).o9, (clearAns step A τ).o10, (clearAns step A τ).o11, (clearAns step A τ).o12, 0⟩) := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- The openings of the run in the clear. -/
theorem opened_prepareBy : (prepareBy LinearMap.id step A τ).opened = listOf (clearAns step A τ) := by
  rw [prepareBy_eq]
  simp only [opened_opens_bind, opened_pure]
  simp only [if_neg l1_ne, if_neg l2_ne, if_neg l3_ne, if_neg cands_ne, if_neg lK_ne]
  simp only [← clearAns_o1 step A τ, ← clearAns_o2 step A τ, ← clearAns_o3 step A τ, ← clearAns_o4 step A τ, ← clearAns_o5 step A τ, ← clearAns_o6 step A τ, ← clearAns_o7 step A τ, ← clearAns_o8 step A τ, ← clearAns_o9 step A τ, ← clearAns_o10 step A τ, ← clearAns_o11 step A τ, ← clearAns_o12 step A τ, ← clearAns_o13 step A τ]
  unfold listOf
  by_cases hκ : κ = 1
  · have h5 : l5 κ = [] := by rw [l5_nil]; exact hκ
    have hS : lS κ = [] := by rw [lS_nil]; exact hκ
    simp only [if_pos h5, if_pos hS, if_pos hκ]
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.append_nil]
  · have h5 : ¬ l5 κ = [] := by rw [l5_nil]; exact hκ
    have hS : ¬ lS κ = [] := by rw [lS_nil]; exact hκ
    simp only [if_neg h5, if_neg hS, if_neg hκ]
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.append_nil]
end Runs
end GyreHelped.Engine.Circuit
