import Refine.SeedEngineFirm.Proof.Honest.Track.Lines
/-! # The first claims are shared -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Track
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Slots (Claims head TestOk LineOk)
open Finset hiding fold
variable {R T : Type} [CommRing R] {C : Field R T} {pt slot : ℕ → R} {P : Plan} {t : Test}
open Slots (smalls wholes claim smallAt)
variable {x : ℕ → Mem} {v : Mem} {now : ℕ → ℕ → Vec} {l : Line × List R} {w : List R} {s : ℕ}

/-! ## The lines of a test -/
theorem fed (L : Sited C pt slot P) {τ i j} (e : Slots.weights C P t τ i = some (w, j)) (hl : l ∈ smalls C P t w) : Fed C l := by
  obtain ⟨k, hk, rfl⟩ := Slots.mem_smalls.1 hl
  replace e := Option.map_eq_some_iff.1 e
  obtain ⟨⟨u, j'⟩, e, b⟩ := e
  obtain ⟨rfl, -⟩ : Slots.scaled C P t u (Slots.order t).length = w ∧ j' = j := by simpa [Slots.scaled] using b
  have ul := L.draws _ _ _ _ _ e
  have ko : k < (Slots.order t).length := by rw [Slots.order_length]; omega
  have s2 := Slots.before_le (C := C) (P := P) (t := t) (show k + 1 ≤ _ from ko)
  rw [Slots.before_succ] at s2
  intro g hg
  have hg : g < Slots.takesAt C P t k := by rw [Slots.takes_small hk]; exact hg
  obtain ⟨r, er⟩ := Slots.scaled_prefix (C := C) (P := P) (t := t) u (show k + 1 ≤ _ from ko)
  have lk := Slots.scaled_length ul k ko.le
  simp only [Slots.weighed, getD_drop]
  rw [← er, Slots.scaled_succ, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), lk, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  exact Dvd.intro_left _ rfl
theorem small_facts (L : Sited C pt slot P) (ht : TestOk C P t) (hl : l ∈ smalls C P t w) : ∃ i ∈ nats t.small.val, l.1 = line P i ∧
    i ∈ Slots.order t ∧ l.1.ring ≠ C.whole ∧ LineOk P l.1 ∧ ∃ a, l.1.slot = some a ∧ a.val < P.terms.slots.val := by
  obtain ⟨k, hk, rfl⟩ := Slots.mem_smalls.1 hl
  have m := Slots.small_mem hk
  have m' : _ ∈ Slots.order t := List.mem_append_left _ m
  obtain ⟨-, r, sl⟩ := ht.small _ m
  obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 sl
  have := (Slots.slot_spec ht m').2
  rw [e] at this
  exact ⟨_, m, rfl, m', L.apart _ r, ht.lines _ m', a, e, this⟩
theorem whole_facts (L : Sited C pt slot P) (ht : TestOk C P t) (hl : l ∈ wholes C P t w) : ∃ i ∈ nats t.whole.val, l.1 = line P i ∧
    i ∈ Slots.order t ∧ l.1.ring = C.whole ∧ LineOk P l.1 ∧ l.1.dot = none ∧ l.1.parts.val = [] ∧ l.1.form.star = none := by
  rw [Slots.wholes, List.range'_eq_map_range, List.map_map] at hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
  have m := Slots.whole_mem (List.mem_range.1 hk)
  have m' : _ ∈ Slots.order t := List.mem_append_right _ m
  obtain ⟨-, r, d, p⟩ := ht.whole _ m
  have ok := ht.lines _ m'
  refine ⟨_, m, rfl, m', r, ok, d, p, ?_⟩
  have k := ok.2.2.2
  split at k
  · by_contra c
    obtain ⟨n, e⟩ := k.2.2.1 c
    exact L.whole.2 n (r.symm.trans e)
  · exact k.2.2.1
theorem slot_of {a : Usize} (e : l.1.slot = some a) : Check.inSlot s l = true ↔ a.val = s := by simp [Check.inSlot, e]
theorem ring_whole {K : Line} (r : K.ring = C.whole) : ringOf C K = C.toChecks := if_pos r
theorem le_degree : P.terms.f.val ≤ degreeZ P t := by unfold degreeZ; split <;> omega

/-! ## The claim of a slot -/
section Claim
variable (L : Sited C pt slot P) (ht : TestOk C P t) (h : RowsOn C pt slot P t x v)
include L ht h
theorem small_row (hl : l ∈ (smalls C P t w).filter (Check.inSlot s)) : Row C pt slot P t x v l.1 s := by
  obtain ⟨i, -, e, m, -, -, a, ea, -⟩ := small_facts L ht (List.mem_filter.1 hl).1
  rw [← (slot_of ea).1 (List.mem_filter.1 hl).2, e]
  exact row_of ht h m (e ▸ ea)
theorem whole_pairs (hl : l ∈ (wholes C P t w).filter (Check.inSlot s)) {p} (hp : p ∈ l.1.form.products.val) :
    WireOn C pt slot P t (fun j => (x j).points) v l.1 s p.1.val ∧ WireOn C pt slot P t (fun j => (x j).points) v l.1 s p.2.val := by
  obtain ⟨i, -, e, m, -, ok, -⟩ := whole_facts L ht (List.mem_filter.1 hl).1
  cases ea : l.1.slot with
  | none => have k := ok.2.2.2; rw [ea] at k; simp [k.2.1] at hp
  | some a =>
    rw [← (slot_of ea).1 (List.mem_filter.1 hl).2]
    exact Row.pair (e ▸ row_of ht h m (e ▸ ea)) hp
theorem on_linear (hs : s < P.terms.slots.val) (hl : l ∈ wholes C P t w) :
    On pt slot P s P.terms.f.val (fun j => linearIn C.toChecks (x j) s l) (linearIn C.toChecks v s l) := by
  obtain ⟨i, -, e, m, r, ok, -⟩ := whole_facts L ht hl
  unfold linearIn
  cases ea : l.1.slot with
  | none =>
    have a := h.1 i m
    have k := ok.2.2.2
    simp only [← e, ea] at a k
    obtain ⟨-, -, -, e1, e2, b, e3, -⟩ := k
    have e3 : l.1.form.linear = some b := e3
    simp only [plain, e1, e2, e3, Option.elim, sub_zero, entry, if_neg (r ▸ L.ne.symm : ¬ l.1.ring = C.small)]
    exact (a b e3 s hs).mul_left _
  | some a =>
    dsimp only
    split
    · next k =>
      refine OnCurve.sum _ fun i _ => ?_
      exact k ▸ ring_whole r ▸ on_plain L (e ▸ row_of ht h m (e ▸ ea)) (by rw [r, L.whole.1]; exact one_dvd _) i
    · exact OnCurve.zero ..
theorem on_small (hl : l ∈ smalls C P t w) (hw : Fed C l) :
    On pt slot P s (degreeZ P t) (fun j => smallAt C P t (x j) false s l) (smallAt C P t v false s l) := by
  obtain ⟨i, -, e, m, r, ok, a, ea, -⟩ := small_facts L ht hl
  have row : Row C pt slot P t x v l.1 a.val := e ▸ row_of ht h m (e ▸ ea)
  simp only [Slots.small_at _ _ _ (show l.1.slot ≠ none by simp [ea]), slot_of ea]
  refine OnCurve.add (OnCurve.add ((on_parts L r ok hw row s).mono le_degree) ?_) ?_ <;> split
  · next k => exact k ▸ on_own L r ok hw row le_degree fun h0 k => if_pos ⟨h0, i, m, e ▸ k⟩
  · exact OnCurve.zero ..
  · next k => exact k ▸ (on_dotPlain L r ok hw row).mono le_degree
  · exact OnCurve.zero ..
theorem on_claim (hw : ∀ l ∈ smalls C P t w, Fed C l) (hs : s < P.terms.slots.val) (G : GroupsOn C pt slot P t 0 now v) :
    let p (j : ℕ) := claim C P t (x j) w false s (now j); let e := claim C P t v w false s v.points
    AllOn pt slot P s (p · |>.xs) e.xs ∧ AllOn pt slot P s (p · |>.ys) e.ys ∧ AllOn pt slot P s (p · |>.xw) e.xw ∧
      AllOn pt slot P s (p · |>.yw) e.yw ∧ On pt slot P s (degreeZ P t) (p · |>.z) e.z := by
  have small := fun l (hl : l ∈ (smalls C P t w).filter (Check.inSlot s)) => small_facts L ht (List.mem_filter.1 hl).1
  have whole := fun l (hl : l ∈ (wholes C P t w).filter (Check.inSlot s)) => whole_facts L ht (List.mem_filter.1 hl).1
  have grouped : ∀ l ∈ (if t.blocks.val = [] then [] else (smalls C P t w).filter (Check.inSlot s)),
      AllOn pt slot P s (fun j => lefts (C.on l.1) (now j) l) (lefts (C.on l.1) v.points l) ∧
      AllOn pt slot P s (fun j => rights (C.on l.1) (now j) l) (rights (C.on l.1) v.points l) := fun l hl => by
    split at hl
    · cases hl
    next h0 =>
    obtain ⟨i, mi, e, -, r, ok, a, ea, -⟩ := small l hl
    have g := G ⟨h0, .inl rfl⟩ i mi
    simp only [← e, ea, Option.elim_some, (slot_of ea).1 (List.mem_filter.1 hl).2] at g
    rw [← ring_small r]
    refine ⟨on_lefts L fun p hp => ⟨g p hp _ (by simp), fun i hi => ?_⟩, on_rights L fun p hp =>
      ⟨g p hp _ (by simp), if_pos (.inr ⟨h0, p, by simp [hp], rfl⟩)⟩⟩
    rw [ring_small r] at hi ⊢
    exact (hw l (List.mem_filter.1 hl).1).row (undotted ok (.inl (List.ne_nil_of_mem hp))) (by simpa [width, Field.on] using hi)
  have starred : ∀ l ∈ (if t.blocks.val = [] ∧ ¬ false = true then [] else (smalls C P t w).filter (Check.inSlot s)), _ := fun l hl => by
    split at hl
    · cases hl
    next h0 =>
    obtain ⟨i, -, -, -, r, ok, -⟩ := small l hl
    exact on_stars L r ok (hw l (List.mem_filter.1 hl).1) (small_row L ht h hl) (by simpa using h0)
  have all : ∀ l ∈ (wholes C P t w).filter (Check.inSlot s),
      AllOn pt slot P s (fun j => lefts C.toChecks (x j).points l) (lefts C.toChecks v.points l) ∧
      AllOn pt slot P s (fun j => rights C.toChecks (x j).points l) (rights C.toChecks v.points l) := fun l hl => by
    obtain ⟨i, -, -, -, r, -⟩ := whole l hl
    rw [← ring_whole r]
    exact ⟨on_lefts L fun p hp => ⟨(whole_pairs L ht h hl hp).1, fun _ _ => by rw [r, L.whole.1]; exact one_dvd _⟩,
      on_rights L fun p hp => ⟨(whole_pairs L ht h hl hp).2, scale_whole L r _⟩⟩
  have dots := fun l (hl : l ∈ (smalls C P t w).filter (Check.inSlot s)) => let k := (small l hl).choose_spec.2.2.2
    on_dots L k.1 k.2.1 (hw l (List.mem_filter.1 hl).1) (small_row L ht h hl)
  refine ⟨on_flatMap _ fun l hl => (grouped l hl).1, on_flatMap _ fun l hl => (grouped l hl).2,
    on_append (on_flatMap _ fun l hl => (starred l hl).1) (on_append (on_flatMap _ fun l hl => (all l hl).1)
      (on_append (on_flatMap _ fun l hl => (dots l hl).1) (on_map _ fun a ha => ?_))),
    on_append (on_flatMap _ fun l hl => (starred l hl).2) (on_append (on_flatMap _ fun l hl => (all l hl).2)
      (on_append (on_flatMap _ fun l hl => (dots l hl).2) (on_map _ fun _ _ => OnCurve.zero ..))), ?_⟩
  · obtain ⟨m, e⟩ := List.mem_filter.1 ha
    exact of_decide_eq_true e ▸ h.2 a m
  · simp only [claim, List.sum_append]
    exact ((OnCurve.list_sum _ fun l hl => on_small L ht h hl (hw l hl)).add
      (OnCurve.list_sum _ fun l hl => (on_linear L ht h hs hl).mono le_degree)).neg
end Claim

end Refine.SeedEngineFirm.Honest.Track
