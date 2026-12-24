import Gyre.Async.Proof.Runs.RunOpen

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {σ σ' : State ℕ A} {s : Sid ℕ A} {D : Stmts ℕ A} {p : ℕ → ℕ} {x : ℕ → Proc ℕ A}

theorem Four4.after {st : Step} {Y : ℕ → List (Fact ℕ A)} (h : Four4 c σ s D p x)
    (hrun : ∀ j ∈ positions4, σ'.running (p j) = some (addMem (Y j) (x j)))
    (hY : ∀ j ∈ positions4, ∀ z ∈ Y j, stepOfFact z = some (s, st)) :
    Four4 c σ' s D p (fun j => addMem (Y j) (x j)) :=
  ⟨h.four, h.inj, hrun, fun j hj => (h.calm j hj).addMem fun z hz => calm_of_step (hY j hj z hz)⟩

theorem fresh_after {y : Proc ℕ A} {st st' : Step} {Y : List (Fact ℕ A)} (hf : Fresh y s st')
    (hY : ∀ z ∈ Y, stepOfFact z = some (s, st)) (hne : st ≠ st') : Fresh (addMem Y y) s st' :=
  hf.addMem fun z hz e => hne (by rw [hY z hz] at e; exact (Prod.mk.inj (Option.some.inj e)).2)

theorem fellBack_after {y : Proc ℕ A} {st : Step} {Y : List (Fact ℕ A)} (hfb : y.has (.fellBack s) = false)
    (hY : ∀ z ∈ Y, stepOfFact z = some (s, st)) : (addMem Y y).has (.fellBack s) = false := by
  rw [has_addMem, hfb, Bool.or_false, decide_eq_false_iff_not]
  intro hz
  have := hY _ hz
  simp [stepOfFact] at this

theorem keyHere_after {y : Proc ℕ A} {st : Step} {Y : List (Fact ℕ A)} (hY : ∀ z ∈ Y, stepOfFact z = some (s, st))
    (pub : Pub ℕ A) (j : ℕ) (pr : ℕ × ℕ) :
    Ctx.keyHere Faults.none (addMem Y y) s pub j pr = Ctx.keyHere Faults.none y s pub j pr := by
  have hd : (addMem Y y).dealtAt s 1 = y.dealtAt s 1 := by
    simp only [addMem, Proc.dealtAt, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 fun z hz => ?_, Option.none_or]
    have := hY z hz
    cases z <;> first | rfl | cases this
  have hg : ∀ i H, (addMem Y y).goodOn s i H = y.goodOn s i H := by
    intro i H
    simp only [addMem, Proc.goodOn, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 fun z hz => ?_, Option.none_or]
    have := hY z hz
    cases z <;> first | rfl | cases this
  have hk : ∀ i H, (addMem Y y).keyedOn s i H = y.keyedOn s i H := by
    intro i H
    simp only [addMem, Proc.keyedOn, List.findSome?_append]
    rw [List.findSome?_eq_none_iff.2 fun z hz => ?_, Option.none_or]
    have := hY z hz
    cases z <;> first | rfl | cases this
  have hfr : ∀ h nm, (addMem Y y).frame s h nm = y.frame s h nm ∨ ∃ st', nm.2.1 = some st' := by
    intro h nm; by_cases e : nm.2.1 = none
    · left
      unfold Proc.frame
      rw [frames_addMem, List.find?_append]
      rw [List.find?_eq_none.2 fun pay hp hn => ?_, Option.none_or]
      obtain ⟨z, hz, hzp⟩ := List.mem_filterMap.1 hp
      have := hY z hz
      cases z <;> simp only [reduceCtorEq] at hzp
      rename_i s' h' pay'
      split_ifs at hzp with e'
      cases hzp
      simp only [decide_eq_true_eq] at hn
      simp [stepOfFact, hn, e] at this
    · exact .inr (Option.ne_none_iff_exists'.1 e)
  have hf1 : (addMem Y y).frame s pr.1 (1, none, 1, 0) = y.frame s pr.1 (1, none, 1, 0) :=
    (hfr _ _).resolve_right (by simp)
  unfold Ctx.keyHere
  simp only [hd, hg, hk, hf1]

theorem openedAt_after {y : Proc ℕ A} {st : Step} {Y : List (Fact ℕ A)} {v : List A} (hf : Fresh y s st)
    (hm : Fact.opened s st v ∈ Y) (hu : ∀ xs, Fact.opened s st xs ∈ Y → xs = v) :
    (addMem Y y).openedAt s st = some v := by
  unfold Proc.openedAt
  refine findSome_eq_of_unique ⟨_, List.mem_append_left _ hm, by simp⟩ fun z hz b hb => ?_
  cases z <;> simp only [reduceCtorEq] at hb
  rename_i s' st' xs
  split_ifs at hb with e
  obtain ⟨rfl, rfl⟩ := e
  cases hb
  rcases List.mem_append.1 hz with hz | hz
  · exact hu _ hz
  · exact (hf _ hz rfl).elim

theorem openedAt_keep {y : Proc ℕ A} {st st' : Step} {Y : List (Fact ℕ A)}
    (hY : ∀ z ∈ Y, stepOfFact z = some (s, st)) (hne : st ≠ st') :
    (addMem Y y).openedAt s st' = y.openedAt s st' := by
  simp only [addMem, Proc.openedAt, List.findSome?_append]
  rw [List.findSome?_eq_none_iff.2 fun z hz => ?_, Option.none_or]
  have := hY z hz
  cases z <;> simp only [reduceCtorEq, stepOfFact] at this ⊢
  rename_i s' st'' xs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj this)
  simp [hne]

end JoinRun
end Gyre.Async
