import Model.AM.BPass
set_option linter.unusedSectionVars false
namespace E2E.AD.FB
open Lean.Grind MM Fields Classical
open E2E.PE (Inv mem_hon Plain)
variable {R : Par} {ω : Om} {t : RunSt}

theorem echo_link (hi : Inv R ω t) {j : Id} {J : Join} (hJ : t.join j = some J) {r : Nat} {nm snd rcv len}
    (hl : R.lst r = some ⟨some nm, snd, rcv, len⟩) (hj : j ∈ rcv) (e : r < (t.tr j).length) {i : Id} (hs : i ∈ snd)
    (hc : R.C i = false) (ne : i ≠ j) : J.link i = true ∧ ∃ J', t.join i = some J' ∧ J'.link j = true ∧ r ≤ (t.tr i).length ∧
      ((t.tr i).take r).map (·.com) = ((t.tr j).take r).map (·.com) := by
  have t3 := (hi.took j J r _ hJ (List.getElem?_eq_getElem e)).2.2.1
  have tl : ((t.tr j).take r).length = r := by simp; omega
  unfold Par.falseTags at t3
  rw [tl, hl] at t3
  simp only [hj, if_true, List.filter_eq_nil_iff, decide_eq_true_eq] at t3
  have v := Classical.not_not.1 fun n => t3 i hs ⟨ne, n⟩
  rcases v.2 with w | w
  · rw [hc] at w; cases w
  · obtain ⟨J', r', b1, b2, b3, b4, _⟩ := hi.tag _ w.2
    simp only at b1 b2 b3 b4
    have : r' = r := by have := congrArg List.length b3; simp only [List.length_map, tl, List.length_take] at this; omega
    subst this
    exact ⟨w.1, J', b1, b4, b2, b3.symm⟩
theorem links_two (h : R.Ok) (hi : Inv R ω t) {j d : Id} (hj : j ∈ R.places) (jS : R.pk → j ∈ R.S) (l : 2 ≤ (t.tr j).length)
    (hd : d ∈ R.hon R.places) (ne : d ≠ j) {Jj : Join} (e : t.join j = some Jj) :
    Jj.link d = true ∧ ∃ Jd, t.join d = some Jd ∧ Jd.link j = true ∧ 1 ≤ (t.tr d).length := by
  by_cases p : R.pk
  · obtain ⟨a, Jd, b1, b2, b3, _⟩ := echo_link hi e (r := 1) ((PP.lst_eq p 1).trans rfl) (jS p) l (mem_hon.1 hd).1 (mem_hon.1 hd).2 ne
    exact ⟨a, Jd, b1, b2, b3⟩
  · have : Plain R := .of_ok h p
    obtain ⟨a, Jd, b1, b2, b3, _⟩ := echo_link hi e (PE.lst_one R) hj l (mem_hon.1 hd).1 (mem_hon.1 hd).2 ne
    exact ⟨a, Jd, b1, b2, b3⟩
/-- All honest places have joined and taken four replies. -/
def Deep (R : Par) (t : RunSt) : Prop := ∀ d ∈ R.hon R.places, (∃ J, t.join d = some J) ∧ 4 ≤ (t.tr d).length
theorem links (h : R.Ok) (hi : Inv R ω t) (th : Deep R t) {j d : Id} (hj : j ∈ R.hon R.places) (jS : R.pk → j ∈ R.S)
    (hd : d ∈ R.hon R.places) (ne : d ≠ j) :
    ∃ Jd Jj, t.join d = some Jd ∧ t.join j = some Jj ∧ Jd.link j = true ∧ Jj.link d = true := by
  obtain ⟨⟨Jj, e⟩, l⟩ := th j hj
  obtain ⟨a, Jd, b1, b2, _⟩ := links_two h hi (mem_hon.1 hj).1 jS (by omega) hd ne e
  exact ⟨Jd, Jj, b1, e, b2, a⟩

end E2E.AD.FB
