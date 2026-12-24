import Model.AM.EM
namespace E2E.AD
open Lean.Grind MM Fields Classical
attribute [local irreducible] Pg.keygen Pg.keygenShape Par.out Par.conv Par.test Par.send Par.Form

def projJ (C' C : Id → Bool) (ω : Om) (j : Id) (J : Join) : Join :=
  { J with known := ⟨fun l a b n => if C' a || C' b then (view C ω j J).s.p l a b n else J.known.p l a b n,
      fun l a b n => if C' a || C' b then (view C ω j J).s.q l a b n else J.known.q l a b n⟩ }
theorem view_projJ {C C' : Id → Bool} (sub : ∀ k, C k = true → C' k = true) (ω : Om) {j : Id} (J : Join) (hj : C' j = false) :
    view C' (wipe C' ω) j (projJ C' C ω j J) = view C ω j J :=
  view_wider sub hj rfl (fun k hk => funext fun _ => by simp [altOf, projJ, hj, hk]) (fun x _ a b => by simp [wipe, a, b]) (fun b e => by simp [wipe, e, hj]) fun l a b n _ y => by
    have : (C' a || C' b) = true := by simpa using y
    simp only [projJ, this, if_true, and_self]
attribute [local irreducible] view
theorem pass_form {R : Par} {ω : Om} {t : RunSt} {x : RunIn} (p : PE.IsPass (R.step ω t x).1) :
    ∃ j y J, x = .reply j y ∧ t.join j = some J ∧ R.falseTags t.tags J j (t.tr j) y = [] ∧
      (R.step ω t x).2 = { t with tr := upd t.tr j (t.tr j ++ [y]) } := by
  have c := PE.step_case R ω t x
  obtain ⟨o, cs, f, e⟩ := p
  generalize R.step ω t x = r at c e
  cases c with
  | idle => cases e
  | drop i y o h => rcases h with rfl | ⟨_, rfl⟩ <;> cases e
  | «show» => cases e
  | peek => cases e
  | join i J =>
    unfold Par.emit at e; rw [if_neg (fun z => by have := stop_pos R i; have := z.1; simp at this; omega)] at e; cases e
  | take i y J a _ _ _ _ b =>
    refine ⟨i, y, J, rfl, a, b, ?_⟩
    unfold Par.emit at e ⊢; split at e
    · rename_i z; rw [if_pos z]
    · cases e
theorem pass_hon {R : Par} {ω : Om} {t : RunSt} {x : RunIn} (h : Hon R t) (p : PE.IsPass (R.step ω t x).1) :
    R.C (Par.actor x) = false := by obtain ⟨j, y, J, rfl, a, _⟩ := pass_form p; exact h j J a
theorem hon_of_inv {R : Par} {ω : Om} {t : RunSt} (h : PE.Inv R ω t) : Hon R t := fun j J e => (h.hon j J e).2

theorem inv_drop {R : Par} {C' P : Id → Bool} {φ : Id → Join → Join} {ω ω' : Om} {t : RunSt} (h : PE.Inv R ω t)
    (sub : ∀ k, R.C k = true → C' k = true) (hP : ∀ k, P k = true → C' k = true) (hP' : ∀ k, C' k = true → R.C k = false → P k = true)
    (hl : ∀ j J, (φ j J).link = J.link) (hk : ∀ j J, (φ j J).key = J.key)
    (hv : ∀ j J, C' j = false → view C' ω' j (φ j J) = view R.C ω j J) : PE.Inv (withC R C') ω' (dropT P φ t) := by
  have jn : ∀ j J', (dropT P φ t).join j = some J' → ∃ J, t.join j = some J ∧ J' = φ j J ∧ P j = false ∧ C' j = false ∧
      (dropT P φ t).tr j = t.tr j := fun j J' e => by
    simp only [dropT] at e ⊢; split at e
    · cases e
    · rename_i c
      obtain ⟨J, a, b⟩ := Option.map_eq_some_iff.1 e
      have := hP' j; have := (h.hon j J a).2
      refine ⟨J, a, b.symm, by simpa using c, ?_, if_neg c⟩
      cases d : C' j <;> simp_all
  refine ⟨fun j e => ?_, fun j J' e => ?_, fun j => ?_, fun j J' r y e a => ?_, fun g hg => ?_⟩
  · simp only [dropT] at e ⊢; split
    · rfl
    · rename_i c; rw [if_neg c] at e; exact h.nil j (Option.map_eq_none_iff.1 e)
  · obtain ⟨J, a, _, _, b, _⟩ := jn j J' e; exact ⟨(h.hon j J a).1, b⟩
  · simp only [dropT, wc_stop]; split
    · exact Nat.zero_le _
    · exact h.len j
  · obtain ⟨J, b, rfl, _, c, d⟩ := jn j J' e
    rw [d] at a ⊢
    obtain ⟨x1, x2, x3, x4⟩ := h.took j J r y b a
    refine ⟨by rw [wc_Form]; exact x1, ?_, ?_, by rw [wc_test]; exact x4⟩
    · unfold Par.Own at x2 ⊢; rw [wc_lst, wc_send, wc_C, hv j J c, hk]; exact x2
    · have := falseTags_wider (V := fun k => C' k = true) (tags := t.tags) (tags' := (dropT P φ t).tags) (J := J) (J' := φ j J) (j := j)
        ((t.tr j).take r) y (hl j J) sub (fun _ a _ => a) (fun _ a => a) fun g a => by
          have := hP g.i; cases b : P g.i <;> simp_all [dropT]
      rwa [x3, okFix_nil] at this
  · obtain ⟨a, b⟩ := List.mem_filter.1 hg
    have c : P g.i = false := by simpa using b
    obtain ⟨J, r, x1, x2, x3, x4, x5, x6⟩ := h.tag g a
    have d : C' g.i = false := by have := hP' g.i; have := (h.hon _ J x1).2; cases e : C' g.i <;> simp_all
    have e : (dropT P φ t).tr g.i = t.tr g.i := by simp [dropT, c]
    refine ⟨φ g.i J, r, by simp [dropT, c, x1], by rw [e]; exact x2, by rw [e]; exact x3, by rw [hl]; exact x4, ?_, by rw [wc_lst]; exact x6⟩
    rw [e, wc_send, wc_C, hv _ J d, hk]; exact x5
theorem hopRel : StmtRel := fun R ω t i _ h => by
  have k : ∀ ω', (∀ j J, (R.addC i).C j = false → view (R.addC i).C ω' j (freeze R.C ω i j J) = view R.C ω j J) →
      PE.Inv (R.addC i) ω' (release R.C ω t i) := fun ω' hv => by
    rw [release_eq]
    exact inv_drop (P := fun j => decide (j = i)) h (addC_sub R i) (fun k a => by rw [(of_decide_eq_true a : k = i)]; exact upd_same _ _ _)
      (fun k a b => by have : (R.addC i).C k = true := a; rw [addC_C, b] at this; simpa using this) (fun _ _ => rfl) (fun _ _ => rfl) hv
  exact ⟨k ω fun j J a => view_freeze ω J (addC_false.1 a).2 (addC_false.1 a).1,
    k _ fun j J a => view_expo ω J (addC_false.1 a).2 (addC_false.1 a).1⟩
theorem inv_projTo {C' : Id → Bool} {s : ES} (h : PE.Inv s.1 s.2.1 s.2.2) (sub : ∀ k, s.1.C k = true → C' k = true) :
    PE.Inv (projTo C' s).1 (projTo C' s).2.1 (projTo C' s).2.2 :=
  inv_drop (P := C') (φ := projJ C' s.1.C s.2.1) (ω' := wipe C' s.2.1) h sub (fun _ a => a) (fun _ a _ => a) (fun _ _ => rfl) (fun _ _ => rfl) fun _ J a => view_projJ sub _ J a
theorem keyAt_release (C ω) (t : RunSt) {i j : Id} (ne : j ≠ i) : Par.keyAt (release C ω t i) j = Par.keyAt t j := by
  simp only [Par.keyAt, release, if_neg ne]; cases t.join j <;> rfl
theorem keyAt_projTo {C' : Id → Bool} (s : ES) {j : Id} (hj : C' j = false) : Par.keyAt (projTo C' s).2.2 j = Par.keyAt s.2.2 j := by
  simp only [Par.keyAt, projTo, hj, Bool.false_eq_true, if_false]; cases s.2.2.join j <;> rfl

end E2E.AD
