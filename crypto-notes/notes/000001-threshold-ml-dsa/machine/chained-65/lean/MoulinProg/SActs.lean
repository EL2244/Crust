import MoulinProg.SRep
/-! Calls that end with a commit and a reply. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Classical
variable {W : Num → Com} {Rp : Option SP → Store → Prop} {e : Moulin.Entry} {s s' : Store} {r : Res}

theorem trace_facts (rv : List (List Nat)) (a b : Bytes) : let l : Events := rv.map .reveal ++ [.commit s', .reply a b]
    Ev.fault ∉ l ∧ reveals l = rv ∧ replies l = [(a, b)] ∧ orderly l ∧ stored l = some s' := by
  induction rv with
  | nil => exact ⟨by simp, rfl, rfl, by simp [orderly], rfl⟩
  | cons x rv ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    exact ⟨by simpa using h1, congrArg (x :: ·) h2, h3, h4, h5⟩
/-- The reveals rv, then the commit of s' and the reply. -/
theorem acts_of (rv : List (List Nat)) {a b : Bytes} (h1 : rv <+: shown e r.1)
    (h2 : (a, b) = match r.2.2 with | some x => (filePub W r.2.1.p x ++ outOf r.1, fileSec W r.2.1.p x) | none => (outOf r.1, []))
    (h3 : ∀ x, r.2.2 = some x → FileOk W r.2.1.p x) (h4 : Rp (some r.2.1) s')
    (h5 : ∀ d n k x, r.1 = .report d n k x → s'.1.take 1953 = 5 :: k.pk)
    (h6 : ∀ pk, s'.1.take 1953 = 5 :: pk → s.1.take 1953 = 5 :: pk ∨ ∃ d n k x, r.1 = .report d n k x ∧ k.pk = pk) :
    Acts W Rp e s r (rv.map .reveal ++ [.commit s', .reply a b]) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := trace_facts (s' := s') rv a b
  exact ⟨a1, a2.symm ▸ h1, a3.trans (congrArg (fun x => [x]) (h2.trans (by cases r.2.2 <;> rfl))), a4, a5.symm ▸ h5, h3, a5.symm ▸ h4, a5.symm ▸ h6⟩
/-- A refusal that keeps the store. -/
theorem acts_still {P : SP} (h : Rp (some P) s) : Acts W Rp e s (still P) [.commit s, .reply [] []] :=
  acts_of [] List.nil_prefix rfl nofun h nofun fun _ => .inl
theorem idle_of (h : s.1.headD 0 = 0) (hr : Rp none s) : Idle Rp s [.commit s, .reply [] []] := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := trace_facts (s' := s) [] [] []
  refine ⟨a1, a2, a3, a4, a5.symm ▸ hr, ?_⟩
  rw [show stored ([.commit s, .reply [] []] : Events) = some s from a5]
  intro c
  obtain ⟨x, y⟩ := s
  cases x <;> simp_all
/-- A store whose first byte is not 5 reports no key. -/
theorem not_born {a : Vec} (h : rd a 0 ≠ 5) (pk : Bytes) : ¬ a.toList.take 1953 = 5 :: pk := fun c => by
  have := congrArg (·.getD 0 0) c
  simp only [List.getD_cons_zero] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, getD_toList] at this
  exact h this
end Threshold.JPf
