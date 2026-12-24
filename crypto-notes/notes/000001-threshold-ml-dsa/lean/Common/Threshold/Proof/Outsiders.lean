import Common.Threshold.Statement.Outsiders
import Common.Threshold.Proof.StepsKeys
/-! # Proofs on parties outside the committee -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Common.Threshold.Steps
open Classical Finset Function Common Witness

/-- A protected key whose line is its first holding is forged in each way if no member approved a request under it. -/
theorem ways_home {l : List (Move puppet)} {w} (e : last static {5} l = w) (c : ∀ i, w.Corrupt i ↔ i = 5) (level : Fin 5)
    (p : static.Protects w (strictAt level) home) (line : ∀ h, static.Line w (strictAt level) home h → h = home)
    (no : ∀ x ∈ home.com.parties, ∀ r, r.share = home → ¬ w.Approved x r) : ∀ way ∈ ways, chance static (way level) l forgery = 1 := by
  have new : ∀ (d : ℕ → Request toy → Prop) x, (∀ c r, d c r → w.Approved c r) → static.New w d x level forgery := fun d x hd h hl t => by
    obtain rfl := line h hl
    have n : ∀ x ∈ home.com.parties, ∀ r, r.share = home → ¬ d x r := fun x hx r e u => no x hx r e (hd x r u)
    have few : ∀ P : ℕ → Prop, (∀ x, P x → ∃ r, r.share = home ∧ d x r) → ¬ static.Enough w home P := fun P hP => by
      have : ∀ x ∈ home.com.parties, ¬ P x := fun x hx u => let ⟨r, e, v⟩ := hP x u; n x hx r e v
      simp [enough_home c, this 1 (by simp [home]), this 2 (by simp [home]), this 3 (by simp [home])]
    match level with
    | 0 => obtain ⟨r, ⟨e, -⟩, x, hx, u⟩ := t; exact n x hx r e u
    | 1 => exact few _ (fun x ⟨r, ⟨e, _⟩, u⟩ => ⟨r, e, u⟩) t
    | 2 => obtain ⟨r, ⟨e, -⟩, u⟩ := t; exact few _ (fun x v => ⟨r, e, v⟩) u
    | 3 | 4 => obtain ⟨r, ⟨e, -⟩, u, -⟩ := t; exact few _ (fun x v => ⟨r, e, v⟩) u
  simp only [ways, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_⟩
  · rw [Model.unapproved, forged_at e, if_pos ⟨p, new _ _ fun _ _ u => u⟩]
  · rw [Model.unanswered, forged_at e, if_pos ⟨p, new _ _ fun _ _ u => Log.Answered.approved _ u⟩]
  · rw [Model.unreleased, forged_at e, if_pos ⟨p, fun y => new _ _ fun _ _ u => Log.Answered.approved _ (Log.Released.answered _ u)⟩]

theorem stranger_answers : StrangerAnswers := by
  intro way hw level
  obtain ⟨w, e, s, c⟩ := log_of (answers 6 (ask {1, 2, 5})) (by simp [Runs, tell, note, answers]) (by simp [tell, note, answers])
  have st := still static below (h := home) (.inl rfl) (fit_home c) (by simp [s.started, tell, note, answers]) (strictAt level)
  exact ways_home e c level st.1 (fun h => (st.2 h).1) (by simp [Log.Approved, party, s.started, tell, note, answers, home]) way hw
theorem stranger_consents : StrangerConsents := by
  unfold StrangerConsents
  intro l
  obtain ⟨w, e, s, c⟩ := log_of l (by simp [l, Runs, tell]) (by simp [l, tell])
  have hA : ∀ b new, ¬ static.Agreed w b home new := fun b new a => by
    have : static.Agreed w false home new := by cases b; exact a; exact Model.Agreed.weaken static w below (fit_home c) a
    obtain ⟨aux, u⟩ := this
    simp [party, s.started, l, tell, home] at u
  refine ⟨fun way hw level => ways_home e c level (protects_of _ _ (.inl rfl) (fit_home c) (hA _)) (fun _ => line_eq _ _ (hA _))
    (by simp [Log.Approved, party, s.started, l, tell]) way hw, ?_⟩
  rw [chance_eq static _ l (home, ()) {5} (fun w => static.Protects w false home ∧ True) fun _ => rfl, e,
    if_pos ⟨protects_of _ _ (.inl rfl) (fit_home c) (hA _), trivial⟩]
theorem stranger_takes : StrangerTakes := by
  intro way hw level
  obtain ⟨w, e, s, c⟩ := log_of ([tell 1 0 (.reshare home next []), tell 2 0 (.reshare home next []), tell 6 0 (.reshare home next []),
    tell 9 0 (.reshare home next [])] ++ answers 6 (ask {6, 7} [] 0 ⟨(), next⟩) 1 1 ++ answers 7 (ask {6, 7} [] 0 ⟨(), next⟩) 1 1 ++
    [note 9 0 (.key ()), note 6 2 (.key ())]) (by simp [Runs, tell, note, answers]) (by simp [tell, note, answers])
  have only : ∀ i run h new aux, w.Started i run (.reshare h new aux) → h = home ∧ new = next := by
    simp +contextual [s.started, tell, note, answers, or_imp]
  refine ways_home e c level ⟨.inl rfl, fun h r => ?_⟩ (fun h hl => ?_)
    (by simp [Log.Approved, party, s.started, tell, note, answers, home]) way hw
  · induction r with
    | first => exact fit_home c
    | next _ a ih =>
      obtain ⟨i, run, aux, u⟩ := agreed_started below ih a
      obtain ⟨rfl, rfl⟩ := only _ _ _ _ _ u
      exact fit_next c
  · cases hl with
    | first => rfl
    | next _ _ m t =>
      obtain ⟨i, rfl, run, aux, u, v⟩ := t
      obtain ⟨-, rfl⟩ := only _ _ _ _ _ u
      simp [s.noted, tell, note, answers] at v
      rcases v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [next] at m
      · simp [s.started, tell, note, answers] at u
theorem stranger_counts : StrangerCounts := by
  obtain ⟨w, e, s, c⟩ := log_of [tell 1 0 (.sign (ask {1, 2, 5} [] 0 ⟨(), 3, {1, 2, 3, 4, 5}, 1⟩)), tell 2 0 (.sign (ask {1, 2, 5})),
    tell 3 0 (.reshare home unfit [])] (by simp [Runs, tell]) (by simp [tell])
  have hA : ∀ new, ¬ static.Agreed w true home new := fun new ⟨aux, a⟩ => by
    simp [enough_home c, party, s.started, tell] at a
  have t : static.times w home 0 {1, 2, 5} 1 = 0 := by
    have : ∀ X : Set (ℕ × ℕ), X = ∅ → X.ncard = 0 := fun X e => by rw [e, Set.ncard_empty]
    refine this _ <| Set.eq_empty_of_forall_notMem fun ⟨i, run⟩ ⟨hi, r, u, l, _⟩ => ?_
    have := line_eq _ _ hA l
    simp [s.started, tell] at u
    rcases u with ⟨-, -, rfl⟩ | ⟨rfl, -, -⟩
    · simp [ask, home] at this
    · simp at hi
  rw [StrangerCounts, chance_eq static _ _ _ {5} (fun w => (∀ v ∈ [True], v) ∧ [10].Nodup ∧ static.Protects w true home ∧
    static.times w home 0 {1, 2, 5} 1 < [10].length) fun _ => rfl, e]
  simp [t, protects_of _ _ (.inl rfl) (fit_home c) hA]
theorem line_keeps_key : LineKeepsKey := by
  intro τ O RO S M w strict h₀ h l
  induction l with
  | first => exact .inl rfl
  | next _ _ m t ih =>
    have e := ih.elim (congrArg Holding.key) And.left
    obtain ⟨i, hi, run, -, -, v⟩ := t
    exact .inr ⟨e, _, m, i, hi, run, e ▸ v⟩
end Common.Threshold.Steps
