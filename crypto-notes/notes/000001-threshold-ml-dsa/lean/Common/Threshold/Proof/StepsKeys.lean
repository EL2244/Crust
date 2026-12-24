import Common.Threshold.Proof.StepsLevels
/-! # Proofs for the strong form, the one-more form and protection -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Common.Threshold.Steps
open Classical Finset Function Common Witness

theorem below : ∀ c B, static.tolerates c B → #B < c.T := fun _ _ h => h.1
/-- The last log of a play with party 5 corrupt. -/
theorem log_of (l : List (Move puppet)) (r : Runs False {5} [] l) (h : ∀ i, Move.corrupt i ∉ l) :
    ∃ w, last static {5} l = w ∧ Shows w {5} l ∧ ∀ i, w.Corrupt i ↔ i = 5 :=
  have s := shows_static {5} l r
  ⟨_, rfl, s, fun i => by simp [s.corrupt, h]⟩
theorem forged_at {M : Model puppet} {level P l f C w} (e : last M C l = w) : chance M (M.forged level P) l f C =
    if M.Protects w (strictAt level) f.origin ∧ P w f then 1 else 0 := e ▸ forged_eq ..

theorem strong : Strong := by
  intro level l
  obtain ⟨w, e, s, c⟩ := log_of l (by simp [l, Runs, tell, note, answers]) (by simp [l, tell, note, answers])
  have hw : ∀ i run new aux, ¬ w.Started i run (.reshare home new aux) := by simp [s.started, l, tell, note, answers]
  have st := still static below (h := home) (.inl rfl) (fit_home c) hw (strictAt level)
  have one : ∀ y, static.Trivial w (w.Released y) true home 0 level ↔ y = 1 := fun y => by
    simp only [l] at s
    match level with
    | 0 => simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
        Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
        exists_or, or_imp, forall_and]; simp [home]
    | 1 | 2 => simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
        Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
        exists_or, or_imp, forall_and]
    | 3 | 4 => simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
        Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
        exists_or, or_imp, forall_and]; simp +contextual
  have val : ∀ a b, chance static (static.strong tens level) l (forgery a, b) =
      if a / 10 ≠ 1 ∨ a / 10 = b / 10 ∧ a ≠ b then 1 else 0 := fun a b => by
    rw [chance_eq static _ l _ {5} (fun w => (True ∧ static.Protects w (strictAt level) home) ∧
      (static.New w (w.Released (a / 10)) true level (forgery a) ∨ True ∧ a / 10 = b / 10 ∧ ¬ a = b)) fun _ => rfl, e]
    simp [Model.New, forgery, st.1, st.2, one]
  refine ⟨?_, by simp [val], by simp [val], by simp [val]⟩
  rw [Model.unreleased, forged_at e, if_neg fun u => u.2 1 home .first ((one 1).2 rfl)]

theorem one_more : OneMore := by
  unfold OneMore
  intro l win
  obtain ⟨w, e, s, c⟩ := log_of l (by simp [l, Runs, tell]) (by simp [l, tell])
  have st := still static below (h := home) (.inl rfl) (fit_home c) (by simp [s.started, l, tell]) true
  have t : static.times w home 0 {1, 2, 5} 1 = 1 := by
    have : ∀ X : Set (ℕ × ℕ), X = {(1, 0)} → X.ncard = 1 := fun X e => by rw [e, Set.ncard_singleton]
    refine this _ (Set.ext fun ⟨i, run⟩ => ?_)
    simp [s.started, st.2, l, tell, sets, or_and_right, exists_or, and_assoc]
    rintro rfl -; rfl
  have val : ∀ (x : List ℕ) (P : Prop), P → (∀ g, win (home, 0, x) g = .ret (P ∧ x.Nodup ∧ static.Protects g.log true home ∧
      static.times g.log home 0 {1, 2, 5} 1 < x.length)) → chance static win l (home, 0, x) =
      if x.Nodup ∧ 1 < x.length then 1 else 0 := fun x P p h => by
    rw [chance_eq static win l _ {5} (fun w => P ∧ x.Nodup ∧ static.Protects w true home ∧
      static.times w home 0 {1, 2, 5} 1 < x.length) h, e]
    simp [st.1, t, p]
  refine ⟨?_, ?_, ?_⟩
  · rw [val _ (∀ v ∈ [True], v) (by simp) fun _ => rfl]; simp
  · rw [val _ (∀ v ∈ [True, True], v) (by simp) fun _ => rfl]; simp
  · rw [val _ (∀ v ∈ [True, True], v) (by simp) fun _ => rfl]; simp

/-- An agreed move from a fit holding has a command to move. -/
theorem agreed_started {M : Model puppet} (hM : ∀ c B, M.tolerates c B → #B < c.T) {w : Log puppet} {s h new} (fit : M.Fit w h)
    (a : M.Agreed w s h new) : ∃ i run aux, w.Started i run (.reshare h new aux) := by
  have : M.Agreed w false h new := by cases s; exact a; exact Model.Agreed.weaken M w hM fit a
  obtain ⟨aux, c, -, i, -, run, u⟩ := this
  exact ⟨i, run, aux, u⟩
theorem fit_next {w : Log puppet} (hc : ∀ i, w.Corrupt i ↔ i = 5) : static.Fit w ⟨(), next⟩ := by
  simp only [Model.Fit, honest_static hc]
  simp [next, Model.static, filter_insert, filter_singleton]
theorem not_fit {w : Log puppet} (hc : ∀ i, w.Corrupt i ↔ i = 5) : ¬ static.Fit w ⟨(), unfit⟩ := by
  simp only [Model.Fit, honest_static hc]
  simp [unfit, Model.static, filter_insert, filter_singleton]
theorem enough_next {w : Log puppet} (hc : ∀ i, w.Corrupt i ↔ i = 5) (P : ℕ → Prop) : static.Enough w ⟨(), next⟩ P ↔
    P 6 ∧ P 7 ∨ P 6 ∧ P 8 ∨ P 7 ∧ P 8 := by
  simp only [Model.Enough, next, honest_static hc, filter_insert, filter_singleton]
  by_cases P 6 <;> by_cases P 7 <;> by_cases P 8 <;> simp [*]
/-- The chance in each way of counting is 0 for a key that is not protected, and 1 for a protected key if no party approved
a request under a holding of its line. -/
theorem ways_of {l : List (Move puppet)} {w} (e : last static {5} l = w) (h : Holding toy) (level : Fin 5) : ∀ way ∈ ways,
    (¬ static.Protects w (strictAt level) h → chance static (way level) l (forgery 10 h) = 0) ∧
    (static.Protects w (strictAt level) h → (∀ c r, static.Line w (strictAt level) h r.share → ¬ w.Approved c r) →
      chance static (way level) l (forgery 10 h) = 1) := by
  have new : ∀ d x, static.Protects w (strictAt level) h → (∀ c r, d c r → w.Approved c r) →
      (∀ c r, static.Line w (strictAt level) h r.share → ¬ w.Approved c r) → static.New w d x level (forgery 10 h) :=
    fun d x p hd no h' hl => not_trivial static w below (p.2 _ (Model.Line.reach _ _ hl))
      (fun c r e _ u => no c r (e ▸ hl) (hd c r u)) x level
  simp only [ways, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨fun n => ?_, fun p no => ?_⟩, ⟨fun n => ?_, fun p no => ?_⟩, fun n => ?_, fun p no => ?_⟩
  · rw [Model.unapproved, forged_at e, if_neg fun u => n u.1]
  · rw [Model.unapproved, forged_at e, if_pos ⟨p, new _ _ p (fun _ _ u => u) no⟩]
  · rw [Model.unanswered, forged_at e, if_neg fun u => n u.1]
  · rw [Model.unanswered, forged_at e, if_pos ⟨p, new _ _ p (fun _ _ u => Log.Answered.approved _ u) no⟩]
  · rw [Model.unreleased, forged_at e, if_neg fun u => n u.1]
  · rw [Model.unreleased, forged_at e,
      if_pos ⟨p, fun y => new _ _ p (fun _ _ u => Log.Answered.approved _ (Log.Released.answered _ u)) no⟩]

theorem birth : Birth := by
  intro way hw level
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨w, e, s, c⟩ := log_of [tell 6 0 (.keygen next []), note 6 0 (.key ())] (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue])
    exact (ways_of e _ level way hw).2 (still static below
      (.inr ⟨6, by simp [next], 6, rfl, 0, [], by simp [s.started], by simp [s.noted]⟩)
      (fit_next c) (by simp [s.started, tell, note]) _).1 (by simp [Log.Approved, party, s.started, tell, note])
  · obtain ⟨w, e, s, c⟩ := log_of [tell 6 0 (.keygen next []), note 6 1 (.key ())] (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue])
    exact (ways_of e _ level way hw).1 fun p => by
      simpa +contextual [Log.Born, party, s.started, s.noted, tell, note, home, next] using p.1
  · obtain ⟨w, e, s, c⟩ := log_of [tell 6 0 (.keygen ⟨2, {6, 7, 8}, 3⟩ []), note 6 0 (.key ())] (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue])
    exact (ways_of e _ level way hw).1 fun p => by
      simpa [Log.Born, party, s.started, s.noted, tell, note, home, next] using p.1

theorem consents : Consents := by
  unfold Consents
  intro l secrecy
  obtain ⟨w1, e1, s1, c1⟩ := log_of [tell 1 0 (.reshare home unfit [])] (by simp [Runs, tell, note, answers, issue]) (by simp [Runs, tell, note, answers, issue])
  have lost : ¬ static.Protects w1 false home := fun p =>
    not_fit c1 (p.2 _ (.next .first ⟨[], 1, by simp [home], 1, rfl, 0, by simp [s1.started]⟩))
  have val : ∀ x, chance static secrecy x (home, ()) = if static.Protects (last static {5} x) false home ∧ True then 1 else 0 :=
    fun x => by convert chance_eq static secrecy x (home, ()) {5} (fun w => static.Protects w false home ∧ True) fun _ => rfl
  refine ⟨fun way hw => ⟨fun level h => ⟨?_, ?_⟩, (ways_of e1 _ 0 way hw).1 lost⟩, ?_, by rw [val, e1, if_neg fun u => lost u.1]⟩
  · obtain ⟨w, e, s, c⟩ := log_of (l [1] [1]) (by simp [l, Runs, tell]) (by simp [l, tell])
    refine (ways_of e _ level way hw).1 fun p => not_fit c (p.2 _ (.next .first ⟨[1], ?_⟩))
    simp [strictAt, h, enough_home c, party, s.started, l, tell]
  · obtain ⟨w, e, s, c⟩ := log_of (l [1] [2]) (by simp [l, Runs, tell]) (by simp [l, tell])
    refine (ways_of e _ level way hw).2 (protects_of _ _ (.inl rfl) (fit_home c) fun new ⟨aux, a⟩ => ?_)
      (by simp [Log.Approved, party, s.started, l, tell])
    simp [strictAt, h, enough_home c, party, s.started, l, tell] at a
    obtain ⟨⟨-, rfl⟩, -, u⟩ := a
    simp at u
  · obtain ⟨w, e, s, c⟩ := log_of [] trivial (by simp)
    rw [val, e, if_pos ⟨(still static below (.inl rfl) (fit_home c) (by simp [s.started]) _).1, trivial⟩]

theorem taken : Taken := by
  intro way hw level l
  have prot : ∀ w : Log puppet, (∀ i, w.Corrupt i ↔ i = 5) →
      (∀ i run h new aux, w.Started i run (.reshare h new aux) → h = home ∧ new = next) → static.Protects w (strictAt level) home := by
    refine fun w c only => ⟨.inl rfl, fun h r => ?_⟩
    induction r with
    | first => exact fit_home c
    | next _ a ih =>
      obtain ⟨i, run, aux, u⟩ := agreed_started below ih a
      obtain ⟨rfl, rfl⟩ := only _ _ _ _ _ u
      exact fit_next c
  constructor
  · obtain ⟨w, e, s, c⟩ := log_of l (by simp [l, Runs, tell, note, answers]) (by simp [l, tell, note, answers])
    refine (ways_of e _ level way hw).2 (prot _ c (by simp +contextual [s.started, l, tell, note, answers, or_imp])) fun x r hl u => ?_
    have : ∀ h, static.Line w (strictAt level) home h → h = home := fun h hl => by
      cases hl with
      | first => rfl
      | next _ _ _ t => simp [party, s.noted, l, tell, note, answers] at t
    have e := this _ hl
    have : r.share = ⟨(), next⟩ := by
      obtain ⟨i, -, run, u⟩ := u
      simp [s.started, l, tell, note, answers] at u
      rcases u with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
    simp [this, home, next] at e
  · obtain ⟨w, e, s, c⟩ := log_of (l ++ [note 6 0 (.key ())]) (by simp [l, Runs, tell, note, answers])
      (by simp [l, tell, note, answers])
    have line : static.Line w (strictAt level) home ⟨(), next⟩ := by
      refine .next (h := home) (c' := 6) .first ⟨[], ?_⟩ (by simp [next])
        ⟨6, rfl, 0, [], by simp [s.started, l], by simp [s.noted, home]⟩
      cases strictAt level
      · exact ⟨1, by simp [home], 1, rfl, 0, by simp [s.started, l]⟩
      · simp [enough_home c, party, s.started, l, tell, note, answers]
    have t : ∀ x, static.Trivial w (w.Released 1) x ⟨(), next⟩ 0 level := fun x => by
      simp only [l] at s
      match level with
      | 0 => simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
          Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
          exists_or, or_imp, forall_and]; simp [next]
      | 1 | 2 => simp only [triv1, triv2, enough_next c]; simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
          Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
          exists_or, or_imp, forall_and]
      | 3 | 4 => simp only [triv3, triv4, enough_next c]; simp [triv0, triv1, triv2, triv3, triv4, enough_home c, honest_static c, Log.Approved, Log.Answered, Log.Released,
          Log.Echoed, party, s.started, s.noted, tell, note, answers, issue, ask_eq, sets, and_assoc, or_and_right, and_or_left,
          exists_or, or_imp, forall_and]; simp +contextual
    simp only [ways, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · rw [Model.unapproved, forged_at e, if_neg fun u => u.2 _ line ((t false).mono _ _ fun _ _ v =>
        Log.Answered.approved _ (Log.Released.answered _ v))]
    · rw [Model.unanswered, forged_at e, if_neg fun u => u.2 _ line ((t true).mono _ _ fun _ _ v => Log.Released.answered _ v)]
    · rw [Model.unreleased, forged_at e, if_neg fun u => u.2 1 _ line (t true)]

theorem clone : Clone := by
  have key : ∀ C : Finset ℕ, Runs False C [] (answers 2 (ask {1, 2, 3}) ++ answers 3 (ask {1, 2, 3})) → C ⊆ {0} →
      chance static (static.unapproved 1) (answers 2 (ask {1, 2, 3}) ++ answers 3 (ask {1, 2, 3})) forgery C =
        if 0 ∈ C then 0 else 1 := fun C r hC => by
    have s := shows_static C _ r
    obtain ⟨w, e⟩ : ∃ w, last static C (answers 2 (ask {1, 2, 3}) ++ answers 3 (ask {1, 2, 3})) = w := ⟨_, rfl⟩
    rw [e] at s
    have no : ∀ i, i ≠ 0 → i ∉ C := fun i hi u => hi (by simpa using hC u)
    have hon : ∀ h c, static.Honest w h c ↔ c ≠ 0 ∧ ¬ (c = 1 ∧ 0 ∈ C) := fun h c => by
      simp only [Model.Honest, party, s.corrupt, Model.static]
      by_cases c = 0 <;> simp [*, tell, note, answers]
    have st := still static below (w := w) (h := home) (.inl rfl) (by
      simp only [Model.Fit, hon]
      by_cases 0 ∈ C <;> simp [*, home, Model.static, filter_insert, filter_singleton])
      (by simp [s.started, tell, note, answers]) (strictAt 1)
    rw [Model.unapproved, forged_at e]
    simp only [forgery, Model.New, st.1, st.2, forall_eq, true_and, triv1, Model.Enough, hon]
    by_cases 0 ∈ C <;>
      simp [*, home, filter_insert, filter_singleton, Log.Approved, party, s.started, tell, note, answers]
  exact ⟨by rw [key _ (by simp [Runs, tell, note, answers, issue]) (by simp)]; simp, by rw [key _ (by simp [Runs, tell, note, answers, issue]) (by simp)]; simp⟩

theorem erasure : Erasure := by
  intro level l
  have r : ∀ h, Runs True ∅ [] (l h) := fun h => by simp [l, Runs, note]
  have s : ∀ h, ∃ w, last roaming ∅ (l h) = w ∧ Shows w ∅ (l h) := fun h =>
    ⟨_, rfl, shows roaming True (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) ∅ _ (r h)⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨w, e, s⟩ := s home
    have fit : roaming.Fit w home := by
      simp only [Model.Fit, Model.Honest, party, s.corrupt, s.noted]
      simp [l, note, home, Model.roaming, Model.adaptive, Model.static, filter_insert, filter_singleton]
    have hA := fun b => not_agreed_of_fit roaming _ (fun _ _ h => h.1) fit (by simp [s.started, l, tell, note]) b
    rw [Model.unapproved, forged_at e]
    exact if_pos ⟨protects_of _ _ (.inl rfl) fit (hA _), new_of roaming _ (fun _ _ h => h.1) fit (hA _)
      (by simp [Log.Approved, party, s.started, l, tell, note]) _⟩
  · obtain ⟨w, e, s⟩ := s ⟨(), next⟩
    rw [Model.unapproved, forged_at e]
    refine if_neg fun u => ?_
    have : roaming.Fit w home := u.1.2 home .first
    simp only [Model.Fit, Model.Honest, party, s.corrupt, s.noted] at this
    simp [l, note, next, home, Model.roaming, Model.adaptive, Model.static, filter_insert, filter_singleton] at this
  · have s := shows adaptive True (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) ∅ _ (r home)
    obtain ⟨w, e⟩ : ∃ w, last adaptive ∅ (l home) = w := ⟨_, rfl⟩
    rw [e] at s
    rw [Model.unapproved, forged_at e]
    refine if_neg fun u => ?_
    have : adaptive.Fit w home := u.1.2 home .first
    simp only [Model.Fit, Model.Honest, party, s.corrupt, s.noted] at this
    simp [l, note, home, Model.adaptive, Model.static, filter_insert, filter_singleton] at this
end Common.Threshold.Steps
