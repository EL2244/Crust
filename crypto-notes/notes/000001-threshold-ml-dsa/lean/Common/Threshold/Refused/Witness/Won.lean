import Common.Threshold.Refused.Witness.Controls
/-! # The stricter game is won after a refused command, and a forecast that reads the log -/
noncomputable section
namespace Common.Threshold.Refused.Witness
open Classical Finset Function
open scoped ENNReal
variable {step : Command toy ⊕ Unit → Bool × Bool → Option Bool × Bool × Bool}
  {al : Log (scheme step) → Bool → ℕ → Command toy ⊕ Unit → Prop} {g : Config (scheme step)}

theorem val_unapproved (level) (w : Log (scheme step)) (s z) : val ((ruled al).unapproved level ⟨home, (), ()⟩ ⟨w, s, z⟩) =
    if (ruled al).Protects w (strictAt level) home ∧ (ruled al).New w w.Approved false level ⟨home, (), ()⟩ then 1 else 0 :=
  (val_ret ((True ∧ _) ∧ _)).trans (by simp only [true_and])
/-- A chance that is the same for all bits. -/
theorem adv_const {α} {M : Model (scheme step)} {win : Goal _ α} {C A} {c : ℝ≥0∞}
    (h : ∀ b, rest M win (A (seen C b)) (start step C b) = c) : M.adv .closed C win A = c.toReal := by
  rw [adv_eq]
  simp [h, ← mul_assoc, ENNReal.inv_mul_cancel]
/-- The first move of the spoiler. -/
theorem told_first {α} {win : Goal _ α} (b) (a : α) :
    rest (ruled fun _ _ _ _ => True) win (send true (.inl leave) >>= fun _ => pure a) (start step {false} b) =
      val (win a (next (start step {false} b) true 0 (.inl leave))) :=
  rest_runs (i := true) (run := 0) (x := .inl leave)
    ⟨by simp [start_corrupt], trivial, fun _ _ => start_started _ _ _ _ _⟩ _
theorem lost_first (b) : Lost (next (start step {false} b) true 0 (.inl leave)).log :=
  lost_of ⟨_, next_started ..⟩ (.inl (next_corrupt.2 ((start_corrupt _ _ _).2 (by simp))))
/-- With no command in the log and one honest machine, a forgery counts at each level. -/
theorem counts_clean {w : Log (scheme step)} (hi : ¬ w.Corrupt true) (none' : ∀ j run t, ¬ w.Started j run t) (level) :
    (ruled al).Protects w (strictAt level) home ∧ (ruled al).New w w.Approved false level ⟨home, (), ()⟩ := by
  refine ⟨protects hi (fun _ _ _ _ _ _ _ => none' _ _ _) fun _ _ _ _ _ _ => none' _ _ _, fun h l => ?_⟩
  obtain rfl : h = home := by
    cases l with
    | first => rfl
    | next _ _ _ u => obtain ⟨_, -, _, _, u, -⟩ := u; exact (none' _ _ _ u).elim
  have no (c r) : ¬ w.Approved c r := fun ⟨_, _, _, u⟩ => none' _ _ _ u
  fin_cases level
  · exact fun ⟨_, _, _, _, u⟩ => no _ _ u
  · exact not_enough hi fun ⟨_, _, u⟩ => no _ _ u
  · exact fun ⟨_, _, u⟩ => not_enough hi (no _ _) u
  · exact fun ⟨_, _, u, _⟩ => not_enough hi (no _ _) u
  · exact fun ⟨_, _, u, _⟩ => not_enough hi (no _ _) u
theorem won : Won := by
  have met : (static deaf).Foretold { no := none } {false} :=
    (plain _ _ Unit _ (scheme deaf) (static deaf) none {false} fun _ _ _ _ _ _ _ => rfl).1 (fun _ _ _ _ u => u) fun _ _ u => u
  refine ⟨met, fun level => ?_⟩
  have strict : (static deaf).adv .closed {false} (((static deaf).unapproved level).heeded none) spoiler = 1 := by
    refine adv_const (c := 1) fun b => (told_first b _).trans ((val_unapproved ..).trans (if_pos (counts_clean ?_ ?_ _)))
    · exact fun u => by simpa [start_corrupt] using next_corrupt.1 (mem_heeded.1 u).1
    · rintro j run t ⟨o, n, m⟩
      obtain ⟨m, no⟩ := mem_heeded.1 m
      rcases List.mem_cons.1 m with m | m
      · cases m; exact no ⟨rfl, rfl⟩
      · exact start_started _ _ _ _ _ ⟨o, n, m⟩
  refine ⟨adv_const (c := 0) fun b => (told_first b _).trans ((val_unapproved ..).trans (if_neg fun u => ?_)), strict,
    (exact _ _ _ _ _ _ _ _ met ..).symm.trans strict⟩
  exact (lost_first b).not_protects _ ⟨_, _, next_started ..⟩ u.1

/-! ## A forecast that reads the log -/
theorem of_attains {C} (I : Config (scheme step) → Prop) (first : ∀ b, I (start step C b))
    (move : ∀ g i run x, I g → I (next g i run x)) (h : (ruled al).Attains C g) : I g := by
  obtain ⟨A, h⟩ := h
  by_contra no
  refine h (Threshold.Witness.leaves_mono (P := fun r => I r.2) _ (fun b => ?_) fun r u e => no (e ▸ u))
  refine Threshold.Witness.leaves_serve _ I (fun x g u => ?_) _ _ (first b)
  rcases x with z | ⟨i, run, x⟩ | i | ⟨_, z⟩
  · exact z.elim
  · rw [answer_step]
    split_ifs
    exacts [fun _ => move _ _ _ _ u, u]
  · rw [answer_corrupt]; exact u
  · exact z.elim
theorem step_eq (i run x) : g.step i run x () = pure ((((step x (g.state i)).1, []), (step x (g.state i)).2), g.shared) := rfl
/-- The flag is up exactly if the machine was told to reshare. -/
def Flagged (g : Config (scheme once)) : Prop :=
  ∀ i, (g.state i).2 = true ↔ ∃ run h new aux, g.log.Started i run (.reshare h new aux)
theorem started_next {i j run run' x t} :
    (next g i run x).log.Started j run' t ↔ (j = i ∧ run' = run ∧ .inl t = x) ∨ g.log.Started j run' t :=
  ⟨fun ⟨o, n, m⟩ => (List.mem_cons.1 m).imp (fun e => let ⟨a, b, c, _⟩ := Event.step.inj e; ⟨a, b, c⟩) fun m => ⟨o, n, m⟩,
    fun u => u.elim (fun ⟨a, b, c⟩ => by subst a b c; exact next_started ..) fun ⟨o, n, m⟩ => ⟨o, n, .tail _ m⟩⟩
theorem flagged_next (g i run x) (h : Flagged g) : Flagged (next g i run x) := fun j => by
  simp only [started_next]
  by_cases e : j = i
  · subst e
    rw [next_state]
    have := h j
    rcases x with (_ | ⟨h', new, aux⟩ | _ | _ | _) | _
    case inl.reshare =>
      refine iff_of_true ?_ ⟨run, h', new, aux, .inl ⟨rfl, rfl, rfl⟩⟩
      rcases g.state j with ⟨b, _ | _⟩ <;> rfl
    all_goals simpa [once] using this
  · rw [next_other e]; simpa [e] using h j
theorem forecast : Forecast := by
  refine ⟨fun C g u => ?_, fun told h => ?_, adv_const (c := 0) fun b => (told_first b _).trans ?_⟩
  · have f : Flagged g := of_attains (al := fun _ _ _ _ => True) Flagged
      (fun b i => by simp [start_started]; rfl) flagged_next u
    refine ⟨fun i run h new aux _ _ t => ?_, fun i run h new aux _ _ t => ?_, fun _ _ _ u => u, fun _ u => u⟩ <;>
      rw [step_eq]
    · have := (f i).2 t
      revert this
      rcases g.state i with ⟨b, _ | _⟩
      · nofun
      · exact fun _ => rfl
    · have := mt (f i).1 t
      revert this
      rcases g.state i with ⟨b, _ | _⟩
      · exact fun _ => nofun
      · exact fun u => (u rfl).elim
  · let g := start once {false} fun _ => false
    have c : ¬ g.log.Corrupt true := by simp [g, start_corrupt]
    have a₀ : (static once).Attains {false} g := ⟨fun _ => .ret (), fun u => u (fun _ => false) rfl⟩
    have a₁ : (static once).Attains {false} (next g true 0 (.inl leave)) := by
      refine ⟨fun _ => .ask (.step true 0 (.inl leave)) fun _ => .ret (), fun u => ?_⟩
      have v : Leaves _ (((ruled fun _ _ _ _ => True).answer (.step true 0 (.inl leave)) g).bind _) := u fun _ => false
      rw [answer_step, if_pos ⟨c, trivial, fun _ _ => start_started _ _ _ _ _⟩] at v
      exact v () rfl
    by_cases t : told true 1 home ⟨0, ∅, 0⟩ ()
    · have := (h _ a₀).refuses true 1 _ _ _ () c t
      rw [step_eq] at this
      cases this
    · have := (h _ a₁).accepts true 1 _ _ _ () (mt next_corrupt.1 c) t
      rw [step_eq, next_state] at this
      exact this rfl
  · refine (val_unapproved ..).trans (if_neg fun u => Lost.not_strict (fun i => ?_) u.1)
    cases i
    · exact .inl (mem_heeded.2 ⟨next_corrupt.2 ((start_corrupt _ _ _).2 (by simp)), id⟩)
    · exact .inr ⟨0, some true, [], mem_heeded.2 ⟨.head _, nofun⟩⟩
end Common.Threshold.Refused.Witness
