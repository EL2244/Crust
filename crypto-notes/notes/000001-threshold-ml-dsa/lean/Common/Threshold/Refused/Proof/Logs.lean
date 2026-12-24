import Common.Threshold.Refused.Statement
import Common.Threshold.Proof.Simulate
/-! # Logs without refused commands -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Finset Function Common Common.Threshold
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} {M : Model S} {w : Log S} {no : S.Out}

theorem mem_heeded {e} : e ∈ (w.heeded no).events ↔ e ∈ w.events ∧ ¬ e.Refused no := by simp [Log.heeded]
theorem heeded_add (e) : (w.add e).heeded no = if e.Refused no then w.heeded no else (w.heeded no).add e := by
  by_cases h : e.Refused no <;> simp [Log.heeded, Log.add, h]
theorem corrupt_heeded : (w.heeded no).Corrupt = w.Corrupt :=
  funext fun _ => propext (mem_heeded.trans (and_iff_left id))
theorem started_of_heeded {i run t} : (w.heeded no).Started i run t → w.Started i run t :=
  fun ⟨o, n, m⟩ => ⟨o, n, (mem_heeded.1 m).1⟩
theorem started_heeded {i run t} (h : ∀ a b c, t ≠ .reshare a b c) : (w.heeded no).Started i run t ↔ w.Started i run t :=
  ⟨started_of_heeded, fun ⟨o, n, m⟩ => ⟨o, n, mem_heeded.2 ⟨m, by
    cases t with
    | reshare a b c => exact absurd rfl (h a b c)
    | _ => exact id⟩⟩⟩
theorem started_keygen {i run c a} : (w.heeded no).Started i run (.keygen c a) ↔ w.Started i run (.keygen c a) :=
  started_heeded fun _ _ _ => nofun
theorem started_sign {i run r} : (w.heeded no).Started i run (.sign r) ↔ w.Started i run (.sign r) :=
  started_heeded fun _ _ _ => nofun
theorem noted_heeded : (w.heeded no).Noted = w.Noted := by
  funext i run y
  refine propext ⟨fun ⟨x, o, n, m, u⟩ => ⟨x, o, n, (mem_heeded.1 m).1, u⟩, fun ⟨x, o, n, m, u⟩ => ⟨x, o, n, mem_heeded.2 ⟨m, fun r => ?_⟩, u⟩⟩
  rcases x with (_ | _ | _ | _ | _) | _
  all_goals first | exact r | (rw [r.2] at u; cases u)
theorem party_heeded : (w.heeded no).Party = w.Party := rfl
theorem honest_heeded : M.Honest (w.heeded no) = M.Honest w := by
  funext h c; simp only [Model.Honest, party_heeded, corrupt_heeded, noted_heeded]
theorem fit_heeded : M.Fit (w.heeded no) = M.Fit w := by funext h; simp only [Model.Fit, honest_heeded]
theorem enough_heeded : M.Enough (w.heeded no) = M.Enough w := by funext h P; simp only [Model.Enough, honest_heeded]
theorem born_heeded : (w.heeded no).Born = w.Born := by
  funext h
  simp only [Log.Born, party_heeded, noted_heeded, started_keygen]
  rfl
theorem approved_heeded : (w.heeded no).Approved = w.Approved := by
  funext c r; simp only [Log.Approved, party_heeded, started_sign]
theorem released_heeded : (w.heeded no).Released = w.Released := by
  funext y c r; simp only [Log.Released, party_heeded, noted_heeded, started_sign]
theorem answered_heeded : (w.heeded no).Answered = w.Answered := by
  funext c r; simp only [Log.Answered, released_heeded]
theorem echoed_heeded : (w.heeded no).Echoed = w.Echoed := by
  funext c r; simp only [Log.Echoed, party_heeded, noted_heeded]
theorem trivial_heeded : M.Trivial (w.heeded no) = M.Trivial w := by
  funext did exact h m
  simp only [Model.Trivial, honest_heeded, enough_heeded, answered_heeded, echoed_heeded]
theorem agreed_of_heeded {strict h new} : M.Agreed (w.heeded no) strict h new → M.Agreed w strict h new := by
  rintro ⟨aux, a⟩
  refine ⟨aux, ?_⟩
  cases strict
  · obtain ⟨c, m, i, e, run, s⟩ := a
    exact ⟨c, m, i, e, run, started_of_heeded s⟩
  · rw [if_pos rfl, enough_heeded] at a
    exact a.trans (card_le_card fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1, (mem_filter.1 hc).2.imp_left
      fun ⟨i, e, run, s⟩ => ⟨i, e, run, started_of_heeded s⟩⟩)
theorem reach_of_heeded {strict h h'} (r : M.Reach (w.heeded no) strict h h') : M.Reach w strict h h' := by
  induction r with
  | first => exact .first
  | next _ a ih => exact .next ih (agreed_of_heeded a)
theorem line_of_heeded {strict h h'} (r : M.Line (w.heeded no) strict h h') : M.Line w strict h h' := by
  induction r with
  | first => exact .first
  | next _ a m p ih =>
    obtain ⟨i, e, run, aux, s, n⟩ := p
    exact .next ih (agreed_of_heeded a) m ⟨i, e, run, aux, started_of_heeded s, noted_heeded ▸ n⟩
theorem protects_heeded {strict h} (p : M.Protects w strict h) : M.Protects (w.heeded no) strict h :=
  ⟨by rw [born_heeded]; exact p.1, fun h' r => by rw [fit_heeded]; exact p.2 h' (reach_of_heeded r)⟩
theorem new_heeded {did exact level f} (n : M.New w did exact level f) : M.New (w.heeded no) did exact level f :=
  fun h l => by rw [trivial_heeded]; exact n h (line_of_heeded l)

/-- A goal that each state of the game meets at most as often as another. -/
theorem adv_le {win win' : Goal S α} (h : ∀ a g, (win a g).Le (win' a g)) (E C A) : M.adv E C win A ≤ M.adv E C win' A :=
  Prog.Le.pr E (Prog.Le.bind fun r => h r.1 r.2)
theorem forged_le (level) {P : Log S → Forgery τ → Prop} (h : ∀ w f, P w f → P (w.heeded no) f) (E C A) :
    M.adv E C (M.forged level P) A ≤ M.adv E C ((M.forged level P).heeded no) A := by
  refine adv_le (fun f g => ?_) E C A
  simp only [Goal.heeded, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind]
  exact Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_heeded b⟩, h _ _ c⟩
theorem stricter : Stricter := fun τ O RO S M no => by
  refine ⟨fun w strict h => ⟨protects_heeded, fun _ => line_of_heeded⟩, fun E C level => ⟨fun win m A => ?_, fun K A => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact forged_le level (fun w f n => by rw [approved_heeded]; exact new_heeded n) E C A
    · exact forged_le level (fun w f n => by rw [answered_heeded]; exact new_heeded n) E C A
    · exact forged_le level (fun w f n y => by rw [released_heeded]; exact new_heeded (n y)) E C A
  · refine adv_le (fun ⟨f, s⟩ g => ?_) E C A
    simp only [Goal.heeded, Model.strong, Model.valid, LawfulMonad.bind_assoc, pure_bind]
    exact Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.bind fun _ => Prog.Le.ret
      fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, protects_heeded b⟩, c.imp_left fun n => by rw [released_heeded]; exact new_heeded n⟩

/-- A property of the state of the game that holds at the start and that each answer keeps holds after each play. -/
theorem leaves_play {C} {I : Config S → Prop} (start : Leaves (fun d => I ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩) S.setup)
    (move : ∀ x g, I g → Leaves (fun r => I r.2) (M.answer x g)) (A : Adversary S α) : Leaves (fun r => I r.2) (M.play C A) :=
  Leaves.bind start fun _ h => Leaves.serve _ move _ _ h
/-- It holds in each state that a play attains. -/
theorem of_attains {C} {I : Config S → Prop} (start : Leaves (fun d => I ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩) S.setup)
    (move : ∀ x g, I g → Leaves (fun r => I r.2) (M.answer x g)) {g} (h : M.Attains C g) : I g := by
  obtain ⟨A, h⟩ := h
  exact by_contra fun n => h ((leaves_play start move A).mono fun r a e => n (e ▸ a))
/-- Each logged command to reshare was refused. -/
def AllRefused (no : S.Out) (w : Log S) : Prop := ∀ i run h new aux o n, .step i run (.inl (.reshare h new aux)) o n ∈ w.events → o = no ∧ n = []
theorem allRefused_answer (never : S.NeverReshares no) (x g) (h : AllRefused no g.log) :
    Leaves (fun r => AllRefused no r.2.log) (M.answer x g) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> rw [Model.answer]
  · exact fun _ => h
  · split_ifs
    swap; · exact h
    intro c
    have : Leaves (fun r => ∀ a b d, x = .inl (.reshare a b d) → r.1.1 = (no, []))
        ((S.step i run x c (g.state i)).serve (S.link g.log.Corrupt i) g.shared) := by
      rcases x with (_ | ⟨a, b, d⟩ | _ | _ | _) | _
      case inl.reshare => rw [never]; exact fun _ _ _ _ => rfl
      all_goals exact Leaves.of_forall (fun _ _ _ _ e => by cases e) _
    show Leaves _ ((S.step i run x c (g.state i)).serve (S.link g.log.Corrupt i) g.shared >>= _)
    refine Leaves.bind this fun r u j run' a b d o n m => ?_
    rcases List.mem_cons.1 m with e | m
    · obtain ⟨-, -, e', rfl, rfl⟩ := Event.step.inj e
      exact Prod.ext_iff.1 (u a b d e'.symm)
    · exact h _ _ _ _ _ _ _ m
  · split_ifs
    · exact fun _ _ _ _ _ _ _ m => h _ _ _ _ _ _ _ ((List.mem_cons.1 m).resolve_left nofun)
    · exact h
  · split_ifs
    · exact Leaves.map _ (Leaves.of_forall (fun _ => h) _)
    · exact h
theorem AllRefused.none (h : AllRefused no w) {i run a b d} : ¬ (w.heeded no).Started i run (.reshare a b d) :=
  fun ⟨_, _, m⟩ => (mem_heeded.1 m).2 (h _ _ _ _ _ _ _ (mem_heeded.1 m).1)
theorem plain : Plain := fun τ O α RO S M no C never => by
  refine ⟨fun a b g _ => ⟨fun i run h new aux c _ _ => ?_, fun _ _ _ _ _ _ _ n => absurd trivial n, a _, b _⟩, fun A => ?_⟩
  · rw [Config.step, never]; rfl
  refine (leaves_play (I := fun g => AllRefused no g.log) (Leaves.of_forall (fun _ _ _ _ _ _ _ _ m => ?_) _)
    (allRefused_answer never) A).mono fun r u strict h => ⟨fun h' => ⟨fun l => ?_, fun e => e ▸ .first⟩, fun tol =>
      ⟨fun p => ⟨born_heeded ▸ p.1, fit_heeded ▸ p.2 h .first⟩, fun ⟨b, f⟩ => ⟨by rw [born_heeded]; exact b, fun h' l => ?_⟩⟩⟩
  · simp at m
  · cases l with
    | first => rfl
    | next _ _ _ p => obtain ⟨_, _, _, _, s, _⟩ := p; exact absurd s u.none
  · rw [fit_heeded]
    induction l with
    | first => exact f
    | next _ a ih =>
      obtain ⟨aux, a⟩ := a
      cases strict
      · obtain ⟨_, _, _, _, _, s⟩ := a; exact absurd s u.none
      · rw [if_pos rfl, enough_heeded] at a
        refine absurd (a.trans (card_le_card fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).1, (mem_filter.1 hc).2.resolve_left
          fun ⟨_, _, _, s⟩ => u.none s⟩)) (tol _ _ ih).not_ge
end Common.Threshold.Refused.Proof
