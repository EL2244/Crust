import OutsideTables.Proof.Engine.Over.SimLate
import MoulinTables.Proof.Engine.Join

/-! # The steps joined -/
noncomputable section
namespace OutsideTables.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Kernel
open scoped ENNReal
attribute [local instance] MoulinTables.Run.exactDraws

omit [Draws] in
/-- Two hosts that agree until the first state is bad. A test that is zero at bad ends is at most the test beside the second host. -/
theorem until_bad {Q σ τ α : Type} {A : Q → Type} {h : (x : Q) → σ → PMF (A x × σ)} {h' : (x : Q) → τ → PMF (A x × τ)} {R : σ → τ → Prop} {bad : σ → Prop}
    (step : ∀ x s t, R s t → Coupled (fun a b => bad a.2 ∨ a.1 = b.1 ∧ R a.2 b.2) 1 0 (h x s) (h' x t))
    (stays : ∀ x s, bad s → ∀ r ∈ (h x s).support, bad r.2) {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (one : ∀ a, φ a ≤ 1)
    (zero : ∀ a, bad a.2 → φ a = 0) (le : ∀ a s t, R s t → φ (a, s) ≤ φ' (a, t)) (D : Prog Q A α) :
    ∀ s t, R s t → mean (lawWith h D s) φ ≤ mean (lawWith h' D t) φ' := by
  induction D with
  | ret a => intro s t r; simpa only [lawWith, mean_pure] using le a s t r
  | draw l k ih => intro s t r; simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r
    simp only [lawWith, mean_bind]
    have := step x s t r (fun a => mean (lawWith h (k a.1) a.2) φ) (fun b => mean (lawWith h' (k b.1) b.2) φ') (fun _ => mean_le_one _ one) (by
      rintro ⟨a, s'⟩ ⟨b, t'⟩ (e | ⟨rfl, e⟩)
      · exact (mean_le _ fun y hy => (zero y (lawWith_inv (Inv := bad) stays _ e y hy)).le).trans zero_le
      · exact ih a s' t' e)
    rwa [one_mul, add_zero] at this

variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {Cs : Finset p.Holder} {cap : ℕ}
variable (X : F.Rules C C') (g : (z : Z F C C') → ZV F C C' z)
/-- The relation holds at the start. -/
theorem rel_first (key : Key) : Rel X g key firstLeft firstRight := by
  have sound (s : Pair) : Sound X s (first fun _ => (default, 0)) fun _ => none := by
    constructor
    case even => exact fun P rid => by rw [Frame.under, dif_pos ⟨P⟩]; rfl
    all_goals simp [first]
  refine ⟨rfl, rfl, rfl, sound _, sound _, ?_, ?_, ?_, ?_⟩
  · constructor <;> simp [firstLeft, firstRight, first, StandRel]
  · constructor <;> simp [firstLeft, first]
  · constructor <;> simp [firstLeft, firstRight]
  · constructor <;> simp [firstLeft, firstRight]
omit [Draws] in
theorem file_clash {s : F.Home} (h : s.clash) (rid o) : (s.file rid o).clash := by
  unfold Home.file; dsimp only; split
  exacts [h, .inl h]
/-- A clash stays. -/
theorem turn_clash (key) (x : Move' F C C') (s : F.Home) (h : s.clash) :
    Leaves (fun r => r.2.clash) (trimmed Cs cap true (F.runPorts C C') key 0 x s) := by
  have w (y s') (h' : s'.clash) : Leaves (fun r => r.2.clash) (wired C C' Cs cap key y s' : F.Code (F.setting C C').Both (Both.Ans _) _) := by
    rw [wired_eq]; exact leaves_map (leaves_all _ fun _ => h')
  cases x with
  | key named ring =>
    refine leaves_bind (w _ s h) fun r e => ?_
    dsimp only; split
    exacts [leaves_bind (leaves_true _) fun _ _ => e, e]
  | fix k => exact leaves_ite h (leaves_map (leaves_all _ fun _ => h))
  | read rid => exact h
  | draw a => exact leaves_ite h (leaves_map (leaves_all _ fun _ => by dsimp only; split_ifs <;> exact h))
  | start a x => exact leaves_ite (leaves_map (leaves_all _ fun b => by dsimp only; split; exacts [file_clash (by exact h) _ _, h])) h
  | hand a n ν =>
    simp only [trimmed, turnBy]
    cases s.runs a n with
    | none => exact h
    | some r =>
      refine leaves_ite h (leaves_bind (leaves_true _) fun out _ => ?_)
      cases out with
      | none => exact h
      | some out => exact leaves_ite (leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => h)) h
  | join j o => exact leaves_ite h (leaves_bind (leaves_true _) fun rid _ => leaves_map (w _ _ (file_clash h _ _)))
  | late x =>
    by_cases he : ∃ a S, x = .enrol a S
    · obtain ⟨a, S, rfl⟩ := he
      simp only [trimmed, if_true]
      exact leaves_ite (leaves_bind (leaves_true _) fun _ _ => leaves_map (leaves_all _ fun _ => h)) h
    · rw [trimmed_late he]; exact leaves_ite (w _ s h) h
  | engine z => exact leaves_map (leaves_all _ fun _ => h)
theorem late_clash (key) (x : Move' F C C') (s : Left F C C') (h : s.1.clash) : Leaves (fun r => r.2.1.clash) (lateLeft Cs cap X key x s) := by
  have l (y) : Leaves (fun r => r.2.1.clash) (left Cs cap X true key 0 y (s.1, s.2.1)) := leaves_map (leaves_serve (turn_clash key y s.1 h) _ _)
  cases x
  case fix => exact h
  case read rid => exact leaves_ite (leaves_map (leaves_mono (Touch.touch_home s rid) fun _ e => e ▸ h)) h
  case start j x =>
    refine leaves_bind (l (.start j x)) fun r e => ?_
    split
    exacts [leaves_map (leaves_mono (Touch.touch_home _ _) fun _ d => d ▸ e), e]
  all_goals exact leaves_map (l _)

theorem stepSim_of (a : SimSmall) (b : SimTouch) (c : SimEngine) (d : SimHand) (e : SimLate) : StepSim := by
  intro p F C C' Cs cap X P ε ε' g G
  have all (key) (x : Move' F C C') : Agree Cs cap X g key x := by
    cases x
    case read | start => exact b p F C C' Cs cap X g key ε ε' _ G trivial
    case engine => exact c p F C C' Cs cap X g key ε ε' _ G trivial
    case hand => exact d p F C C' Cs cap X g key ε ε' _ G trivial
    case join | late => exact e p F C C' Cs cap X g key ε ε' _ G trivial
    all_goals exact a p F C C' Cs cap X g key ε ε' _ G trivial
  rw [gameLL, gameR, fixed_bind, fixed_bind, fixed_sample, ← mean_ind_true, ← mean_ind_true, mean_bind, mean_bind]
  refine mean_mono _ fun key _ => ?_
  rw [fixed_bind, fixed_bind, fixed_sample, mean_bind, mean_bind]
  refine mean_mono _ fun w _ => ?_
  rw [whole_eq, whole_eq, fixed_bind, fixed_bind, MoulinTables.Run.fixed_served, MoulinTables.Run.fixed_served, mean_bind, mean_bind]
  refine until_bad (R := Rel X g key) (bad := (·.1.clash)) ?_ ?_ (fun r => mean_le_one _ ind_le_one) (fun r h => ?_) (fun m l r R => ?_) (P w) _ _ (rel_first X g key)
  · rintro (z | x) l r R
    · simp only [Over.host, fixed_map]
      exact Coupled.map ((Coupled.refl _).mono (fun a b e => Or.inr ⟨e, R⟩) le_rfl le_rfl)
    · exact all key x l r R
  · rintro (z | x) s h
    · exact Touch.fixed_leaves g (leaves_map (leaves_all _ fun _ => h))
    · exact Touch.fixed_leaves g (late_clash X key x s h)
  · simp only [Over.last, fixed_bind, fixed_pure, mean_bind, mean_pure]
    exact le_antisymm (mean_le _ fun _ _ => (ind_neg fun y => y.1 h).le) zero_le
  · have k : l.1.desk.book.key = r.2.1.book.key ∧ l.1.desk.book.signed = r.2.1.book.signed := by rw [R.desks.book]; exact ⟨rfl, rfl⟩
    simp only [Over.last, fixed_bind, fixed_pure, mean_bind, mean_pure, k.1, k.2]
    exact mean_mono _ fun _ _ => ind_mono fun y => y.2

omit [Draws] in
instance (z : Z F C C') : Countable (ZV F C C' z) := by
  rcases z with (z | z) | z
  · cases z <;> exact Finite.to_countable
  · exact Finite.to_countable
  · cases z
    case oracle z => cases z <;> exact Finite.to_countable
    all_goals exact Finite.to_countable
/-- A win is a clash, or a forgery with no clash. -/
theorem split_win (P : Draws.W → F.RunPlayer C C' (Bytes × Sig)) : fixed g (gameL Cs cap X true Or P) True ≤
    fixed g (gameL Cs cap X true (fun c y => ¬ c ∧ y) P) True + fixed g (gameL Cs cap X true (fun c _ => c) P) True := by
  simp only [gameL, whole_eq, Over.last, fixed_bind, fixed_sample, fixed_pure, ← mean_ind_true, mean_bind, mean_pure, ← mean_add]
  refine mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun r _ => mean_mono _ fun y _ => ?_
  by_cases h : r.2.1.clash
  · exact ind_le_one _ |>.trans ((ind_pos h).symm.le.trans le_add_self)
  · exact (ind_mono fun e => ⟨h, e.resolve_left h⟩).trans le_self_add

theorem over_by (n : Normal) (t : StepTrim) (l : StepLate) (c : StepClash) (s : StepSim) {X : F.Rules C C'} (P : Draws.W → F.RunPlayer C C' (Bytes × Sig))
    {k m ε ε'} (J : Joined Cs X k ε ε') (hP : ∀ w, Names (P w) m) :
    onRunsBy Cs cap X P ≤ Pr (gameBy C C'.1 Cs cap fun w => Frame.translate X (P w)) + m ^ 2 / Fintype.card F.Dg := by
  obtain ⟨e₁, e₂⟩ := n p F C C' Cs cap X P
  have z (g : (z : Z F C C') → ZV F C C' z) : fixed g (pure False : O F C C' Prop) True = 0 := by
    rw [fixed_pure]; exact PMF.pure_apply_of_ne _ _ (by simp)
  have z' : lazy ν (pure False : O F C C' Prop) (fun _ => none) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have a := Whole.lift ν (gameL Cs cap X false Or P) (gameL Cs cap X true (fun c y => ¬ c ∧ y) P) (gameL Cs cap X true (fun c _ => c) P) (pure False) 1 0
    fun g => by simpa [z, t p F C C' Cs cap X P Or g] using split_win X g P
  have b := Whole.lift ν (gameLL Cs cap X (fun c y => ¬ c ∧ y) P) (gameR Cs cap X P) (pure False) (pure False) 1 0 fun g => by
    simpa [z] using s p F C C' Cs cap X P ε ε' g ⟨J.layer.ok, J.layer.rings, J.frame, J.rules, J.layer.sub⟩
  simp only [z', add_zero, one_mul] at a b
  have d := a.trans (add_le_add ((l p F C C' Cs cap X P _).trans b) (c p F C C' Cs cap X P m hP))
  rw [e₁, e₂, ← ENNReal.toReal_ofReal (r := m ^ 2 / Fintype.card F.Dg) (by positivity), ← ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) d

end OutsideTables.Run
