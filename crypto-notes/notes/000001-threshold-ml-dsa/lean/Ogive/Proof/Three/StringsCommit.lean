import Ogive.Proof.Three.StringsBase
/-! # Uniform strings at Commit: calls off blocks, and Commit -/
noncomputable section
namespace Ogive.Three.Proof.StringsStep
open Classical Finset Function Common Common.Hop Three.Front BareStep
open scoped ENNReal
variable {Γ : Setting} {α : Type} {g : Table Γ} {s : All Γ} {T T' : Drawn Γ} {x : Op Γ}

/-- What the left side meets after a step from s that passes all checks. -/
def Follows (s : All Γ) (x : Op Γ) (r : x.Reply) (s' : All Γ) : Prop :=
  Keeps s s' ∧ BareStep.Grows s.2.2.1 s.2.2.2.1 s'.2.2.1 s'.2.2.2.1 ∧ Next bare s.1 s.2.1 s.2.2.1 s.2.2.2.1 x r s'.2.2.1 s'.2.2.2.1
/-- The values F₀ lie under F' wherever the right state is the lift of the left one. -/
def Under (g : Table Γ) (s : All Γ) (x : Op Γ) (F₀ F' : x.Reply × All Γ × Drawn Γ → ℝ≥0∞) : Prop := ∀ r s' T₁ t' T₂,
  (s'.2.2.2.1.Fine → Follows s x r s' → t' = lift g s' ∧ Filled s'.2.2.1 s'.2.2.2.1 T₁) → F₀ (r, s', T₁) ≤ F' (r, t', T₂)
theorem cut_left (td : Tidies) (st : Settles) (ty : Tidy bare s.2.2.1 s.2.2.2.1) {F F'} (W : Worth (Lost bare ·.1) (Won strung ·.1) (Rel g) F F') :
    ∃ F₀, avg (mixedHost bare CmtCell g x (s, T)) F ≤ avg (mixedHost bare CmtCell g x (s, T)) F₀ ∧ Under g s x F₀ F' := by
  let Q (y : x.Reply × All Γ) : Prop := y.2.2.2.2.1.Fine → Follows s x y.1 y.2 ∧ Tidy bare y.2.2.2.1 y.2.2.2.2.1
  have q : Leaves Q (host bare x s) := lv_mono (lv_and (lv_and (next_host bare x s) (keeps_host st (by decide) x ty)) (tidy_host td (by decide) x ty))
    fun y h f => ⟨⟨h.1.2, next_grows (h.1.1 f).2 f ((h.1.1 f).1.1 (by decide)), (h.1.1 f).2⟩, h.2 f⟩
  refine ⟨fun y => if Q (y.1, y.2.1) then F y else 0, ?_, fun r s' T₁ t' T₂ h => ?_⟩
  · rw [mixedHost, avg_map, avg_map]
    exact avg_le_avg fun y hy => le_of_eq (if_pos (leaves_onL _ q y hy)).symm
  · dsimp only; split_ifs with c
    · by_cases f : s'.2.2.2.1.Fine
      · exact W.rel _ _ _ ⟨(h f (c f).1).1, (c f).2, (h f (c f).1).2⟩
      · exact (W.lost _ (s', T₁) ((lost_iff (by decide) _).2 f)).trans_le zero_le
    · exact zero_le
theorem next_sent {v a x₀ r} {β β' : Books Γ} {e e'} (n : Next v a x₀ β e x r β' e') (f : e'.Fine) (h : ∀ i pid b K, x ≠ .commit i pid b K) : β'.sent = β.sent := by
  cases n with
  | dead d => exact (d f).elim
  | commit => exact (h _ _ _ _ rfl).elim
  | _ => rfl
/-- A step that keeps the records and the table keeps the relation. -/
theorem lift_same (ty : Tidy bare s.2.2.1 s.2.2.2.1) (fl : Filled s.2.2.1 s.2.2.2.1 T) {r s'} (f : Follows s x r s') (e : s'.2.2.1.sent = s.2.2.1.sent) :
    (s'.1, s'.2.1, setSent s'.2.2.1 (lifted g s.1.2 s.2.2.2.2 s.2.2.1), s'.2.2.2) = lift g s' ∧ Filled s'.2.2.1 s'.2.2.2.1 T :=
  ⟨by rw [lift, show lifted g s'.1.2 s'.2.2.2.2 s'.2.2.1 = _ from funext fun y => lifted_keeps (g := g) ty f.1 f.2.1.pools (congrFun e y)],
    fun i pid a K x h => fl.sent i pid a K x (e ▸ h), fun i pid a K h => (fl.read i pid a K h).trans_le (f.2.1.next _)⟩
theorem allowed_lift {β : Books Γ} {σ e} (h : ∀ i pid b K cm sum, x ≠ .open i pid b K cm sum) : Allowed (setSent β σ) e 2 x ↔ Allowed β e 2 x := by
  have p : Pre (setSent β σ) e x ↔ Pre β e x := by cases x <;> first | exact Iff.rfl | exact (h _ _ _ _ _ _ rfl).elim
  simp only [Allowed, p]; simp
theorem step_off (ty : Tidy bare s.2.2.1 s.2.2.2.1) (fl : Filled s.2.2.1 s.2.2.2.1 T) (f : s.2.2.2.1.Fine) (h : ¬ isBlock x) {F₀ F'} (u : Under g s x F₀ F') :
    avg (mixedHost bare CmtCell g x (s, T)) F₀ ≤ avg (mixedHost strung CmtCell g x (lift g s, T')) F' := by
  have off (v : Way) (m hv nm) (s) : Within (¬ CmtCell ·) (host v x s) := (spared_host m hv nm x s).mono fun _ k => k.2.resolve_left h
  have eq : host strung x (lift g s) = (fun y => (y.1, y.2.1, y.2.2.1, setSent y.2.2.2.1 (lifted g s.1.2 s.2.2.2.2 s.2.2.1), y.2.2.2.2)) <$> host bare x s := by
    have : answer strung s.1 s.2.1 x (setSent s.2.2.1 (lifted g s.1.2 s.2.2.2.2 s.2.2.1)) s.2.2.2.1 =
        after' (lifted g s.1.2 s.2.2.2.2 s.2.2.1) <$> answer bare s.1 s.2.1 x s.2.2.1 s.2.2.2.1 := by
      rw [answer_fine _ _ _ _ _ f, answer_fine _ _ _ _ _ f, map_ite, ← sent_step _ _ _ _ h]
      exact if_congr (allowed_lift fun _ _ _ _ _ _ e => h (e ▸ trivial)) rfl rfl
    rw [host_eq, host_eq, Functor.map_map]
    show _ <$> under _ _ _ (answer strung s.1 s.2.1 x (setSent s.2.2.1 _) s.2.2.2.1) = _
    rw [this, under_map, Functor.map_map]; rfl
  rw [mixedHost, mixedHost, onL_off _ (off bare rfl rfl rfl _), onL_off _ (off strung rfl rfl rfl _), eq, fixed_map, PMF.map_comp, PMF.map_comp, PMF.map_comp,
    avg_map, avg_map]
  exact avg_le_avg fun y _ => u _ _ _ _ _ fun fy fo => lift_same ty fl fo (next_sent fo.2.2 fy fun _ _ _ _ e => h (e ▸ trivial))

theorem avg_seq {β : Type} (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind p f φ

/-! ## Commit -/
section
variable {A : Mat} {w : Written Γ}
theorem clear_all (z : Ora .three Γ) : Clear CmtCell .late A z := fun _ => within_look id fun _ _ _ => id
theorem onT_run' {p : Three.Code Γ α} (h : NoDraw p) : onT true CmtCell .late A g w T (run p) = .pure ((Hop.eval (seen .late A g w) p, w), T) :=
  onT_run _ _ _ _ (only_of_noDraw h clear_all)
theorem onT_each {n : ℕ} {f : Fin n → C Γ α} {a : Fin n → α} (h : ∀ i, onT true CmtCell .late A g w T (f i) = .pure ((a i, w), T)) :
    onT true CmtCell .late A g w T (each n f) = .pure ((a, w), T) := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure ((x, w), T)) (funext fun i => i.elim0)
  | succ n ih =>
    simp only [each, onT_bind, h, PMF.pure_bind, ih fun i => h i.succ, onT_pure]
    exact congrArg (fun x => PMF.pure ((x, w), T)) (Fin.cons_self_tail a)
variable (g A w) in
/-- The values that a Commit reads. -/
def ownAt (P : Pool Γ) (pid : Hash) (a K : ℕ) (t : Fin 64) (c : Fin 3) : Option Γ.ρ.Value := if t.val < K ∧ c ≠ P.p + 1 then valueAt g A w P pid (a + t) c else some 0
theorem onT_own {v : Way} (hv : v.direct = false) {P : Pool Γ} {pid a K} : onT true CmtCell .late A g w T (each 64 fun t => each 3 fun c =>
    if t.val < K ∧ c ≠ P.p + 1 then drawnOf v A P.S pid P.toss (a + t) c else pure (some 0)) = .pure ((ownAt g A w P pid a K, w), T) :=
  onT_each fun t => onT_each fun c => by
    unfold ownAt; split_ifs
    · rw [drawnOf_eq hv]; exact onT_run' (noDraw_drawn _ _ _ _ _ _)
    · rfl
theorem part_own {P : Pool Γ} {pid a K} {t : Fin 64} (h : t.val < K) : Γ.ρ.part .three (fun c => (ownAt g A w P pid a K t c).getD 0) P.p = partAt g A w P pid a t :=
  part_congr fun c hc => by rw [ownAt, if_pos ⟨h, hc⟩]
end
theorem step_commit {i pid b K} (ty : Tidy bare s.2.2.1 s.2.2.2.1) (fl : Filled s.2.2.1 s.2.2.2.1 T) (f : s.2.2.2.1.Fine)
    (al : Allowed s.2.2.1 s.2.2.2.1 2 (.commit i pid b K)) {F₀ F'} (u : Under g s (.commit i pid b K) F₀ F') :
    avg (mixedHost bare CmtCell g (.commit i pid b K) (s, T)) F₀ ≤ avg (mixedHost strung CmtCell g (.commit i pid b K) (lift g s, T')) F' := by
  obtain ⟨a, x₀, β, e, w⟩ := s
  obtain ⟨P₀, h₀, -, k₁, -, k₂, -⟩ := al.1 (by decide)
  obtain ⟨P, hP⟩ : ∃ P, β.seat i pid = some P := ⟨_, by rw [Books.seat, show β.pools pid = some P₀ from h₀]; rfl⟩
  have new : T (.cmt pid b K i) = none := by by_contra c; exact absurd (fl.read _ _ _ _ c) (not_lt.2 k₂)
  have fl' {x β'} (h : ∀ i' pid' a' K' x', β'.sent (i', pid', a') = some (K', x') → β.sent (i', pid', a') = some (K', x') ∨ (i', pid', a', K', x') = (i, pid, b, K, x)) :
      Filled β' { e with next := update e.next (i, pid) (b + K) } (update T (.cmt pid b K i) (some x)) := by
    refine ⟨fun i' pid' a' K' x' h' => (h _ _ _ _ _ h').elim (fun o => ?_) fun c => by cases c; exact update_self .., fun i' pid' a' K' r => ?_⟩
    · have := fl.sent _ _ _ _ _ o
      rw [update_of_ne fun c => by cases c; rw [new] at this; cases this]; exact this
    · by_cases c : Cell.cmt pid' a' K' i' = .cmt pid b K i
      · cases c; simp only [update_self]; omega
      · rw [update_of_ne c] at r; exact (fl.read _ _ _ _ r).trans_le (update_le (f := e.next) (k₂.trans (Nat.le_add_right ..)) _)
  rw [avg_mixedHost, avg_mixedHost, answer_fine _ _ _ _ _ f, answer_fine _ _ _ _ _ (show (lift g (a, x₀, β, e, w)).2.2.2.1.Fine from f)]
  simp only [lift, show bare.level = 2 from rfl, show strung.level = 2 from rfl, allowed_lift (x := .commit i pid b K) nofun, if_pos (show Allowed β e 2 _ from al),
    step, set_seat, hP, Option.elim_some, commit, show bare.strings = false from rfl, show strung.strings = true from rfl, Bool.false_eq_true, if_false, if_true,
    show bare.even = true from rfl, show strung.even = true from rfl, show bare.mode = .late from rfl, show strung.mode = .late from rfl, onT_bind, onT_sample, onT_sec,
    serveSec, reduceCtorEq, onL_map, onL_cell_new (sp := CmtCell) true (z := .cmt pid b K i) trivial new, avg_seq, avg_map, Function.comp_def, Cell.law]
  conv_rhs => rw [← commitLaw_moved K (partAt g a.2 w P pid b), avg_map]
  refine avg_le_avg fun x _ => ?_
  simp only [Function.comp_def, padsOf_moved]
  cases hx : padsOf K x.2 with
  | none =>
    simp only [Option.map_none, Option.elim_none, onT_pure, avg_pure]
    exact u _ _ _ _ _ fun _ fo => ⟨(lift_same ty fl fo rfl).1, fl' fun _ _ _ _ _ => .inl⟩
  | some pad =>
    simp only [Option.map_some, Option.elim_some, onT_bind, onT_own (v := bare) rfl, onT_own (v := strung) rfl, PMF.pure_bind, onT_pure, avg_pure]
    split_ifs
    · exact u _ _ _ _ _ fun _ fo => ⟨(lift_same ty fl fo rfl).1, fl' fun _ _ _ _ _ => .inl⟩
    have : (below K fun t => Γ.ρ.part .three (fun c => (ownAt g a.2 w P pid b K t c).getD 0) P.p + pad t) = below K fun t => partAt g a.2 w P pid b t + pad t :=
      funext fun t => by by_cases k : t.val < K <;> simp only [below, k, if_true, if_false, part_own]
    rw [this]
    refine u _ _ _ _ _ fun _ fo => ⟨?_, fl' fun i' pid' a' K' x' h => ?_⟩
    · simp only [lift, setSent, Prod.mk.injEq, true_and, and_true, Books.mk.injEq]
      funext y
      by_cases c : y = (i, pid, b)
      · subst c; simp only [update_self, lifted, Option.map_some]
        simp only [Books.seat] at hP ⊢; rw [hP]; rfl
      · rw [update_of_ne c]; exact (lifted_keeps (g := g) ty fo.1 fo.2.1.pools (update_of_ne c ..)).symm
    · by_cases c : (i', pid', a') = (i, pid, b)
      · cases c; simp only [update_self, Option.some.injEq] at h; cases h; exact .inr rfl
      · exact .inl (by simpa only [update_of_ne c] using h)
end Ogive.Three.Proof.StringsStep
