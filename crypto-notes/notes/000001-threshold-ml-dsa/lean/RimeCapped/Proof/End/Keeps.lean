import RimeCapped.Proof.End.Arm
import RimeCapped.Proof.End.Unwrite
/-! # What the moves keep -/
noncomputable section
namespace RimeCapped.End
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} {A : Mat} {c : Core.Call ρ} {u : Joint S} {T : Table} {x : Joint S × Table} {j : ℕ}

theorem written_aimed (u : Joint S) (i v I mu) {y y' : Bytes} (h : y' ≠ y) : (u.aimed i v I mu y).s.written y' = u.s.written y' := by
  simp only [Joint.aimed]; cases v.coin
  · rfl
  · exact update_of_ne h _ _
theorem owner_aimed {i v I mu} {y y' : Bytes} (hi : i ≠ j) (h : (u.aimed i v I mu y).owner y' = some j) :
    y' ≠ y ∧ u.owner y' = some j := by
  have e : y' ≠ y := by rintro rfl; simp only [Joint.aimed, update_self, Option.some.injEq] at h; exact hi h
  exact ⟨e, (update_of_ne e _ _).symm.trans h⟩
/-- A property of the attempt j after the attempt i was set to w. -/
theorem forall_update {P : Sim.Attempt ρ → Prop} {f : ℕ → Option (Sim.Attempt ρ)} {i : ℕ} {w} (h : ∀ v ∈ f j, P v) (hw : i = j → P w) :
    ∀ v ∈ update f i (some w) j, P v := fun v hv => by
  by_cases e : j = i
  · subst e; rw [update_self] at hv; cases hv; exact hw rfl
  · rw [update_of_ne e] at hv; exact h v hv

/-- All inputs of 48 bytes are in the table, its other inputs were met, and each written input was met and is that of an aimed attempt. -/
structure Sound (x : Joint S × Table) : Prop where
  loaded : Loaded x.2
  table : ∀ y, y.length ≠ 48 → (x.2 y).isSome → y ∈ x.1.s.met
  written : ∀ y, (x.1.s.written y).isSome → y ∈ x.1.s.met ∧ (x.1.owner y).isSome ∧ ∃ mu ∈ x.1.s.aimed, ∃ w, y = mu ++ w1Encode w
theorem Sound.move (h : Sound (u, T)) (m : Move A c u T x) : Sound x := by
  cases m with
  | hash y T' e =>
    refine ⟨?_, fun z hz hs => ?_, fun z hz => ⟨List.mem_cons_of_mem _ (h.written z hz).1, (h.written z hz).2⟩⟩
    · obtain rfl | ⟨o, rfl⟩ := e; exacts [h.loaded, h.loaded.update _ _]
    · by_cases ez : z = y
      · exact ez ▸ List.mem_cons_self
      · refine List.mem_cons_of_mem _ (h.table z hz ?_)
        obtain rfl | ⟨o, rfl⟩ := e; exacts [hs, by simpa only [update_of_ne ez] using hs]
  | aim i v aim I mu w =>
    refine ⟨h.loaded, fun z hz hs => List.mem_cons_of_mem _ (h.table z hz hs), fun z hz => ?_⟩
    by_cases ez : z = mu ++ w1Encode w
    · subst ez; exact ⟨List.mem_cons_self, by simp [Joint.aimed], mu, List.mem_cons_self, w, rfl⟩
    · rw [written_aimed u _ _ _ _ ez] at hz
      obtain ⟨h1, h2, mu', h3, h4⟩ := h.written z hz
      exact ⟨List.mem_cons_of_mem _ h1, by simpa only [Joint.aimed, update_of_ne ez] using h2, mu', List.mem_cons_of_mem _ h3, h4⟩
  | _ => exact ⟨h.loaded, h.table, h.written⟩
theorem Sound.arms (h : Sound (u, T)) (j z arm) : Sound (arms j z arm u, T) := ⟨h.loaded, h.table, h.written⟩

/-- No win at an input that the attempt j wrote can follow. -/
def Void (j : ℕ) (u : Joint S) : Prop := u.s.lost ∨ j < u.b.books.att ∧ (∀ v ∈ u.s.attempts j, v.coin = none ∨ ¬ Fresh v.stage) ∧
  ∀ y, u.owner y = some j → y ∈ u.s.flagged ∨ u.s.written y = none
theorem Void.move (h : Void j u) (hs : Sound (u, T)) (m : Move A c u T x) : Void j x.1 := by
  obtain h | ⟨h1, h2, h3⟩ := h
  · cases m with
    | aim => exact .inl (by simp [Joint.aimed, h])
    | _ => exact .inl h
  cases m with
  | idle b e => exact .inr ⟨e ▸ h1, h2, h3⟩
  | hash => exact .inr ⟨h1, h2, h3⟩
  | deal => exact .inr ⟨h1, h2, h3⟩
  | draw => exact .inr ⟨Nat.lt_succ_of_lt h1, forall_update h2 fun e => (h1.ne' e).elim, h3⟩
  | stage i v g b ev e f => exact .inr ⟨e ▸ h1, forall_update h2 fun e => (h2 v (e ▸ ev)).imp id (mt f), h3⟩
  | flag i v I y => exact .inr ⟨h1, forall_update h2 fun _ => .inr id, fun z hz => (h3 z hz).imp (List.mem_cons_of_mem _) id⟩
  | aim i v aim I mu w _ ev f =>
    by_cases hm : mu ++ w1Encode w ∈ u.s.met
    · exact .inl (by simp [Joint.aimed, hm])
    refine .inr ⟨h1, forall_update h2 fun _ => .inr id, fun z hz => ?_⟩
    by_cases hi : i = j
    · subst hi
      have e : (u.aimed i v I mu (mu ++ w1Encode w)).s.written = u.s.written := by
        simp only [Joint.aimed, (h2 v ev).resolve_right (· f), Option.elim_none]
      rw [e]
      by_cases ez : z = mu ++ w1Encode w
      · exact .inr (Option.not_isSome_iff_eq_none.1 fun hw => hm (ez ▸ (hs.written z hw).1))
      · exact h3 z ((update_of_ne ez _ _).symm.trans hz)
    · obtain ⟨ez, hz⟩ := owner_aimed hi hz
      rw [written_aimed u _ _ _ _ ez]; exact h3 z hz

/-- The attempt j has written o at the input y, and it is not at the stage flagged. -/
structure After (j : ℕ) (y : Bytes) (o : Out) (u : Joint S) : Prop where
  drawn : j < u.b.books.att
  written : u.s.written y = some o
  met : y ∈ u.s.met
  stage : ∀ v ∈ u.s.attempts j, ¬ Fresh v.stage ∧ v.stage ≠ .flagged ∧ ∀ I y', v.stage = .aimed I y' → y' = y
  owner : ∀ y', u.owner y' = some j → y' = y
theorem After.move {y o} (h : After j y o u) (m : Move A c u T x) (hc : ∀ i aim, c = .reveal i aim → aimedAt A i aim u.s ≠ some y)
    (hf : c = .flag j → ∀ v ∈ u.s.attempts j, ∀ I y', v.stage = .aimed I y' → ¬ ∃ z ∈ v.coin, ρ.admits I z.2) : After j y o x.1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases m with
  | idle b e => exact ⟨e ▸ h1, h2, h3, h4, h5⟩
  | hash => exact ⟨h1, h2, List.mem_cons_of_mem _ h3, h4, h5⟩
  | deal => exact ⟨h1, h2, h3, h4, h5⟩
  | draw => exact ⟨Nat.lt_succ_of_lt h1, h2, h3, forall_update h4 fun e => (h1.ne' e).elim, h5⟩
  | stage i v g b ev e f f' f'' =>
    exact ⟨e ▸ h1, h2, h3, forall_update h4 fun e => ⟨mt f (h4 v (e ▸ ev)).1, f'', fun I y' e => (f' I y' e).elim⟩, h5⟩
  | flag i v I y' e ev es f => exact ⟨h1, h2, h3, forall_update h4 fun e' => (hf (e' ▸ e) v (e' ▸ ev) I y' es f).elim, h5⟩
  | aim i v aim I mu w e ev f _ ea =>
    have hi : i ≠ j := fun e => (h4 v (e ▸ ev)).1 f
    have hy : y ≠ mu ++ w1Encode w := fun e' => hc i aim e (e' ▸ ea)
    exact ⟨h1, (written_aimed u _ _ _ _ hy).trans h2, List.mem_cons_of_mem _ h3, forall_update h4 fun e => (hi e).elim,
      fun y' h => h5 y' (owner_aimed hi h).2⟩

/-- The attempt j was drawn and was not aimed. It is fresh if f holds. -/
structure Before (f : Prop) (j : ℕ) (u : Joint S) : Prop where
  drawn : j < u.b.books.att
  stage : ∀ v ∈ u.s.attempts j, (Fresh v.stage ↔ f)
  owner : ∀ y, u.owner y ≠ some j
theorem Before.move (h : Before True j u) (m : Move A c u T x) (hc : ∀ aim, c = .reveal j aim → aimedAt A j aim u.s = none) :
    Before True j x.1 ∨ Before False j x.1 := by
  obtain ⟨h1, h2, h3⟩ := h
  cases m with
  | idle b e => exact .inl ⟨e ▸ h1, h2, h3⟩
  | hash => exact .inl ⟨h1, h2, h3⟩
  | deal => exact .inl ⟨h1, h2, h3⟩
  | draw => exact .inl ⟨Nat.lt_succ_of_lt h1, forall_update h2 fun e => (h1.ne' e).elim, h3⟩
  | stage i v g b ev e =>
    by_cases f : i = j → Fresh g
    · exact .inl ⟨e ▸ h1, forall_update h2 fun e => iff_true_intro (f e), h3⟩
    · obtain ⟨rfl, f'⟩ := Classical.not_imp.1 f
      refine .inr ⟨e ▸ h1, fun v' hv => ?_, h3⟩
      cases (update_self _ _ _).symm.trans hv; exact iff_false_intro f'
  | flag i v I y' e ev es =>
    exact .inl ⟨h1, forall_update h2 fun e => (show Fresh (.aimed I y') from es ▸ (h2 v (e ▸ ev)).2 trivial).elim, h3⟩
  | aim i v aim I mu w e ev f _ ea =>
    have hi : i ≠ j := by rintro rfl; cases (hc aim e).symm.trans ea
    exact .inl ⟨h1, forall_update h2 fun e => (hi e).elim, fun y' h => h3 y' (owner_aimed hi h).2⟩
theorem Before.void (h : Before False j u) (z arm) : Void j (arms j z arm u) :=
  .inr ⟨h.drawn, fun v hv => by obtain ⟨v', hv', rfl⟩ := Option.mem_map.1 hv; exact .inr (h.stage v' hv').1, fun y e => (h.owner y e).elim⟩

/-- The attempt j was not drawn yet. -/
structure Undrawn (j : ℕ) (u : Joint S) : Prop where
  le : u.b.books.att ≤ j
  none : u.s.attempts j = none
  owner : ∀ y, u.owner y ≠ some j
theorem Undrawn.move (h : Undrawn j u) (m : Move A c u T x) (hc : ∀ ℓ base, c = .draw ℓ base → u.b.books.att ≠ j) : Undrawn j x.1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have ne {i v} (ev : u.s.attempts i = some v) : j ≠ i := by rintro rfl; cases h2.symm.trans ev
  cases m with
  | idle b e => exact ⟨e ▸ h1, h2, h3⟩
  | hash => exact ⟨h1, h2, h3⟩
  | deal => exact ⟨h1, h2, h3⟩
  | draw ℓ base _ _ _ _ e => exact ⟨lt_of_le_of_ne h1 (hc ℓ base e), (update_of_ne (hc ℓ base e).symm _ _).trans h2, h3⟩
  | stage i v g b ev e => exact ⟨e ▸ h1, (update_of_ne (ne ev) _ _).trans h2, h3⟩
  | flag i v I y' e ev => exact ⟨h1, (update_of_ne (ne ev) _ _).trans h2, h3⟩
  | aim i v aim I mu w e ev => exact ⟨h1, (update_of_ne (ne ev) _ _).trans h2, fun y' h => h3 y' (owner_aimed (ne ev).symm h).2⟩

theorem aimedAt_arms (j z arm i aim) : aimedAt A i aim (arms j z arm u).s = aimedAt A i aim u.s := by
  simp only [aimedAt, arms]
  rcases u.s.attempts i with _ | ⟨base, keys, k, x, g⟩
  · rfl
  · cases g <;> rfl
/-- The step that aims an attempt, in a state and in the same state with another coin. -/
theorem step_aim (a : Rho × Mat) (img) {i aim y} (h : aimedAt a.2 i aim u.s = some y) (T : Table) :
    ∃ v I mu r, u.s.attempts i = some v ∧ Fresh v.stage ∧ y.length ≠ 48 ∧
      step a img (.reveal i aim) (u, T) = .pure (r, u.aimed i v I mu y, T) ∧ ∀ j z arm,
      step a img (.reveal i aim) (arms j z arm u, T) = .pure (r, (arms j z arm u).aimed i (recoin j z i v) I mu y, T) := by
  rcases ev : u.s.attempts i with _ | ⟨base, keys, k, x, g⟩
  · simp only [aimedAt, ev] at h; cases h
  · cases g with
    | kept e I r =>
      simp only [aimedAt, ev] at h
      obtain ⟨aim', ea, rfl⟩ := Option.map_eq_some_iff.1 h
      have hl : aim'.mu.length = 64 := by simpa using (Option.mem_filter_iff.1 ea).2
      refine ⟨_, I, aim'.mu, some (k, some (steps I r)), rfl, trivial, by rw [List.length_append, hl]; omega, ?_, fun j z arm => ?_⟩
      · rw [step_reveal, ev]; simp only [Option.elim_some]; erw [ea]; rfl
      · rw [step_reveal, show (arms j z arm u).s.attempts i = (u.s.attempts i).map (recoin j z i) from rfl, ev]
        simp only [Option.map_some, Option.elim_some, recoin]; erw [ea]; rfl
    | _ => simp only [aimedAt, ev] at h; cases h
end RimeCapped.End
