import RimeCapped.Levers.Proof.End.Arm
import RimeCapped.Levers.Proof.End.Unwrite
/-! # What the moves keep -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro Loaded ball)
open scoped ENNReal
variable {ρ : Row} {S : Source ρ} {c : Core.Call ρ} {u : Joint S} {T : Table} {x : Joint S × Table} {j : ℕ}

section Aimed
variable {i : ℕ} {v : Sim.Attempt ρ} {g : Sim.Stage ρ} {p : Option (Bytes × Out)} {mu z : Bytes} {y : Fin ρ.G → Bytes}
theorem written_aimed (hp : ∀ q ∈ p, v.arm.isSome ∧ ∃ m, y m = q.1) (h : ∀ m, y m ≠ z) : (u.aimed i v g p mu y).s.written z = u.s.written z := by
  rcases p with _ | q
  · rfl
  · obtain ⟨-, m, e⟩ := hp q rfl
    exact update_of_ne (e ▸ (h m).symm) _ _
theorem owner_off (h : ∀ m, y m ≠ z) : (u.aimed i v g p mu y).owner z = u.owner z := if_neg fun ⟨m, e⟩ => h m e
theorem owner_on (m) : (u.aimed i v g p mu y).owner (y m) = some i := if_pos ⟨m, rfl⟩
theorem owner_aimed (hi : i ≠ j) (h : (u.aimed i v g p mu y).owner z = some j) : (∀ m, y m ≠ z) ∧ u.owner z = some j := by
  have e (m) : y m ≠ z := by rintro rfl; exact hi (Option.some.inj ((owner_on m).symm.trans h))
  exact ⟨e, (owner_off e).symm.trans h⟩
theorem met_on (m) : y m ∈ (u.aimed i v g p mu y).s.met := List.mem_append_left _ (List.mem_ofFn.2 ⟨m, rfl⟩)
theorem met_off (h : z ∈ u.s.met) : z ∈ (u.aimed i v g p mu y).s.met := List.mem_append_right _ h
end Aimed
/-- A property of the attempt j after the attempt i was set to w. -/
theorem forall_update {P : Sim.Attempt ρ → Prop} {f : ℕ → Option (Sim.Attempt ρ)} {i : ℕ} {w} (h : ∀ v ∈ f j, P v) (hw : i = j → P w) :
    ∀ v ∈ update f i (some w) j, P v := fun v hv => by
  by_cases e : j = i
  · subst e; rw [update_self] at hv; cases hv; exact hw rfl
  · rw [update_of_ne e] at hv; exact h v hv

theorem Sound.move (h : Sound (u, T)) (m : Move c u T x) : Sound x := by
  cases m with
  | hash y T' e =>
    refine ⟨?_, fun z hz hs => ?_, fun z hz => ⟨List.mem_cons_of_mem _ (h.written z hz).1, (h.written z hz).2⟩⟩
    · obtain rfl | ⟨-, o, rfl⟩ := e; exacts [h.loaded, h.loaded.update _ _]
    · by_cases ez : z = y
      · exact ez ▸ List.mem_cons_self
      · refine List.mem_cons_of_mem _ (h.table z hz ?_)
        obtain rfl | ⟨-, o, rfl⟩ := e; exacts [hs, by simpa only [update_of_ne ez] using hs]
  | aim i v aim g p mu y os _ _ _ len form _ _ _ hp =>
    refine ⟨fun z hz => ?_, fun z hz hs => ?_, fun z hz => ?_⟩ <;> by_cases ez : ∃ m, y m = z
    · obtain ⟨m, rfl⟩ := ez
      obtain ⟨w, e⟩ := form m
      exact absurd hz (e ▸ len_input len w)
    · exact (congrArg Option.isSome (fill_off (fun m e => ez ⟨m, e⟩) T os)).trans (h.loaded z hz)
    · obtain ⟨m, rfl⟩ := ez; exact met_on m
    · exact met_off (h.table z hz ((congrArg Option.isSome (fill_off (fun m e => ez ⟨m, e⟩) T os)).symm.trans hs))
    · obtain ⟨m, rfl⟩ := ez
      exact ⟨met_on m, by rw [owner_on]; rfl, mu, List.mem_cons_self, form m⟩
    · have ne (m) (e : y m = z) := ez ⟨m, e⟩
      obtain ⟨h1, h2, mu', h3, h4⟩ := h.written z (written_aimed hp ne ▸ hz)
      exact ⟨met_off h1, (owner_off ne).symm ▸ h2, mu', List.mem_cons_of_mem _ h3, h4⟩
  | _ => exact ⟨h.loaded, h.table, h.written⟩
theorem ball_move (m : Move c u T x) : ball x.2 = ball T := by
  cases m with
  | hash y T' e => obtain rfl | ⟨l, o, rfl⟩ := e; exacts [rfl, ball_update l _]
  | aim i v aim g p mu y os _ _ _ len form =>
    refine funext fun o => congrArg (fun z : Option Out => sampleInBall (z.getD default)) (fill_off (fun m e => ?_) T os)
    obtain ⟨w, e'⟩ := form m
    exact len_input len w (by rw [← e', e, length_take48])
  | _ => rfl
theorem lost_move (h : u.s.lost) (m : Move c u T x) : x.1.s.lost := by cases m <;> first | exact h | rfl
theorem flagged_move {y} (h : y ∈ u.s.flagged) (m : Move c u T x) : y ∈ x.1.s.flagged := by
  cases m <;> first | exact h | exact List.mem_cons_of_mem _ h

/-- The attempt j writes no more, and each input that it owns and that was written lies in Y. -/
def Only (j : ℕ) (Y : Set Bytes) (u : Joint S) : Prop := u.s.lost ∨ j < u.b.books.att ∧ (∀ v ∈ u.s.attempts j, v.arm = none ∨ ¬ Fresh v.stage) ∧
  ∀ y, u.owner y = some j → (u.s.written y).isSome → y ∈ Y
theorem Only.move {Y} (h : Only j Y u) (hs : Sound (u, T)) (m : Move c u T x) : Only j Y x.1 := by
  obtain h | ⟨h1, h2, h3⟩ := h
  · exact .inl (lost_move h m)
  cases m with
  | idle b e => exact .inr ⟨e ▸ h1, h2, h3⟩
  | hash => exact .inr ⟨h1, h2, h3⟩
  | deal => exact .inr ⟨h1, h2, h3⟩
  | draw => exact .inr ⟨Nat.lt_succ_of_lt h1, forall_update h2 fun e => (h1.ne' e).elim, h3⟩
  | stage i v g b ev e f => exact .inr ⟨e ▸ h1, forall_update h2 fun e => (h2 v (e ▸ ev)).imp id (mt f), h3⟩
  | lose => exact .inl rfl
  | flag i v I y => exact .inr ⟨h1, forall_update h2 fun _ => .inr id, h3⟩
  | aim i v aim g p mu y os _ ev f _ _ new _ hg hp =>
    refine .inr ⟨h1, forall_update h2 fun _ => .inr hg, fun z hz hw => ?_⟩
    by_cases hi : i = j
    · subst hi
      obtain rfl : p = none := Option.eq_none_iff_forall_ne_some.2 fun q e => by
        have := (hp q e).1; rw [(h2 v ev).resolve_right (· f)] at this; cases this
      exact h3 z ((owner_off fun m (e : y m = z) => new m (e ▸ (hs.written z hw).1)).symm.trans hz) hw
    · obtain ⟨ez, hz⟩ := owner_aimed hi hz
      exact h3 z hz (written_aimed hp ez ▸ hw)
/-- The inputs in Y belong to the attempt j, were met and were not written. -/
def Owned (j : ℕ) (Y : Set Bytes) (u : Joint S) : Prop := ∀ y ∈ Y, u.owner y = some j ∧ u.s.written y = none ∧ y ∈ u.s.met
theorem Owned.move {Y} (h : Owned j Y u) (m : Move c u T x) : Owned j Y x.1 := by
  cases m with
  | hash => exact fun y hy => ⟨(h y hy).1, (h y hy).2.1, List.mem_cons_of_mem _ (h y hy).2.2⟩
  | aim i v aim g p mu y os _ _ _ _ _ new _ _ hp =>
    intro z hz
    have ne (m) : y m ≠ z := fun e => new m (e ▸ (h z hz).2.2)
    exact ⟨(owner_off ne).trans (h z hz).1, (written_aimed hp ne).trans (h z hz).2.1, met_off (h z hz).2.2⟩
  | _ => exact h

/-- The attempt j has written o at the input y, and its flag was not sent set. If its coin is 1, then y is its pick and f holds. -/
structure After (f : Prop) (j : ℕ) (y : Bytes) (o : Out) (u : Joint S) : Prop where
  drawn : j < u.b.books.att
  written : u.s.written y = some o
  stage : ∀ v ∈ u.s.attempts j, ¬ Fresh v.stage ∧ v.stage ≠ .flagged ∧ ∀ I y' c, v.stage = .aimed I y' c true → y' = y ∧ f
theorem After.move {f y o} (h : After f j y o u) (hs : Sound (u, T)) (m : Move c u T x)
    (hf : c = .flag j → ∀ v ∈ u.s.attempts j, ∀ I y' c', v.stage = .aimed I y' c' true → ¬ ρ.admits I c') : After f j y o x.1 := by
  obtain ⟨h1, h2, h4⟩ := h
  cases m with
  | idle b e => exact ⟨e ▸ h1, h2, h4⟩
  | hash => exact ⟨h1, h2, h4⟩
  | deal => exact ⟨h1, h2, h4⟩
  | draw => exact ⟨Nat.lt_succ_of_lt h1, h2, forall_update h4 fun e => (h1.ne' e).elim⟩
  | stage i v g b ev e f f' f'' => exact ⟨e ▸ h1, h2, forall_update h4 fun e => ⟨mt f (h4 v (e ▸ ev)).1, f'', fun I y' c e => (f' I y' c _ e).elim⟩⟩
  | lose i v ev => exact ⟨h1, h2, forall_update h4 fun _ => ⟨id, nofun, nofun⟩⟩
  | flag i v I y' c' e ev es f => exact ⟨h1, h2, forall_update h4 fun e' => (hf (e' ▸ e) v (e' ▸ ev) I y' c' es f).elim⟩
  | aim i v aim g p mu z os e ev f _ _ new _ _ hp =>
    have hi : i ≠ j := fun e => (h4 v (e ▸ ev)).1 f
    exact ⟨h1, (written_aimed hp fun m e => new m (e ▸ (hs.written y (by rw [h2]; rfl)).1)).trans h2, forall_update h4 fun e => (hi e).elim⟩

/-- The attempt j was drawn and was not aimed. It is fresh if f holds. -/
structure Before (f : Prop) (j : ℕ) (u : Joint S) : Prop where
  drawn : j < u.b.books.att
  stage : ∀ v ∈ u.s.attempts j, (Fresh v.stage ↔ f)
  owner : ∀ y, u.owner y ≠ some j
theorem Before.move (h : Before True j u) (m : Move c u T x) (hc : ∀ aim, c = .reveal j aim → aimedAt j aim u.s = none) :
    Before True j x.1 ∨ Before False j x.1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have set {i : ℕ} {v : Sim.Attempt ρ} {g} {u' : Joint S} (e1 : j < u'.b.books.att) (e2 : u'.s.attempts = update u.s.attempts i (some { v with stage := g }))
      (e3 : u'.owner = u.owner) : Before True j u' ∨ Before False j u' := by
    by_cases f : i = j → Fresh g
    · exact .inl ⟨e1, e2 ▸ forall_update h2 fun e => iff_true_intro (f e), e3 ▸ h3⟩
    · obtain ⟨rfl, f'⟩ := Classical.not_imp.1 f
      refine .inr ⟨e1, fun v' hv => ?_, e3 ▸ h3⟩
      rw [e2] at hv
      cases (update_self _ _ _).symm.trans hv; exact iff_false_intro f'
  cases m with
  | idle b e => exact .inl ⟨e ▸ h1, h2, h3⟩
  | hash => exact .inl ⟨h1, h2, h3⟩
  | deal => exact .inl ⟨h1, h2, h3⟩
  | draw => exact .inl ⟨Nat.lt_succ_of_lt h1, forall_update h2 fun e => (h1.ne' e).elim, h3⟩
  | stage i v g b ev e => exact set (e ▸ h1) rfl rfl
  | lose i v => exact set h1 rfl rfl
  | flag i v => exact set h1 rfl rfl
  | aim i v aim g p mu y os e ev f _ _ _ ea =>
    have hi : i ≠ j := by rintro rfl; cases (hc aim e).symm.trans ea
    exact .inl ⟨h1, forall_update h2 fun e => (hi e).elim, fun y' h => h3 y' (owner_aimed hi h).2⟩
theorem fresh_hush (i) (g : Sim.Stage ρ) : Fresh (hush j i g) ↔ Fresh g := by cases g <;> rfl
theorem Before.void (h : Before False j u) (z arm) : Only j ∅ (arms j z arm u) :=
  .inr ⟨h.drawn, fun v hv => by obtain ⟨v', hv', rfl⟩ := Option.mem_map.1 hv; exact .inr fun c => (h.stage v' hv').1 ((fresh_hush ..).1 c),
    fun y e => (h.owner y e).elim⟩

/-- The attempt j was not drawn yet. -/
structure Undrawn (j : ℕ) (u : Joint S) : Prop where
  le : u.b.books.att ≤ j
  none : u.s.attempts j = none
  owner : ∀ y, u.owner y ≠ some j
theorem Undrawn.move (h : Undrawn j u) (m : Move c u T x) (hc : ∀ ℓ base, c = .draw ℓ base → u.b.books.att ≠ j) : Undrawn j x.1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have ne {i v} (ev : u.s.attempts i = some v) : j ≠ i := by rintro rfl; cases h2.symm.trans ev
  cases m with
  | idle b e => exact ⟨e ▸ h1, h2, h3⟩
  | hash => exact ⟨h1, h2, h3⟩
  | deal => exact ⟨h1, h2, h3⟩
  | draw ℓ base _ _ _ _ e => exact ⟨lt_of_le_of_ne h1 (hc ℓ base e), (update_of_ne (hc ℓ base e).symm _ _).trans h2, h3⟩
  | stage i v g b ev e => exact ⟨e ▸ h1, (update_of_ne (ne ev) _ _).trans h2, h3⟩
  | lose i v ev => exact ⟨h1, (update_of_ne (ne ev) _ _).trans h2, h3⟩
  | flag i v I y' c' e ev => exact ⟨h1, (update_of_ne (ne ev) _ _).trans h2, h3⟩
  | aim i v aim g p mu y os e ev => exact ⟨h1, (update_of_ne (ne ev) _ _).trans h2, fun y' h => h3 y' (owner_aimed (ne ev).symm h).2⟩
end RimeCapped.Levers.End
