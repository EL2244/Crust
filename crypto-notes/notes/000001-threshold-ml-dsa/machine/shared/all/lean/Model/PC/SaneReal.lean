import Model.PG.A1
namespace E2E.PC.Real
open MM Fields Classical Skel Skel.Dist Skel.Prog
open E2E.PG (Ext lazy_ext supp_ask scrub form_sane pars_cons RunOk joined_cons passed_cons passCs_scrub passCs RI StepOk step_ok not_supp_zero)
attribute [local irreducible] unifT form

abbrev LowSt := Table Bytes Y × List (Option (Par × Om × RunSt))
theorem eng_act {R : Par} {ω : Om} {t : RunSt} (hi : RI R t) (x : RunIn) {r} (h : (eng.step (some (R, ω, t)) (.act x)).Supp r) :
    ∃ t', r.2 = some (R, ω, t') ∧ StepOk R t t' x (passCs r.1) := by
  rw [supp_pure h]; exact ⟨_, rfl, step_ok R ω hi x⟩
theorem eng_init {st : eng.σ} {R : Par} {r} (h : (eng.step st (.init R)).Supp r) :
    r.1 = .quiet ∧ ∃ ω, r.2 = some (R, ω, .init) := by
  cases st with
  | none =>
    simp only [eng] at h
    split at h
    · obtain ⟨ω, -, rfl⟩ := supp_map h; exact ⟨rfl, ω, rfl⟩
    · exact (not_supp_zero h).elim
  | some s => exact (not_supp_zero h).elim

theorem low_hash {m : Nat} {s : LowSt} {x : Bytes} {r} (h : ((low eng m).step s (.inl x)).Supp r) :
    ∃ y τ', r = (.inl y, (τ', s.2)) ∧ look τ' x = some y ∧ Ext s.1 τ' := by
  obtain ⟨u, hu, rfl⟩ := supp_map h
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  exact ⟨v.1, v.2, rfl, lazy_ext hv⟩
theorem low_run {m : Nat} {s : LowSt} {n : Nat} {q : EngQ} {r} (h : ((low eng m).step s (.inr (n, q))).Supp r) :
    ∃ st u, s.2[n]? = some st ∧ (eng.step st q).Supp u ∧ r = (.inr u.1, (s.1, s.2.set n u.2)) := by
  obtain ⟨u, hu, rfl⟩ := supp_map h
  obtain ⟨v, hv, rfl⟩ := supp_map hu
  change (vecStep eng.step s.2 (n, q)).Supp v at hv
  unfold vecStep at hv
  split at hv
  · exact (not_supp_zero hv).elim
  · obtain ⟨w, hw, rfl⟩ := supp_map hv
    exact ⟨_, w, ‹_›, hw, rfl⟩
theorem supp_liftL {α β : Type} {m : Nat} (T : Prog Bytes Y α) (g : α → β) {s : LowSt} {r}
    (h : (((liftL T).map g).run (low eng m).step s).Supp r) : (∃ x, r.1 = g x) ∧ r.2.2 = s.2 ∧ Ext s.1 r.2.1 := by
  induction T generalizing s with
  | ret x => rw [supp_pure h]; exact ⟨⟨x, rfl⟩, rfl, fun _ _ e => e⟩
  | ask x k ih =>
    simp only [liftL, Prog.map, Prog.bind] at h
    obtain ⟨u, hu, h⟩ := supp_ask h
    obtain ⟨y, τ', rfl, -, e⟩ := low_hash hu
    obtain ⟨a, b, c⟩ := ih y (s := (τ', s.2)) h
    exact ⟨a, b, fun z w hz => c z w (e z w hz)⟩
  | coin d k ih => obtain ⟨b, -, h⟩ := supp_bind h; exact ih b h

theorem supp_callRun {m : Nat} {v : VSt} {n : Nat} {i : Id} {q : EngQ} {s : LowSt} {r}
    (h : ((callRun v n i q).run (low eng m).step s).Supp r) :
    ∃ st u, s.2[n]? = some st ∧ (eng.step st q).Supp u ∧ r.1.1 = .out (scrub u.1) ∧ r.1.2.kinds = v.kinds ∧
      r.2 = (s.1, s.2.set n u.2) := by
  obtain ⟨a, ha, h⟩ := supp_ask h
  obtain ⟨st, u, e, hu, rfl⟩ := low_run ha
  refine ⟨st, u, e, hu, ?_⟩
  obtain ⟨o, st'⟩ := u
  cases o <;> (rw [supp_pure h]; exact ⟨rfl, rfl, rfl⟩)

end E2E.PC.Real
