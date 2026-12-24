import ExactSeeds.SlotBatch.Proof.Joined.WholeGround
import ExactSeeds.SlotBatch.Proof.Joined.KeysGoodAct
/-! # The whole protocol: salts in the simulated engine of key generation -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Back
open Classical Finset Function Common Suite Keys Keys.Acts
open SlotRuns (Engine)
open SeedEngine.Setting (Call)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (o : Option (Rho × Pair)) (k : ℕ)
/-- The two simulators over the ideal step, as a host for calls of the engine. -/
def simEngine (c : S.E.Call) (e : Upper S × Desk S × Keys.Tape S) : PMF (Call.Ans S.E c × Upper S × Desk S × Keys.Tape S) :=
  (lawWith (base o k) (layers c e.1) e.2).map fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)
theorem act_salt {d d' : Desk S × Keys.Tape S} (a : Act d d') : d'.1.1.1.salt = d.1.1.1.salt := by
  cases a with
  | soft _ _ _ h => exact h
  | draw | spoil => rfl
  | pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => exact h
theorem quiet_salt {α : Type} {p : Prog (Keys.Ask S) (Keys.Told S) α} (hp : p.Calls loud 0) (d : Desk S × Keys.Tape S) :
    ∀ r ∈ (lawWith (base o k) p d).support, r.2.1.1.1.salt = d.1.1.1.salt :=
  inv_quiet (Inv := fun d' : Desk S × Keys.Tape S => d'.1.1.1.salt = d.1.1.1.salt)
    (fun _ _ q i r hr => (act_salt (act_base q r hr)).trans i) hp rfl
theorem start_salt (i x p) (e : Upper S × Desk S × Keys.Tape S) : ∀ r ∈ (simEngine o k (.start i x p) e).support,
    (r.1 ≠ none → e.2.1.1.1.salt i ≠ none) ∧ ∀ j, r.2.2.1.1.1.salt j ≠ none → e.2.1.1.1.salt j ≠ none := by
  intro r hr
  obtain ⟨u, ⟨⟨s, v⟩, l⟩, T⟩ := e
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rw [layers_start, lawWith_call_seq] at hy
  obtain ⟨a, ha, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  have q := quiet_salt o k (started_quiet i x u a.1) a.2 y hy
  have less (j) (h : update s.salt i none j ≠ none) : s.salt j ≠ none := by
    by_cases c : j = i
    · subst c; simp at h
    · rwa [update_of_ne c] at h
  obtain ⟨n, T', -, e | e⟩ | ⟨rid, R, T', -, -, -, has, -, -, e⟩ := base_start i x p a ha
  · rw [n] at hy
    obtain rfl := mem_lawWith_pure.1 hy
    exact ⟨fun c => absurd rfl c, fun j h => by rwa [e] at h⟩
  · rw [n] at hy
    obtain rfl := mem_lawWith_pure.1 hy
    exact ⟨fun c => absurd rfl c, fun j h => less j (by rwa [e] at h)⟩
  · exact ⟨fun _ => has, fun j h => less j (by rwa [q, e] at h)⟩
theorem engine_salt (c : S.E.Call) (e : Upper S × Desk S × Keys.Tape S) (j) : ∀ r ∈ (simEngine o k c e).support,
    r.2.2.1.1.1.salt j ≠ none → e.2.1.1.1.salt j ≠ none ∨ c = .draw j := by
  intro r hr h
  by_cases h₁ : ∃ i, c = .draw i
  · obtain ⟨i, rfl⟩ := h₁
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [layers_draw, mem_lawWith_map] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [lawWith_call] at ha
    obtain ⟨-, q⟩ | ⟨g, -, q⟩ := base_draw i a ha
    · exact .inl (by rwa [q] at h)
    · by_cases c : j = i
      · exact .inr (c ▸ rfl)
      · rw [q] at h
        exact .inl (by simpa [update_of_ne c] using h)
  by_cases h₂ : ∃ i x p, c = .start i x p
  · obtain ⟨i, x, p, rfl⟩ := h₂
    exact .inl ((start_salt o k i x p e r hr).2 j h)
  by_cases h₃ : ∃ i n, c = .result i n
  · obtain ⟨i, n, rfl⟩ := h₃
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    rw [layers_result, mem_lawWith_map] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [lawWith_call, base_result, PMF.mem_support_pure_iff] at ha
    subst ha
    exact .inl h
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have q := quiet_salt o k (layers_quiet c e.1 (fun i c => h₁ ⟨i, c⟩) (fun i x p c => h₂ ⟨i, x, p, c⟩) fun i n c => h₃ ⟨i, n, c⟩) e.2 y hy
  exact .inl (by rwa [q] at h)
/-- A stand whose engine is this one, beside a further state, and whose own calls leave the engine as it is. -/
theorem salts {β : Type} (E : Stand S ((Upper S × Desk S × Keys.Tape S) × β))
    (he : ∀ c e, E.engine c e = (simEngine o k c e.1).map fun r => (r.1, r.2, e.2))
    (ht : ∀ kid key x e, ∀ r ∈ (E.takes kid key x e).support, r.2.1 = e.1) :
    E.Salts fun e j => e.1.2.1.1.1.salt j ≠ none where
  start j x e r hr := by
    rw [he] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (start_salt o k j x () e.1 y hy).1
  engine c e j r hr := by
    rw [he] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact engine_salt o k c e.1 j y hy
  takes kid key x e j r hr h := by rwa [ht kid key x e r hr] at h
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Back
