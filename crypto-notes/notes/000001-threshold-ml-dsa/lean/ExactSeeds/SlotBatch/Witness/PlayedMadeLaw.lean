import ExactSeeds.SlotBatch.Witness.PlayedMadeKept
/-! # The coordinator in the game has the law of the environment of the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Keygen
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Real Run Live Sent put engine)
open SeedEngine.Proof.Honest (rh rh_eq)
open SeedEngine.Proof.Game (Tb)
open Proof.Guess (leaves_any leaves_pure leaves_map leaves_all leaves_seq leaves_mono)
open scoped ENNReal

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} {μ : Mirror S} {m : S.Memory} {w : S.Worlds}
  {s : S.E.Real} {T : Tb S.E}
theorem law_say {y : S.Ask} {c : S.E.Call} {f} (e : host call C (apart H C) (.inr y) (m, w) = f <$> call c) {β : Type} (g : y.Ans → β) :
    lawWith (parties H C) (g <$> say y) ((m, w), s, T) = (rh S.X c (s, T)).map fun r => (g (f r.1).1, (f r.1).2, r.2) := by
  rw [lawWith_map, lawWith_call, parties, Common.under, e, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]
  rfl
/-- One call: the game is a function of the step of the engine, which keeps its answer and state. -/
theorem step_map (h : Sync μ m s) (c : S.E.Call) (hc : apartFrom c = false) : ∃ g,
    lawWith (parties H C) (mirror c μ) ((m, w), s, T) = (rh S.X c (s, T)).map g ∧ ∀ r, ((g r).1.1, (g r).2.2) = r ∨ r ∉ (rh S.X c (s, T)).support := by
  have skip {a} (e : engine S.X c s = pure (a, s)) (e' : mirror c μ = pure (a, μ)) : ∃ g,
      lawWith (parties H C) (mirror c μ) ((m, w), s, T) = (rh S.X c (s, T)).map g ∧
        ∀ r, ((g r).1.1, (g r).2.2) = r ∨ r ∉ (rh S.X c (s, T)).support := by
    refine ⟨fun r => ((r.1, μ), (m, w), r.2), ?_, fun _ => .inl rfl⟩
    rw [e', rh_eq, e, lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
  cases c with
  | store | aside | result | peek => cases hc
  | hash z =>
    refine ⟨fun r => ((r.1, μ), (m, w), r.2), ?_, fun _ => .inl rfl⟩
    simp only [mirror]
    rw [lawWith_map, lawWith_call, parties, Common.under]
    simp only [host]
    rw [lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]
    rfl
  | fix t => exact ⟨_, law_say (c := .fix t) rfl _, fun _ => .inl rfl⟩
  | draw j =>
    refine ⟨_, law_say (c := .draw j) (by simp only [host]; rw [S.holder.apply_symm_apply]) _, fun ⟨a, _⟩ => .inl ?_⟩
    cases a <;> rfl
  | start j x u =>
    refine ⟨_, law_say (c := .start j x u) (by simp only [host]; rw [S.holder.apply_symm_apply]) _, fun ⟨a, _⟩ => .inl ?_⟩
    rcases a with _ | ⟨_, _⟩ <;> rfl
  | join j n y entry =>
    have t := h.tracks j n
    cases c : s.runs j n <;> simp only [c, Tracks] at t
    case joining L =>
      obtain ⟨b, place, e⟩ := t
      simp only [mirror, place]
      refine ⟨_, law_say (c := .join j n y entry) (f := after m w (S.holder.symm j) b) (by
        simp only [host, e]; rw [S.holder.apply_symm_apply]; exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)) _,
        fun ⟨a, _⟩ => .inl ?_⟩
      cases a <;> rfl
    case live L => obtain ⟨b, place, -⟩ := t; exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, place])
    case passed => exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, t.1])
    all_goals exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, t])
  | reply j n y entry =>
    have t := h.tracks j n
    cases c : s.runs j n <;> simp only [c, Tracks] at t
    case live L =>
      obtain ⟨b, place, e⟩ := t
      simp only [mirror, place]
      refine ⟨_, law_say (c := .reply j n y entry) (f := after m w (S.holder.symm j) b) (by
        simp only [host, e]; rw [S.holder.apply_symm_apply]; exact congrArg (· <$> _) (funext fun a => by cases a <;> rfl)) _,
        fun ⟨a, _⟩ => .inl ?_⟩
      cases a <;> rfl
    case joining L => obtain ⟨b, place, -⟩ := t; exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, place])
    case passed => exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, t.1])
    all_goals exact skip (a := Sent.stop) (by simp only [engine, c]) (by simp only [mirror, t])
  | verdict j n y =>
    have t := h.tracks j n
    cases c : s.runs j n <;> simp only [c, Tracks] at t
    case live L =>
      obtain ⟨b, place, e⟩ := t
      obtain ⟨K, e₁⟩ : ∃ K : Option S.E.Result → S.Answer × S.Memory × S.Worlds,
          host call C (apart H C) (.inr (.verdict (S.holder.symm j) b y)) (m, w) =
            call (Call.verdict j n y) >>= fun _ => K <$> call (Call.result j n) := by
        simp only [host, e]
        rw [S.holder.apply_symm_apply]
        let i := S.holder.symm j
        let shut : S.Memory := { m with runs := update m.runs i ((m.runs i).modify b fun y => (y.1, y.2.1, false)) }
        exact ⟨fun a => a.elim (.stopped, shut, w) fun o => (.done, { shut with
            keys := update m.keys i (update (m.keys i) (μ.name j n, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0)
              (some (S.spread fun s x => (o.held s x).elim 0 (·.point)))) }, w),
          congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun a => by cases a <;> rfl))⟩
      refine ⟨fun r => (((), { μ with place := put μ.place j n none }), (K (r.2.1.runs j n).result).2, r.2), ?_, fun _ => .inl rfl⟩
      simp only [mirror, place]
      rw [lawWith_map, lawWith_call, parties, Common.under, e₁, lawWith_call_seq, PMF.map_bind, PMF.map_bind, ← PMF.bind_pure_comp]
      refine congrArg _ (funext fun r => ?_)
      rw [lawWith_map, lawWith_call, rh_eq]
      simp only [engine, lawWith_pure, PMF.pure_map]
      rfl
    case joining L => obtain ⟨b, place, -⟩ := t; exact skip (a := ()) (by simp only [engine, c]) (by simp only [mirror, place])
    case passed => exact skip (a := ()) (by simp only [engine, c]) (by simp only [mirror, t.1])
    all_goals exact skip (a := ()) (by simp only [engine, c]) (by simp only [mirror, t])

/-- A test in the game is bounded by a test on the engine, if it is so on all states that agree. -/
theorem mean_mirror {α : Type} (p : Prog S.E.Call (Call.Ans S.E) α) (hp : p.Calls apartFrom 0) (h : Sync μ m s) (k : Kept m s)
    {φ : (α × Mirror S) × (S.Memory × S.Worlds) × S.E.Real × Tb S.E → ℝ≥0∞} {ψ : α × S.E.Real × Tb S.E → ℝ≥0∞}
    (le : ∀ a μ m u, Sync μ m u.1 → Kept m u.1 → φ ((a, μ), (m, w), u) ≤ ψ (a, u)) :
    mean (lawWith (parties H C) (p.serve mirror μ) ((m, w), s, T)) φ ≤ mean (lawWith (rh S.X) p (s, T)) ψ := by
  induction p generalizing μ m s T with
  | ret a => exact (mean_pure ..).trans_le ((le a μ m (s, T) h k).trans_eq (mean_pure ..).symm)
  | draw l f ih => exact (mean_bind ..).trans_le ((mean_mono _ fun b _ => ih b (hp b) h k).trans_eq (mean_bind ..).symm)
  | ask c f ih =>
    have hc : apartFrom c = false := by simpa using hp.1
    obtain ⟨g, e, back⟩ := step_map (H := H) (C := C) (w := w) (T := T) h c hc
    refine (mean_lawWith_seq ..).trans_le (le_trans ?_ (mean_bind ..).ge)
    rw [e, mean_map]
    refine mean_mono _ fun r hr => ?_
    obtain ⟨μ', m', mem, sync⟩ := step (H := H) (C := C) (w := w) h c hc hr
    have kept := lawWith_inv (Inv := fun u : (S.Memory × S.Worlds) × S.E.Real × Tb S.E => Kept u.1.1 u.2.1)
      (fun x u i r hr => kept_step x u i r hr) (mirror c μ) (s := ((m, w), s, T)) k _ mem
    rw [e, PMF.mem_support_map_iff] at mem
    obtain ⟨r', hr', eq⟩ := mem
    obtain rfl : r' = r := ((back r').resolve_right (not_not.2 hr')).symm.trans (by rw [eq])
    rw [eq]
    exact ih r'.1 ((hp.2 r'.1).mono (Nat.sub_le ..)) sync kept
end ExactSeeds.SlotBatch.Joined.Witness.Keygen
