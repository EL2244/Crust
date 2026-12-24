import Common.Hops.Proof.LawSim
import Rime.Mldsa87.Proof.EndBase
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
open scoped ENNReal
open Rime.Mldsa87.Box (head Named)
variable {Q α σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {fin fin' : α → σ → ℝ≥0∞}

theorem val_dead (Dead : σ → Prop) (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (lost : ∀ a s, Dead s → fin a s = 0)
    (p : Prog Q R α) : ∀ s, Dead s → Hop.val h fin p s = 0 := by
  induction p with
  | ret a => exact fun s d => (val_ret ..).trans (lost a s d)
  | draw q k ih => exact fun s d => by rw [val_draw]; simp [ih _ s d, avg]
  | ask x k ih =>
    intro s d; rw [val_ask]
    exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s d r hr)).le).trans (avg_const ..).le) zero_le
theorem val_congr (Good Dead : σ → Prop) (stay : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (stay' : ∀ x s, Dead s → ∀ r ∈ (h' x s).support, Dead r.2) (lost : ∀ a s, Dead s → fin a s = 0)
    (lost' : ∀ a s, Dead s → fin' a s = 0) (same : ∀ x s, Good s → ¬ Dead s → h x s = h' x s)
    (keep : ∀ x s, Good s → ¬ Dead s → ∀ r ∈ (h x s).support, Good r.2 ∨ Dead r.2)
    (last : ∀ a s, Good s → ¬ Dead s → fin a s = fin' a s) (p : Prog Q R α) :
    ∀ s, Good s ∨ Dead s → Hop.val h fin p s = Hop.val h' fin' p s := by
  induction p with
  | ret a =>
    intro s g; rw [val_ret, val_ret]
    by_cases d : Dead s
    · rw [lost a s d, lost' a s d]
    · exact last a s (g.resolve_right d) d
  | draw q k ih => intro s g; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b s g)
  | ask x k ih =>
    intro s g
    by_cases d : Dead s
    · rw [val_dead Dead stay lost _ s d, val_dead Dead stay' lost' _ s d]
    have gs := g.resolve_right d
    rw [val_ask, val_ask, ← same x s gs d]
    unfold avg
    refine tsum_congr fun r => ?_
    by_cases hr : r ∈ (h x s).support
    · dsimp only; rw [ih r.1 r.2 (keep x s gs d r hr)]
    · rw [(PMF.apply_eq_zero_iff _ _).2 hr, zero_mul, zero_mul]

variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
def win (F : Tabs ρ T) (w : Win) (o : Dig × Bytes) (s : State ρ T) : ℝ≥0∞ := if verdict F w o s then 1 else 0
theorem verdict_lost {F : Tabs ρ T} {w o} {s : State ρ T} (h : s.lost) : verdict F w o s = false := by
  unfold verdict
  cases s.dealt with
  | none => rfl
  | some t =>
    rw [Option.elim_some]
    cases acceptedOf (F.read s.slots) ⟨s.rho, s.A, high t.2⟩ o.1 o.2 with
    | none => rfl
    | some x => rw [Option.elim_some]; cases w <;> simp [h]
theorem win_lost {F : Tabs ρ T} {w o} {s : State ρ T} (h : s.lost) : win F w o s = 0 := by
  rw [win, verdict_lost h]; rfl
theorem step_lost (F : Tabs ρ T) (x : Call ρ T) (s : State ρ T) (h : s.lost) : ∀ r ∈ (step O F x s).support, r.2.lost := by
  intro r hr
  cases x with
  | deal rest =>
    simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; unfold State.deal; split_ifs <;> exact h
  | plant tk a =>
    simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; unfold State.plant
    cases s.dealt with
    | none => exact h
    | some t => dsimp only; split_ifs <;> exact h
  | peek tk mu i =>
    simp only [step] at hr
    cases c : s.slots tk with
    | none => rw [c] at hr; simp only [PMF.mem_support_pure_iff] at hr; subst hr; exact h
    | some d =>
      rw [c] at hr; dsimp only at hr
      rw [if_neg fun e => e.1.1 h, PMF.mem_support_pure_iff] at hr; subst hr; exact h
  | _ => simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; exact h
def Kept (s : State ρ T) : Prop := (¬ s.lost → Lemmas.OneRound.Lat.Good ρ.V s.A) ∧ ∀ tk d, s.slots tk = some d →
  d.A = s.A ∧ (d.a.fits → d.a.lead ∈ d.a.H ∧ #d.a.H ≤ ρ.t ∧ ∀ k, O.serves (d.a.d k))
theorem kept_step (F : Tabs ρ T) (x : Call ρ T) {s : State ρ T} (h : Kept O s) : ∀ r ∈ (step O F x s).support,
    Kept O r.2 := by
  intro r hr
  have same {s' : State ρ T} (e : s'.A = s.A) (e' : s'.slots = s.slots) (l : s'.lost → True := fun _ => trivial)
      (e'' : ¬ s'.lost → ¬ s.lost) : Kept O s' := ⟨fun n => e ▸ h.1 (e'' n), fun tk d c => by
    rw [e'] at c; rw [e]; exact h.2 tk d c⟩
  cases x with
  | deal rest =>
    simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; unfold State.deal; split_ifs
    exacts [same rfl rfl (e'' := id), same rfl rfl (e'' := id)]
  | plant tk a =>
    simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; unfold State.plant
    cases s.dealt with
    | none => exact h
    | some t =>
      dsimp only; split_ifs with c
      · refine ⟨h.1, fun tk' d e => ?_⟩
        dsimp only at e ⊢
        by_cases k : tk' = tk
        · subst k; rw [update_self, Option.some.injEq] at e; subst e; exact ⟨rfl, c.2⟩
        · rw [update_of_ne k] at e; exact h.2 tk' d e
      · exact h
  | peek tk mu i =>
    simp only [step] at hr
    cases c : s.slots tk with
    | none => rw [c] at hr; simp only [PMF.mem_support_pure_iff] at hr; subst hr; exact h
    | some d =>
      rw [c] at hr; dsimp only at hr
      by_cases a : (¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none) ∧ Named tk mu (F.γ (Box.head mu))
      · rw [if_pos a, PMF.mem_support_bind_iff] at hr
        obtain ⟨b, -, hb⟩ := hr
        by_cases u : b
        · rw [if_pos u, PMF.mem_support_pure_iff] at hb; subst hb; exact same rfl rfl (e'' := id)
        rw [if_neg u] at hb
        split_ifs at hb with v
        · rw [PMF.mem_support_pure_iff] at hb; subst hb; exact same rfl rfl (e'' := fun n _ => n rfl)
        · rw [PMF.mem_support_map_iff] at hb; obtain ⟨z, -, rfl⟩ := hb; exact same rfl rfl (e'' := id)
      · rw [if_neg a, PMF.mem_support_pure_iff] at hr; subst hr; exact h
  | _ => simp only [step, PMF.mem_support_pure_iff] at hr; subst hr; exact h
theorem val_step_congr {F F' : Tabs ρ T} {w : Win} (Good : State ρ T → Prop)
    (same : ∀ x s, Good s → Kept O s → ¬ s.lost → step O F x s = step O F' x s)
    (keep : ∀ x s, Good s → Kept O s → ¬ s.lost → ∀ r ∈ (step O F x s).support, Good r.2 ∨ r.2.lost)
    (last : ∀ o s, Good s → Kept O s → ¬ s.lost → verdict F w o s = verdict F' w o s) (p) (s : State ρ T)
    (g : Good s ∧ Kept O s ∨ s.lost) : Hop.val (step O F) (win F w) p s = Hop.val (step O F') (win F' w) p s :=
  val_congr (fun s => Good s ∧ Kept O s) (·.lost) (step_lost O F) (step_lost O F') (fun _ _ => win_lost) (fun _ _ => win_lost)
    (fun x s g d => same x s g.1 g.2 d) (fun x s g d r hr => (keep x s g.1 g.2 d r hr).elim (fun e =>
      if l : r.2.lost then .inr l else .inl ⟨e, kept_step O F x g.2 r hr⟩) .inr)
    (fun o s g d => by rw [win, win, last o s g.1 g.2 d]) p s g
end Rime.Mldsa87.Ideal
