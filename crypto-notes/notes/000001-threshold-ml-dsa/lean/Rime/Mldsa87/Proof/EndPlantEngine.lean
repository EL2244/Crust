import Rime.Mldsa87.Proof.EndBase
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Box (head Named)
variable {ρ : Row} {T : ℕ} {Cn Q : Type} [Fintype Cn] [Nonempty Cn] {R : Q → Type} (O : Opener ρ Cn)

structure Src (ρ : Row) (T : ℕ) (Q : Type) (R : Q → Type) where
  (γ : B 55 → Prog Q R (B 9)) (read : Slots ρ T → Bytes → Prog Q R Out) (hit : Slots ρ T → Bytes → Prog Q R Bool)
  (u : Data ρ → Fin T → Dig → Prog Q R (Mixes ρ)) (offs : Data ρ → Fin T → Dig → Prog Q R (Fin ρ.K → Offsets))
  (coins : Data ρ → Fin T → Dig → Prog Q R (Coins ρ)) (halt : Data ρ → Fin T → Dig → Prop → Prog Q R Bool)
  (sums : Data ρ → Fin T → Dig → (Fin ρ.K → Option Pick) → Prog Q R (Fin ρ.K → Option (Vec 7 Fq)))
  (opens : Fin T → Data ρ → Prog Q R Unit) (stops : Prop)
variable (S : Src ρ T Q R)
def engine : (x : Call ρ T) → State ρ T → Prog Q R (x.Reply × State ρ T)
  | .deal rest, s => pure (s.deal rest)
  | .plant tk a, s => match s.dealt, s.plant O tk a with
    | some t, (true, s') => (fun _ => (true, s')) <$> S.opens tk ⟨s.A, t.1, a⟩
    | _, r => pure r
  | .peek tk mu i, s => match s.slots tk with
    | some d => if ¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none then do
        if Named tk mu (← S.γ (head mu)) then do
          if ← S.halt d tk mu (i = d.a.lead) then pure (some none, { s with used := s.mark tk i none }) else do
            let x := pointsOf d mu (← S.offs d tk mu) (← S.u d tk mu)
            let p ← each ρ.K fun k => Stamped.pick (S.read s.slots) ρ.filt (x k)
            let c ← S.coins d tk mu
            if S.stops ∧ ∃ k, s.Due d tk mu i c p k ∧ ¬ Lone x k then pure (none, { s with lost := true })
            else (s.said d tk mu i c x p) <$> S.sums d tk mu fun k => (p k).filter fun _ => s.Due d tk mu i c p k
        else pure (none, s)
      else pure (none, s)
    | none => pure (none, s)
  | .f y, s => (·, s) <$> S.read s.slots y
  | .gm h, s => (·, s) <$> S.γ h
  | .digits tk mu k, s => (·, s) <$> (s.slots tk).elim (pure 0) fun d => (· k) <$> S.u d tk mu
  | .offset tk mu k, s => (·, s) <$> (s.slots tk).elim (pure (Classical.arbitrary _)) fun d => (· k) <$> S.offs d tk mu
def close (w : Win) (o : Dig × Bytes) (s : State ρ T) : Prog Q R Bool := s.dealt.elim (pure false) fun t => do
  (← accepted (S.read s.slots) ⟨s.rho, s.A, high t.2⟩ o.1 o.2).elim (pure false) fun x => match w with
    | .given => pure (decide (¬ s.lost ∧ x ∉ s.given))
    | .unset => (fun h => decide (¬ s.lost ∧ h = false)) <$> S.hit s.slots x

variable {Z : Type} {V : Z → Type} {g : (z : Z) → V z}
structure Gives (S : Src ρ T Z V) (g : (z : Z) → V z) (F : Tabs ρ T) (sl : Slots ρ T) : Prop where
  γ : ∀ h, fixed g (S.γ h) = .pure (F.γ h)
  read : ∀ y, fixed g (S.read sl y) = .pure (F.read sl y)
  hit : ∀ y, fixed g (S.hit sl y) = .pure (decide (F.place sl y ≠ none))
  u : ∀ tk d, sl tk = some d → ∀ mu, fixed g (S.u d tk mu) = .pure (F.u d tk mu)
  offs : ∀ tk d, sl tk = some d → ∀ mu, fixed g (S.offs d tk mu) = .pure (F.offs d tk mu)
  coins : ∀ tk d, sl tk = some d → ∀ mu, fixed g (S.coins d tk mu) = .pure (F.coins d tk mu)
  halt : ∀ tk d, sl tk = some d → ∀ mu l, fixed g (S.halt d tk mu l) = F.halt d tk mu l
  sums : ∀ tk d, sl tk = some d → ∀ mu p, fixed g (S.sums d tk mu p) = F.sums d tk mu p
  opens : ∀ tk d, fixed g (S.opens tk d) = .pure ()
  stops : S.stops ↔ F.stops
theorem fixed_engine {S : Src ρ T Z V} {F : Tabs ρ T} {s : State ρ T} (e : Gives S g F s.slots) (x : Call ρ T) :
    fixed g (engine O S x s) = step O F x s := by
  cases x with
  | deal rest => rfl
  | plant tk a =>
    simp only [engine, step, State.plant]
    cases s.dealt with
    | none => rfl
    | some t =>
      dsimp only
      split_ifs with c
      · rw [fixed_map, e.opens, PMF.pure_map]
      · rfl
  | peek tk mu i =>
    simp only [engine, step]
    cases c : s.slots tk with
    | none => rfl
    | some d =>
      dsimp only
      by_cases a : ¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none
      swap; · rw [if_neg a, if_neg fun e => a e.1]; rfl
      rw [if_pos a, fixed_bind, e.γ, PMF.pure_bind]
      by_cases b : Named tk mu (F.γ (head mu))
      swap; · rw [if_neg b, if_neg fun e => b e.2]; rfl
      rw [if_pos b, if_pos ⟨a, b⟩, fixed_bind, e.halt tk d c]
      refine congrArg _ (funext fun h => ?_)
      cases h
      · simp only [Bool.false_eq_true, if_false, fixed_bind, e.offs tk d c, e.u tk d c, PMF.pure_bind,
          fixed_each fun k => fixed_pick e.read ρ.filt _, e.coins tk d c, fixed_ite, fixed_pure, fixed_map, e.sums tk d c]
        refine if_congr (and_congr e.stops Iff.rfl) rfl rfl
      · rfl
  | f y => rw [engine, fixed_map, e.read y, PMF.pure_map]; rfl
  | gm h => rw [engine, fixed_map, e.γ, PMF.pure_map]; rfl
  | digits tk mu k =>
    rw [engine, fixed_map]; simp only [step, Tabs.ora]
    cases c : s.slots tk with
    | none => simp only [Option.elim, fixed_pure, PMF.pure_map]
    | some d => simp only [Option.elim, fixed_map, e.u tk d c, PMF.pure_map]
  | offset tk mu k =>
    rw [engine, fixed_map]; simp only [step, Tabs.ora]
    cases c : s.slots tk with
    | none => simp only [Option.elim, fixed_pure, PMF.pure_map]
    | some d => simp only [Option.elim, fixed_map, e.offs tk d c, PMF.pure_map]
theorem fixed_close {S : Src ρ T Z V} {F : Tabs ρ T} {s : State ρ T} (e : Gives S g F s.slots) (w o) :
    fixed g (close S w o s) = .pure (verdict F w o s) := by
  unfold close verdict
  cases s.dealt with
  | none => rfl
  | some t =>
    simp only [Option.elim, fixed_bind, fixed_accepted e.read, PMF.pure_bind]
    cases acceptedOf (F.read s.slots) ⟨s.rho, s.A, high t.2⟩ o.1 o.2 with
    | none => rfl
    | some x => cases w <;> simp [fixed_map, e.hit, PMF.pure_map, fixed_pure]
end Rime.Mldsa87.Ideal
