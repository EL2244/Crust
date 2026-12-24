import Glaze.Game.Proof.Pool.Flat
/-! # Late secrets

A secret is drawn when it is shown. Its commitment is a fresh uniform value, which is written into the table at that time. -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Function Classical
open scoped ENNReal
variable {Γ : Setting} {α : Type} (C : Finset (Party Γ.ρ))

/-- The state in which the name `h` has the secret `a`, and the commitment that was made for it is in the table. -/
def SecSt.named (s : SecSt Γ) (h : Name Γ) (a : B32) : SecSt Γ :=
  { s with names := update s.names h (some a), table := (s.made h).elim s.table fun m => update s.table (h, m.1, a) (some m.2) }
/-- Draws the secret of a name that has none yet. -/
def SecSt.draw (s : SecSt Γ) (h : Name Γ) : PMF (SecSt Γ) :=
  if s.names h = none then (Common.unif B32).map (s.named h) else .pure s
/-- The host with late secrets. -/
def lateHost : (x : SecOp Γ) → SecSt Γ → PMF (x.Ans × SecSt Γ)
  | .make h x, s => if s.names h = none ∧ s.made h = none then
      (Common.unif Dig).map fun v => (v, { s with made := update s.made h (some (x, v)) })
    else (s.draw h).bind (secHost (.make h x))
  | .show h, s => (s.draw h).bind (secHost (.show h))
  | x, s => secHost x s
/-- The base with late secrets. -/
def lateBase (priv set : Bool) : (x : PadOp Γ ⊕ Rest Γ) → BaseSt Γ → PMF (Two (fun _ => Coin) Rest.Ans x × BaseSt Γ)
  | .inr (.inr (.inl x)), s => (lateHost x s.2.1).map fun r => (r.1, s.1, r.2, s.2.2)
  | x, s => base C priv set x s
def lateLower (priv set split : Bool) := under (lateBase C priv set) (coinLayer (R := Rest.Ans) C split)
def lateFlat (Qa Qr : ℕ) (priv set split : Bool) :
    (x : Mid Γ) → Up Γ × CoinSt Γ × BaseSt Γ → PMF (x.Ans × Up Γ × CoinSt Γ × BaseSt Γ) :=
  under (lateLower C priv set split) (upper C Qa Qr)
/-- A run with late secrets. -/
def lateRun (Qa Qr : ℕ) (priv set split : Bool) (D : Prog (Mid Γ) Mid.Ans α) : PMF (End Γ α) :=
  (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)).bind fun K =>
    lawWith (lateBase C priv set) ((D.serve (upper C Qa Qr) {}).serve (coinLayer C split) {}) ({ K := K }, {}, {})
theorem mean_lateRun (Qa Qr : ℕ) (priv set split : Bool) (D : Prog (Mid Γ) Mid.Ans α) (φ : End Γ α → ℝ≥0∞) :
    mean (lateRun C Qa Qr priv set split D) φ = mean (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)) fun K =>
      mean (lawWith (lateFlat C Qa Qr priv set split) D ({}, {}, { K := K }, {}, {})) fun r =>
        φ (((r.1, r.2.1), r.2.2.1), r.2.2.2) := by
  rw [lateRun, mean_bind]
  refine mean_congr _ fun K _ => ?_
  rw [mean_lawWith_serve, mean_lawWith_serve]; rfl
/-- An end with the names and the table of the secrets wiped. -/
def End.wiped (e : End Γ α) : End Γ α := (e.1, e.2.1, { seen := e.2.2.1.seen, made := e.2.2.1.made }, e.2.2.2)

theorem late_ask (z : Point Γ) (s : SecSt Γ) : lateHost (.ask z) s = secHost (.ask z) s := rfl
theorem late_seen (s : SecSt Γ) : lateHost .seen s = .pure (s.seen, s) := rfl
theorem late_make {h : Name Γ} {s : SecSt Γ} (x : Ext) (h₁ : s.names h = none) (h₂ : s.made h = none) :
    lateHost (.make h x) s = (Common.unif Dig).map fun v => (v, { s with made := update s.made h (some (x, v)) }) := if_pos ⟨h₁, h₂⟩
theorem late_show {h : Name Γ} {s : SecSt Γ} (h₁ : s.names h = none) :
    lateHost (.show h) s = (Common.unif B32).map fun a =>
      (a, { s.named h a with seen := (s.made h).elim s.seen fun m => update s.seen (h, m.1, a) (some m.2) }) := by
  simp only [lateHost, SecSt.draw, if_pos h₁, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  simp only [Function.comp, secHost]
  rw [ro_some (v := a) _ (by simp [SecSt.named]), PMF.pure_map]; rfl

end Glaze.Game.Hybrid
