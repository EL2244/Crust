import Ml87.Glaze.Groups.Proof.Pool.Flat
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.LateDefs` for keys on small groups.
/-! # Late secrets -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Lazy
open Common hiding Vec
open Common.Threshold Function Classical
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {α : Type} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ))

/-- The host of the secrets without accepted strings and without the flag. -/
def plainHost : (x : SecOp Γ) → SecSt Γ → PMF (x.Ans × SecSt Γ)
  | .ask z, s => (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) z s.table).map fun r =>
      (r.1, { s with table := r.2, seen := update s.seen z (some r.1) })
  | .make h, s => (ro (V := fun _ => B32) (fun _ => Common.unif B32) h s.names).bind fun a =>
      (ro (V := fun _ => Dig) (fun _ => Common.unif Dig) (h, a.1) s.table).map fun r =>
        (r.1, { s with names := a.2, table := r.2, made := update s.made h (some r.1) })
  | .accept .., s => .pure ((), s)
  | x, s => secHost x s
/-- The state in which the name `h` has the secret `a`, and the commitment that was made for it is in the table. -/
def named (s : SecSt Γ) (h : Name Γ) (a : B32) : SecSt Γ :=
  { s with names := update s.names h (some a), table := (s.made h).elim s.table fun m => update s.table (h, a) (some m) }
/-- Draws the secret of a name that has none yet. -/
def draw (s : SecSt Γ) (h : Name Γ) : PMF (SecSt Γ) := if s.names h = none then (Common.unif B32).map (named s h) else .pure s
/-- The host with late secrets. -/
def lateHost : (x : SecOp Γ) → SecSt Γ → PMF (x.Ans × SecSt Γ)
  | .make h, s => if s.names h = none ∧ s.made h = none then
      (Common.unif Dig).map fun v => (v, { s with made := update s.made h (some v) })
    else (draw s h).bind (plainHost (.make h))
  | .show h, s => (draw s h).bind (plainHost (.show h))
  | x, s => plainHost x s
/-- The base with late secrets. -/
def lateBase (priv set : Bool) : (x : PadOp Γ ⊕ Rest Γ) → BaseSt Γ → PMF (Two (fun _ => Quartet) Rest.Ans x × BaseSt Γ)
  | .inr (.inr (.inl x)), s => (lateHost x s.2.1).map fun r => (r.1, s.1, r.2, s.2.2)
  | x, s => base C priv set x s
def lateLower (priv set split : Bool) := under (lateBase C priv set) (coinLayer (R := Rest.Ans) C split)
def lateFlat (Qa : ℕ) (priv set split : Bool) :
    (x : Mid Γ) → Up Γ × CoinSt Γ × BaseSt Γ → PMF (x.Ans × Up Γ × CoinSt Γ × BaseSt Γ) :=
  under (lateLower C priv set split) (upper ν C Qa)
/-- A run with late secrets. -/
def lateRun (Qa : ℕ) (priv set split : Bool) (D : Prog (Mid Γ) Mid.Ans α) : PMF (End Γ α) :=
  (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)).bind fun K =>
    lawWith (lateBase C priv set) ((D.serve (upper ν C Qa) {}).serve (coinLayer C split) {}) ({ K := K }, {}, {})
theorem mean_lateRun (Qa : ℕ) (priv set split : Bool) (D : Prog (Mid Γ) Mid.Ans α) (φ : End Γ α → ℝ≥0∞) :
    mean (lateRun ν C Qa priv set split D) φ = mean (Common.unif (Party Γ.ρ → Party Γ.ρ → B32)) fun K =>
      mean (lawWith (lateFlat ν C Qa priv set split) D ({}, {}, { K := K }, {}, {})) fun r =>
        φ (((r.1, r.2.1), r.2.2.1), r.2.2.2) := by
  rw [lateRun, mean_bind]
  refine mean_congr _ fun K _ => ?_
  rw [mean_lawWith_serve, mean_lawWith_serve]; rfl

theorem late_ask (z : Point Γ) (s : SecSt Γ) : lateHost (.ask z) s = plainHost (.ask z) s := rfl
theorem late_seen (s : SecSt Γ) : lateHost .seen s = .pure (s.seen, s) := rfl
theorem late_make {h : Name Γ} {s : SecSt Γ} (h₁ : s.names h = none) (h₂ : s.made h = none) :
    lateHost (.make h) s = (Common.unif Dig).map fun v => (v, { s with made := update s.made h (some v) }) := if_pos ⟨h₁, h₂⟩
theorem late_show {h : Name Γ} {s : SecSt Γ} (h₁ : s.names h = none) :
    lateHost (.show h) s = (Common.unif B32).map fun a =>
      (a, { named s h a with seen := (s.made h).elim s.seen fun m => update s.seen (h, a) (some m) }) := by
  simp only [lateHost, draw, if_pos h₁, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  simp only [Function.comp, plainHost, secHost]
  rw [ro_some (v := a) _ (by simp [named]), PMF.pure_map]; rfl
/-- A test of the result alone does not see accepted strings and the flag. -/
theorem mean_plain (p : Prog (SecOp Γ) SecOp.Ans α) (F : α → ℝ≥0∞) :
    mean (lawWith secHost p {}) (fun r => F r.1) = mean (lawWith plainHost p {}) fun r => F r.1 := by
  have e := lawWith_abs (h := secHost) (h' := plainHost) (fun s : SecSt Γ => { s with accepted := ∅, dup := False }) (fun x s => by
    cases x <;> simp only [secHost, plainHost, SecSt.read, PMF.map_comp, PMF.map_bind, PMF.pure_map] <;> rfl) p {}
  rw [← e, mean_map]

end Glaze.Game.Joined.Hybrid.Lazy
