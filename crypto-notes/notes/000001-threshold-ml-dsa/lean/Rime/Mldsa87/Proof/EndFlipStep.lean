import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Mldsa87.Proof.IdealSpec
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

structure Info (ρ : Row) (T : ℕ) where
  (tk : Fin T) (d : Data ρ) (mu : Dig) (v : View ρ) (β : Fin ρ.K → Fin ρ.n → Fin (2 ^ 128)) (p : Fin ρ.K → Option Pick)
def probe (s : Slots ρ T) (y : Bytes) : X ρ T Cn (Option (Info ρ T)) := if y.length = 1088 then do
    let mu : Dig := fun i => y.getD i 0; let g ← cell (.gm (head mu))
    if h : ∃ x : Fin T × Data ρ, Named x.1 mu g ∧ s x.1 = some x.2 then do
      let x := addr .plain h.choose.2 h.choose.1 mu; let v ← view O .plain h.choose.2 h.choose.1 mu
      let β ← cell (.coins x); let p ← each ρ.K fun k => pick (read O .plain s) ρ.filt (v.x k)
      pure (some ⟨h.choose.1, h.choose.2, mu, v, β, p⟩)
    else pure none
  else pure none
def close (o : Dig × Bytes) (s : State ρ T) : X ρ T Cn (Option (Bytes × Option (Info ρ T)) × State ρ T) :=
  (·, s) <$> s.dealt.elim (pure none) fun t => do
    (← accepted (read O .plain s.slots) ⟨s.rho, s.A, high t.2⟩ o.1 o.2).elim (pure none) fun y =>
      (fun i => some (y, i)) <$> probe O s.slots y
abbrev Res (ρ : Row) (T : ℕ) := Option (Bytes × Option (Info ρ T)) × State ρ T
def given (r : Res ρ T) : ℝ≥0∞ := if ¬ r.2.lost ∧ ∃ y i, r.1 = some (y, i) ∧ y ∉ r.2.given then 1 else 0
def unset (r : Res ρ T) : ℝ≥0∞ :=
  if ¬ r.2.lost ∧ ∃ y i, r.1 = some (y, i) ∧ ¬ ∃ e ∈ i, ∃ k, e.d.All e.β k ∧ e.v.Lone k ∧ e.v.x k = y then 1 else 0
structure Label (ρ : Row) (T : ℕ) where (tk : Fin T) (d : Data ρ) (mu : Dig) (k : Fin ρ.K) (i : Fin ρ.n)
def label (r : Res ρ T) : Option (Label ρ T) := match r.1 with
  | some (y, some e) => if h : ∃ ki : Fin ρ.K × Fin ρ.n, e.d.a.fits ∧ e.v.Lone ki.1 ∧ e.v.x ki.1 = y ∧ ki.2 ∈ e.d.a.H ∧
      (e.p ki.1 = none ∨ r.2.used e.tk ki.2 ≠ some (some e.mu)) then some ⟨e.tk, e.d, e.mu, h.choose.1, h.choose.2⟩ else none
  | _ => none
def flipped (L : Label ρ T) (b : Bool) (r : Res ρ T) : ℝ≥0∞ :=
  if ¬ r.2.lost ∧ label r = some L ∧ ∃ y e, r.1 = some (y, some e) ∧ (∀ j ∈ L.d.a.H, j ≠ L.i → heads ρ (e.β L.k j)) ∧
    heads ρ (e.β L.k L.i) = b then 1 else 0

section
variable (g : (z : Cell ρ T) → z.Ans Cn)
theorem read_plain (s : Slots ρ T) : read O .plain s = fun y => cell (Cn := Cn) (.f y) := by
  funext y; simp [read]
theorem hidden_plain (d : Data ρ) (tk : Fin T) (mu : Dig) : hidden (Cn := Cn) .plain d tk mu = pure none := by
  simp [hidden]
theorem addr_plain (d : Data ρ) (tk : Fin T) (mu : Dig) : addr .plain d tk mu = (some d, tk, mu) := by simp [addr]
def vw (d : Data ρ) (tk : Fin T) (mu : Dig) : View ρ := Hop.eval g (view O .plain d tk mu)
def pk (y : Bytes) : Option Pick := Hop.eval g (pick (fun y => cell (Cn := Cn) (.f y)) ρ.filt y)
theorem noDraw_view (d : Data ρ) (tk : Fin T) (mu : Dig) : NoDraw (view (Cn := Cn) O .plain d tk mu) := by
  unfold view
  rw [hidden_plain]
  have op (o : Option (Hidden ρ Cn)) (k : Fin ρ.K) : NoDraw (opened (T := T) O d o k) := by
    unfold opened
    cases o.filter (fun h => d.All h.β k) with
    | none => trivial
    | some h => exact noDraw_map _ (noDraw_call _)
  exact noDraw_bind (noDraw_call _) fun s => noDraw_bind trivial fun o =>
    noDraw_bind (noDraw_each fun k => op o k) fun _ => trivial
theorem noDraw_pick (y : Bytes) : NoDraw (pick (fun y => cell (Cn := Cn) (ρ := ρ) (T := T) (.f y)) ρ.filt y) :=
  noDraw_bind (noDraw_map _ (noDraw_call _)) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
theorem fixed_view (d : Data ρ) (tk : Fin T) (mu : Dig) : fixed g (view O .plain d tk mu) = .pure (vw O g d tk mu) :=
  fixed_eval (g := g) (noDraw_view O d tk mu)
end
end Rime.Mldsa87.Ideal.Flipping
