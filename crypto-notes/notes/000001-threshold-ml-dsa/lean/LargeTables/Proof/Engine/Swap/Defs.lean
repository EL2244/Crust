import LargeTables.Proof.Engine.Shift.Defs
import LargeTables.Proof.Engine.Move.Slope

/-! The base change from real values to the simulator's own, for hidden values h of the functionality. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common SeedEngine Setting Program
variable {G : Setting} (C C' : Finset G.H) (Pr : G.Program) (y : G.H → G.Pts) (e : G.H → Givens G) (δ : G.H → G.Priv) (h : G.Vals) (v : Option G.Seen)

/-- The new points under the change B. -/
def after (B : G.H → G.Drafts) (j : G.H) : G.Pts := y j + Pr.moved (B j) (e j)
variable (B : G.H → G.Drafts)
def cover (ρ : G.Rg) (t : G.Cover ρ) (j : G.H) : G.P ρ :=
  if j ∈ C' then 0 else ((Pr.cover ρ t).map fun c => Form.at c.2 (after Pr y e B j) - Form.at c.2 (y j)).getD 0
/-- The change of what a value should hold. -/
def rise (ρ : G.Rg) (u : G.Kept ρ) : G.V ρ := match u.how with
  | .values l => ∑ j ∈ Cᶜ, (l.map fun t => t.1 * (G.kind ρ).out (weight ρ j t.2.1.1 * (Form.at [t.2.2] (after Pr y e B j) - Form.at [t.2.2] (y j))) t.2.1.2).sum
  | .elements l => (l.map fun t => t.1 * (G.kind ρ).out (slotsOf ρ (cover C' Pr y e B ρ t.2.2) t.2.1.1) t.2.1.2).sum
/-- The change of the slots of a wire with a draft. -/
def slots (ρ : G.Rg) (x : G.Wire ρ) : G.σ → G.P ρ := match Pr.role ρ x with
  | .drawn => -h.1 ρ x
  | .chosen feed => ∑ p, feed p (δ p)
  | .kept _ => -h.1 ρ x + ∑ w, ((Pr.value ρ w).map fun u => if u.wire = x then
      (rise C C' Pr y e B ρ u + (G.kind ρ).out (h.1 ρ x u.pos.1) u.pos.2) • u.unit else 0).getD 0
  | _ => 0
def bits (ρ : G.Rg) (l : G.Lift ρ) (j : G.H) : G.P G.bit :=
  if j ∈ C' then 0 else (((Pr.lift ρ l).bind (·.form)).map fun φ => Form.at φ (y j) - Form.at φ (after Pr y e B j)).getD 0
/-- The word with the lanes p. -/
def laned (ρ : G.Rg) (p : G.σ → (G.kind ρ).Lane → G.V ρ) : G.H → G.P ρ := (G.kind ρ).fill univ C' (fun s => (G.kind ρ).inn (p s)) 0
/-- The change of ϱ² + ϱ under the change d of ϱ. -/
def squared (ρ : G.Rg) (l : G.Lift ρ) (d : G.H → G.P ρ) (j : G.H) : G.P ρ :=
  if j ∈ C' then 0 else (y j ρ (.seed l) + d j) ^ 2 + (y j ρ (.seed l) + d j) - (y j ρ (.seed l) ^ 2 + y j ρ (.seed l))
/-- The parities that the change of ϱ must have. -/
def parity (ρ : G.Rg) (l : G.Lift ρ) (s : G.σ) : (G.kind G.bit).Lane → G.V G.bit :=
  if Pr.Formed l then (G.kind G.bit).out (slotsOf G.bit (bits C' Pr y e B ρ l) s) else -h.2 ρ l s
/-- Lanes under 2^m with these parities, which keep the square modulo 2^m. -/
def Roots (ρ : G.Rg) (l : G.Lift ρ) (π : G.σ → (G.kind G.bit).Lane → G.V G.bit) (p : G.σ → (G.kind ρ).Lane → G.V ρ) : Prop := ∀ s b,
  (p s b).val < 2 ^ ((Pr.lift ρ l).map (·.m)).getD 0 ∧ ((p s b).val : G.V G.bit) = π s ((G.down ρ l).lane b) ∧
  Pr.gap l * (G.kind ρ).out (slotsOf ρ (squared C' y ρ l (laned C' ρ p)) s) b = 0
def seed (ρ : G.Rg) (l : G.Lift ρ) : G.H → G.P ρ :=
  if Pr.liftRound l = 0 then 0 else laned C' ρ (epsilon (Roots C' Pr y ρ l (parity C' Pr y e h B ρ l)))
def square (ρ : G.Rg) (l : G.Lift ρ) (j : G.H) : G.P ρ := let q := squared C' y ρ l (seed C' Pr y e h B ρ l)
  q j - laned C' ρ (fun s => (G.kind ρ).out (slotsOf ρ q s)) j
/-- One step of the recursion. -/
def next (j : G.H) : G.Drafts :=
  (fun ρ => fun
    | .prog x => (G.kind ρ).fill (Pr.shape ρ x).used C' (slots C C' Pr y e δ h B ρ x) 0 j
    | .seed l => seed C' Pr y e h B ρ l j
    | _ => 0,
  fun ρ => fun | .prog t => cover C' Pr y e B ρ t j | .square l => square C' Pr y e h B ρ l j | _ => 0,
  fun ρ l => bits C' Pr y e B ρ l j)
/-- The change on the wires of the program. -/
def early : G.H → G.Drafts := (next C C' Pr y e δ h)^[Pr.depth + 2] 0
/-- **The base change:** with the change of y₀ that keeps Y on the view v, if Open was sent. -/
def base (j : G.H) : G.Drafts := let B := early C C' Pr y e δ h
  (fun ρ => fun
    | .y₀ t => (v.map fun v => if ρ ∈ Pr.rings then (G.kind ρ).unjoin (-Ring.inverse (Pr.coef ρ v (Pr.atY ρ) (Pr.blocks ρ).length 0) •
        ((Pr.final ρ (Pr.moved (B j) (e j)) v).Y 0 - (Pr.final ρ 0 v).Y 0)) t else 0).getD 0
    | x => (B j).1 ρ x, (B j).2)
/-- The wires that stand after round r, where ϱ counts from the round of its lift. -/
def Ready (r : ℕ) : G.Among := fun _ => fun
  | .prog x => Pr.round x ≤ r | .seed l | .root l | .iota l => Pr.liftRound l ≠ 0 ∧ Pr.liftRound l ≤ r | _ => False
/-- The premises on the data. -/
structure Data : Prop where
  ok : G.Ok
  good : Pr.Good
  sub : C ⊆ C'
  card : #C' = G.f
  zero : ∀ j ∈ C', δ j = 0 ∧ e j = 0
  given : ∀ ρ x, (G.kind ρ).Fits univ ((Pr.shape ρ x).deg G.f) (e · ρ x)
  piece : ∀ ρ x, h.1 ρ x ∈ (Pr.shape ρ x).domain
  clear : ∀ w ∈ v, ∀ ρ ∈ Pr.rings, ∀ i < (Pr.blocks ρ).length, ¬ SeedEngine.Meets (G.kind ρ).node (w.coins (i + 1) ρ).2
/-- Public wires, parities and idle wires have the points that their roles give. -/
def Built (j : G.H) (a : G.Pts) : Prop := ∀ ρ x, match Pr.role ρ x with
  | .idle => a ρ (.prog x) = 0
  | .known m => a ρ (.prog x) = ∑ s, (G.kind ρ).slots.basis s ((G.kind ρ).pts.x j) * m s
  | .parity ρ' l h => a ρ (.prog x) = h ▸ (G.down ρ' l).red (a ρ' (.seed l) + a ρ' (.root l))
  | _ => True
/-- The shifts that the simulator names on the points a. -/
def named (a : G.H → G.Pts) : G.Vals :=
  (fun ρ x => (Pr.shape ρ x).values Cᶜ (a · ρ (.prog x)), fun ρ l s => (G.kind G.bit).out ((G.kind G.bit).extend Cᶜ
    (fun j => (G.down ρ l).red (a j ρ (.seed l) + a j ρ (.root l))) ((G.kind G.bit).slots.a s)))
/-- D is B off the masks of levels and b_y, and there its words vanish on C'. -/
structure Beside (B D : G.H → G.Drafts) : Prop where
  eq : ∀ j ρ x, (∀ i n t, x ≠ .level i n t) → (∀ t, x ≠ .form t) → (D j).1 ρ x = (B j).1 ρ x
  fit : Fit (Pr.Stands Pr.depth) univ (fun j => Pr.moved (D j) (e j)) (slid Pr e D)
  zero : ∀ j ∈ C', Pr.moved (D j) (e j) = 0
end LargeTables.Engine.Swap
