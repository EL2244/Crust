import LargeTables.Statement.Engine.Simulator

/-! The check on values. A family w gives the value of each wire at each slot. -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped TensorProduct
namespace Setting
variable {G : Setting} {ρ : G.Rg}
variable (G) in
abbrev Slotted := G.σ → G.Pts
/-- The values of the polynomials through the points of S. -/
def through (S : Finset G.H) (y : G.H → G.Pts) : G.Slotted := fun s ρ x => (G.kind ρ).extend S (y · ρ x) ((G.kind ρ).slots.a s)
/-- The ideal of the coordinates of a family over Λ~. -/
def spanOf {ι : Type} (ρ : G.Rg) (a : ι → (G.kind ρ).Wide) : Ideal (G.Λ ρ) :=
  Ideal.span {u | ∃ i t, u = (G.kind ρ).T (a i * (G.kind ρ).right ((G.kind ρ).dual t))}
/-- A generator, if the ideal has one. -/
def gen (I : Ideal (G.Λ ρ)) : G.Λ ρ := epsilon fun g => Ideal.span {g} = I
/-- The reply to level i in a view. -/
def Seen.level (v : G.Seen) (i : ℕ) (ρ : G.Rg) : Fin 14 → G.Λ ρ := match v[i + 1]? with | some (.level e, _) => e ρ | _ => 0
namespace Program
variable (P : G.Program) (w : G.Slotted) (v : G.Seen)
/-- All wires that took a slice, but b_y, fit their degrees on S. -/
def FitsOn (S : Finset G.H) (y : G.H → G.Pts) : Prop :=
  ∀ ρ x, P.slice x ≠ 0 → (∀ t, x ≠ .form t) → (G.kind ρ).Fits S ((P.held x).deg G.f) (y · ρ x)
def RowsHold : Prop := ∀ ρ ∈ P.rings, ∀ z : G.Row ρ, P.rowValue w z = 0
/-- The error D after i levels. -/
def error (ρ : G.Rg) (i : ℕ) : G.Λ ρ := ∑ s, let c := P.folded ρ (w s) v i
  ((G.kind ρ).T (∑ n ∈ range ((P.blocks ρ).drop i).prod, c.X s n * c.Y n) - c.Z s)
/-- The true reply at node m + 1 of level i. -/
def trueLevel (ρ : G.Rg) (i : ℕ) (m : Fin 14) : G.Λ ρ :=
  let k := G.kind ρ; let b := (P.blocks ρ).getD i 0; let B := ((P.blocks ρ).drop (i + 1)).prod
  ∑ s, k.T (∑ n ∈ range B, k.fold b B ((P.folded ρ (w s) v i).X s) (k.node (m + 1)) n * k.fold b B (P.folded ρ (w s) v i).Y (k.node (m + 1)) n) -
    mask ρ (w (G.nodeAt m).2) i m
/-- The blind in slot s, its value b (read in slot 1 and some lane), and the rest γ. -/
def blindAt (ρ : G.Rg) (s : G.σ) : (G.kind ρ).Wide := (G.kind ρ).join (w s ρ <| .blind ·)
def blindValue (ρ : G.Rg) : G.Λ ρ :=
  if h : Nonempty (G.kind ρ).Lane then ∑ t, (G.kind ρ).out (w G.base ρ (.blind t)) h.some • (G.kind ρ).coords t else 0
def gamma (ρ : G.Rg) (s : G.σ) : (G.kind ρ).Wide := blindAt w ρ s - blindValue w ρ ⊗ₜ 1
variable (o : (ρ : G.Rg) → G.σ → (G.kind ρ).Wide)
def delta (ρ : G.Rg) (s : G.σ) : (G.kind ρ).Wide := (P.final ρ (w s) v).Y 0 - o ρ s
/-- The ideal I* of δ and γ. -/
def star (ρ : G.Rg) : Ideal (G.Λ ρ) := spanOf ρ (P.delta w v o ρ) ⊔ spanOf ρ (gamma w ρ)
/-- S, the true reply of Blind plus μ_*. -/
def blindSum (ρ : G.Rg) : G.Λ ρ := ∑ s, let c := P.final ρ (w s) v
  (G.kind ρ).T (blindAt w ρ s * (o ρ s * c.X s 0 - (G.kind ρ).eps * c.Z s ⊗ₜ 1))
/-- A change d of x₀ and of the masks of levels in one ring that keeps all true replies of levels. -/
def Slides (ρ : G.Rg) (d : G.Slotted) : Prop :=
  (∀ s ρ' x, d s ρ' x ≠ 0 → ρ' = ρ ∧ ((∃ t, x = .x₀ t) ∨ ∃ i n t, x = .level i n t ∧ i.val < (P.blocks ρ).length)) ∧
  ∀ i < (P.blocks ρ).length, ∀ m : Fin 14, m.val < 2 * (P.blocks ρ).getD i 0 - 2 → P.trueLevel (w + d) v ρ i m = P.trueLevel w v ρ i m
/-- The mask x₀ does not spread S over the ideal I. -/
def Stuck (ρ : G.Rg) (I : Ideal (G.Λ ρ)) : Prop := ¬ ∃ d, P.Slides w v ρ d ∧ P.blindSum (w + d) v o ρ - P.blindSum w v o ρ = gen I
/-- The true reply to Open. -/
def trueOpen (ρ : G.Rg) (s : G.σ) : (G.kind ρ).Wide := (P.final ρ (w s) v).Y 0
/-- What the middle game adds to the last message of Blind, so that S = b D + r g for the generator g of I*. -/
def offset (r : G.Ver) (ρ : G.Rg) : G.Λ ρ :=
  blindValue w ρ * P.error w v ρ (P.blocks ρ).length + r ρ * gen (P.star w v o ρ) - P.blindSum w v o ρ
/-- The true reply less the reply. -/
def slip (ρ : G.Rg) (i : ℕ) (m : Fin 14) : G.Λ ρ := P.trueLevel w v ρ i m - v.level i ρ m
/-- The ideal of all rows and all slips in a ring with further rows, and else that of D. -/
def reach (ρ : G.Rg) : Ideal (G.Λ ρ) := if Nonempty (G.Further ρ) then Ideal.span {x | (∃ z : G.Row ρ, x = algebraMap _ _ (P.rowValue w z)) ∨
    ∃ i < (P.blocks ρ).length, ∃ m : Fin 14, m.val < 2 * (P.blocks ρ).getD i 0 - 2 ∧ x = P.slip w v ρ i m}
  else Ideal.span {P.error w v ρ (P.blocks ρ).length}
/-- What the second middle game adds, so that S is uniform on this ideal and I*. -/
def widened (r : G.Ver) (ρ : G.Rg) : G.Λ ρ := r ρ * gen (P.reach w v ρ ⊔ P.star w v o ρ) - P.blindSum w v o ρ
/-- No coin of a level meets a node. -/
def Clear : Prop := ∀ ρ ∈ P.rings, ∀ i < (P.blocks ρ).length, i + 1 < v.length → ¬ Meets (G.kind ρ).node (v.coins (i + 1) ρ).2
end Program
end Setting
end LargeTables
