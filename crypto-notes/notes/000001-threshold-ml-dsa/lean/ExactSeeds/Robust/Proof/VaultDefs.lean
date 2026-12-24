import ExactSeeds.Robust.Statement.Simulation
import Common.Tools.OracleTable
/-! The hidden masks as a host that shows true replies, and a host that draws them. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open scoped ENNReal
variable {Γ : Profile} (G : Engine Γ)

/-- A call shows, for each position `a`, the values at the places `S a` of a function `f a` of all hidden masks. The own mask of a place lies
under the label `tag a`. -/
structure Show where (tag : Fin G.most → G.Tag) (S : Fin G.most → G.Spot → Prop) (f : Fin G.most → (G.Tag → G.One) → G.One)
structure VaultLog where (done : G.Tag → G.Spot → Prop) (foul : Prop)
variable {G}
def VaultLog.start : VaultLog G := ⟨fun _ _ => False, False⟩
/-- The place is one of a level. -/
def IsLevel (y : G.Spot) : Prop := ∃ au c n m, y = .level au c n m
/-- The value at `y` is its own mask times a unit plus a constant, or at a level a function of the masks of other kinds less its own
mask. -/
def Hides (tag : G.Tag) (f : (G.Tag → G.One) → G.One) (y : G.Spot) : Prop :=
  if IsLevel y then ∃ g : (G.Tag → G.One) → y.V, (∀ w w', (∀ x z, ¬ IsLevel z → w x z = w' x z) → g w = g w') ∧ ∀ w, f w y = g w - w tag y
  else ∃ (b : y.V) (e : y.Vˣ), ∀ w, f w y = b + e * w tag y
/-- The log after a call. A place under a label shows once. -/
def VaultLog.note (L : VaultLog G) (x : Show G) : VaultLog G where
  done tag y := L.done tag y ∨ ∃ a, x.tag a = tag ∧ x.S a y
  foul := L.foul ∨ ∃ a y, x.S a y ∧ (L.done (x.tag a) y ∨ ¬ Hides (x.tag a) (x.f a) y ∨ ∃ a', a' ≠ a ∧ x.tag a' = x.tag a ∧ x.S a' y)
/-- The true values, from the masks of `C⁺` in `w`. -/
def vaultReal (w : G.Streams) (x : Show G) (L : VaultLog G) : PMF (G.Msg × VaultLog G) :=
  .pure (fun a y => if x.S a y then x.f a (w.mask · G.plus) y else 0, L.note x)
/-- Uniform values. -/
def vaultIdeal (x : Show G) (L : VaultLog G) : PMF (G.Msg × VaultLog G) :=
  (unif G.Msg).map fun u => (fun a y => if x.S a y then u a y else 0, L.note x)
/-- Off a foul, true values are uniform. -/
def VaultLe : Prop := ∀ (Γ : Profile) (G : Engine Γ) (α : Type) (p : Prog (Show G) (fun _ => G.Msg) α) (F : α → ℝ≥0∞),
  mean (unif G.Streams) (fun w => mean (lawWith (vaultReal w) p .start) fun r => ind (¬ r.2.foul) * F r.1) ≤
    mean (lawWith vaultIdeal p .start) fun r => F r.1
end ExactSeeds.Robust.Proof
