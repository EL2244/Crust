import Block.Engine.Statement.Party
import Moulin.Proof.Engine.CoinSpread
open Common Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (mean_pull_rows rankIn_inj)
open Classical Finset
open scoped ENNReal
variable {G : Setup}

def Among (T : Finset (Party G)) : Slot G → Prop | .rk j _ | .e2 j _ => j ∈ T | _ => True
theorem column_inj {S T : Finset (Party G)} (h : ∀ j ∈ T, ∀ j' ∈ T, rankIn S j = rankIn S j' → j = j') (a b : Slot G)
    (ha : Among T a) (hb : Among T b) (e : column S a = column S b) : a = b := by
  cases a <;> cases b <;> simp only [column, reduceCtorEq, Column.ph.injEq, Column.e0.injEq, Column.e1.injEq, Column.rk.injEq,
    Column.e2.injEq, Column.e3.injEq] at e
  case rk.rk => rw [h _ ha _ hb e.1, e.2]
  case e2.e2 => rw [h _ ha _ hb e.1, e.2]
  all_goals first | rfl | rw [e]
theorem Scene.Has.among {D : Scene G} {i : ℕ} {s : Slot G} (h : D.Has i s) : Among D.t.old s := by
  cases s <;> first | trivial | exact h.2
def spread (S : Finset (Party G)) (c : Coin1 G) : Fin 256 → Slot G → Fin 16384 → Fin 4 := fun r s => c.1 r (column S s)
theorem mean_spread {S T : Finset (Party G)} (h : ∀ j ∈ T, ∀ j' ∈ T, rankIn S j = rankIn S j' → j = j')
    {_ : Fintype (Fin 256 → Slot G → Fin 16384 → Fin 4)} (g : (Fin 256 → Slot G → Fin 16384 → Fin 4) → ℝ≥0∞)
    (hg : ∀ u u', (∀ r s, Among T s → u r s = u' r s) → g u = g u') :
    mean (PMF.uniformOfFintype (Coins G)) (fun c => g (spread S c.1)) =
      mean (PMF.uniformOfFintype (Fin 256 → Slot G → Fin 16384 → Fin 4)) g := by
  let _ : Fintype (Fin 16384 → Fin 4) := .ofFinite _
  let i1 : Fintype (Fin 256 → Column G → Fin 16384 → Fin 4) := .ofFinite _
  let _ : Fintype Signs := .ofFinite _
  let _ : Fintype (Coin2 × Coin3) := have : Finite Coin2 := inferInstance; .ofFinite _
  refine Eq.trans ?_ (@mean_pull_rows _ _ _ _ _ _ _ _ _ i1 _ (column S) (Among T) (column_inj h) g hg)
  have h1 := mean_flat_prod (α := Coin1 G) (β := Coin2 × Coin3) fun c => g fun r s => c.1.1 r (column S s)
  have h2 := mean_flat_prod (α := Fin 256 → Column G → Fin 16384 → Fin 4) (β := Signs) fun c => g fun r s => c.1 r (column S s)
  simp only [mean_const] at h1 h2
  convert h1.trans h2 <;> rfl
end MoulinBlock.Engine
