import Gyre.Engine.Proof.Core
import Gyre.Online.Main
/-! # From the middle game to the claims -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset

theorem realizes_of (G : gyre.Good) (hG : Opens G) (h : ToMiddle) : Realizes := fun p H E 𝒜 NG N qG a ok hb =>
  ⟨(h p gyre G H E 𝒜 NG N qG a ok hb).trans_eq (by simp only [middle_online H E _ N G hG]), fun g => starts H E g N 𝒜⟩
theorem unforgeable_of (h : Realizes) : Unforgeable := fun p H E 𝒜 NG N qG a L ok hb hL => by
  obtain ⟨h1, h2⟩ := h p H E 𝒜 NG N qG a ok hb
  refine h1.trans (add_le_add_left ?_ _)
  refine (sum_le_sum fun g _ => (Online.unforgeable H E N L _ (h2 g) hL).1).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
/-- A form of `gyre.Good` on Gyre's own draws opens what they open. -/
theorem opens_of (G : gyre.Good) (e : G.Draw ≃ Draw)
    (h : ∀ A d δ, G.ready A d δ = (e δ).ready A fun k => d.getD k 0) : Opens G := fun H E k x => by
  let _ := G.fin; let _ := G.inh
  rw [← unif_map_equiv e, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun δ => ?_)
  show (finish H _ _ _ (G.ready _ x.1 δ) _).run.1 = _
  rw [h, finish_run]; rfl
end Gyre.Engine
