import Block.Engine.Proof.FormProg
import Moulin.Proof.Engine.FormAlgRing
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Hiding.cong_iff_red Hiding.red Hiding.red_cen Hiding.red_pos Hiding.red_smul Hiding.upload_cong)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {N : ℕ} {x y : O}

attribute [local irreducible] cen pos upload
section
variable {D : Scene G} {j : Party G} {a : Draws G} {m : Field G → O} {R : Slot G → O}
theorem Read.ka (h : Read D j a m R) (r : Fin 1) :
    red QK (D.V (.ka r)) = red QK (D.s.ka r * (a.b 0 + R .sk) + nth a.b (2 + r) + R (.e0 r)) := by
  obtain ⟨-, rfl, keys, rfl⟩ := h
  have e : red QK (a.msg D j (.ka r)) = red QK (D.s.ka r * a.b 0 + nth a.b (2 + r)) := by
    show red QK (pos QK _) = _; rw [red_pos]; simp only [padded, Pi.zero_apply, add_zero]; rfl
  simp only [Scene.rest, map_add, map_mul, red_cen, map_sub, e]; ring
theorem Read.kb (h : Read D j a m R) (r : Fin 1) :
    red QK (D.V (.kb r)) = red QK (Γ • (a.b 0 + R .sk) - D.s.ka r * (a.b 1 + R .uk) + nth a.b (3 + r) + R (.e1 r)) := by
  obtain ⟨-, rfl, keys, rfl⟩ := h
  have e : red QK (a.msg D j (.kb r)) = red QK (Γ • (a.b 0) - D.s.ka r * a.b 1 + nth a.b (3 + r)) := by
    show red QK (pos QK _) = _; rw [red_pos]; simp only [padded, Pi.zero_apply, add_zero]; rfl
  simp only [Scene.rest, map_add, map_mul, red_cen, map_sub, e, red_smul]; ring
theorem Read.ph (h : Read D j a m R) {k : Fin 656} (hk : k ∈ D.cts) :
    red Q (D.phase (a.sec j) k + R (.ph k)) = red Q (D.ct k - D.s.a k * (a.b 0 + R .sk)) := by
  obtain ⟨-, rfl, keys, rfl⟩ := h
  have e : red Q ((π0 : ℤ) • a.msg D j (.ct k)) = red Q (D.s.a k * a.b 0 + a.n k - res D (a.sec j) k) := by
    rw [show a.msg D j (.ct k) = upload (D.s.a k * a.b 0 + a.n k + 0) from if_pos hk, add_zero]
    exact cong_iff_red.1 (upload_cong _)
  have e' : D.phase (a.sec j) k = a.n k - res D (a.sec j) k := rfl
  simp only [Scene.rest, Scene.ct, map_add, map_sub, map_mul, red_cen, red_smul, e'] at e ⊢
  linear_combination -e
end
end MoulinBlock.Engine.Hiding
