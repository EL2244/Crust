import Refine.FrazilRobust.Proof.Profile.Facts
import Refine.Frazil.Proof.Profile.Served
import Refine.SeedEngine.Proof.Gr
/-! # More facts on the robust rows -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
variable {p : Profile}

theorem ring_spec (h : Robust p) (a : Usize) (ha : a.val < 2) : Profile.ring p a ⦃ r => r.val = 17 - a.val ⦄ :=
  spec_mono (Frazil.Proof.ring_spec p a ha) fun _ e => e.trans (h.ringBits _)
theorem digits_le (h : Robust p) : 11 ≤ p.digits.val ∧ p.digits.val ≤ 12 := by
  obtain ⟨-, -, -, -, d⟩ := h.row
  split at d <;> omega
theorem degree_le (h : Robust p) : Degree (deg p) ∧ deg p ≤ 8 ∧ p.n.val + p.slots.val - 1 < 2 ^ deg p :=
  ⟨h.tabled.degree.1, h.tabled.deg_le.2.1, h.tabled.degree.2⟩
theorem take_next {α : Type} [Inhabited α] {l : List α} {g : ℕ} (h : g < l.length) : l.take (g + 1) = l.take g ++ [l[g]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos l g h]; rfl
theorem size_spec (p : Profile) (a : Usize) (ha : a.val < 2) : Array.index_usize p.panels a ⦃ r => r.val = panelSize p a.val ⦄ := by
  rw [SeedEngine.Proof.Gr.aget _ _ (by simpa using ha), spec_ok, panelSize, SeedEngine.Proof.Gr.nats_at]

end Refine.FrazilRobust.Proof.Values
