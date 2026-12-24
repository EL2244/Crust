import MoulinTables.Witness.Two.Engine.Met

/-! # Two rounds: each profile in bounds has a deployment on one slot, and the row 17 of 25 on nine with any panels -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset Function Classical SeedEngine SeedEngine.Setting Opened Opened.Witness
open _root_.MoulinTables.Two.Run.Frame
open SeedEngine.Witness (wideCover wide_ok)
open MoulinCores (bits)
open MoulinCores.Join
open MoulinTables.Two.Witness (large)

/-- **One slot.** The topmost bound holds with its figure, and is under `2^-92.9` on blank outputs, for each profile in bounds in which `f + 2` to 25 holders all prepare. -/
theorem site_topmost {p : Profile} (h : Site p 0) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25) {d : Chains} (fit : ChainsFit d) (dev : p.dev = devs p.row.n d) :
    ∃ F : Frame p, Fintype.card F.R.Slot = 1 ∧ F.most = 128 ∧ ∃ D : F.Deployment, Topmost D d (1.002 * bits 94) ∧ Below D d (1.002 * bits 94) ∧ Met D d := by
  obtain ⟨F, -, z, fam, D, B, -⟩ := plain_built h h.ok.sizes.2.1.1 (n := 2 ^ 17) le_rfl N
  have T := B.topmost fit dev N.2 z fam (.inl rfl)
  exact ⟨F, z.slots.1, z.most, D, T, T.below N.2 z.most.le (by rw [bits_ofNat 117, bits_ofNat 94]; norm_num), B.met fit ⟨by omega, N.2⟩ z fam⟩

variable (w : Name → Fin (5 * 256) → Finset (Fin 25)) (v : Name → Fin (6 * 256) → Finset (Fin 25)) (σ : ℝ × ℝ)
/-- The row with other panels and widths. -/
@[reducible] def shaped : Profile := { large with wide := w, narrow := v, dev := σ }
theorem spare_shaped (h : Site (shaped w v σ) 8) (g) : (frame h (wideCover ∅).family g).Spare := by
  have same {d d' : DecidableEq (Fin 25)} {j O} {S : Finset (Finset (Fin 25))} (z : @insert _ _ (@instInsert _ d) j O ∈ S) :
      @insert _ _ (@instInsert _ d') j O ∈ S := Subsingleton.elim d d' ▸ z
  have anchor (A : Finset (Fin 25)) (hA : 25 ≤ #A + 8) : ∃ O ⊆ A, #O = 9 ∧ ∀ j ∉ O, insert j O ∈ (wideCover ∅).family := by
    have := card_add_card_compl A
    rw [Fintype.card_fin] at this
    obtain ⟨O, o₁, o₂, o₃⟩ := (wide_ok Aᶜ (by omega)).2.2.2.2.2
    exact ⟨O, fun j hj => by_contra fun z => disjoint_left.1 o₂ hj (mem_compl.2 z), o₁, fun j hj => same (o₃ j hj)⟩
  refine ⟨(by decide : 2 * 8 + Fintype.card (Fin 9) ≤ #(univ : Finset (Fin 25))), (by decide : Fintype.card (Fin 9) ≤ 8 + 1),
    (wide_ok ∅ (by simp)).2.2.2.2.1, fun A _ hA => ?_⟩
  obtain ⟨O, o₁, o₂, o₃⟩ := anchor A hA
  exact ⟨O, o₁, o₂, fun j _ hj => same (o₃ j hj)⟩
/-- **Nine slots,** on row 2 at 17 of 25 beside 8, for all panels in bounds and all chains that fit and are wide enough. The figure is `1.003 · 2^-117`. -/
theorem nine_topmost {d : Chains} (fit : ChainsFit d) (h : Site (shaped w v (devs 18 d)) 8) : ∃ F : Frame (shaped w v (devs 18 d)),
    Fintype.card F.R.Slot = 9 ∧ F.most = 128 ∧ ∃ D : F.Deployment, Topmost D d (1.003 * bits 117) ∧ Below D d (1.003 * bits 117) ∧ Met D d := by
  obtain ⟨F, -, z, fam, D, B, -⟩ := packed_built h _ nofun (n := 2 ^ 17) le_rfl ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ (spare_shaped w v _ h _) covers_few
  have T := B.topmost fit rfl le_rfl z fam (.inr ⟨rfl, rfl⟩)
  exact ⟨F, z.slots.1, z.most, D, T, T.below le_rfl z.most.le (by linarith [bits_pos 117]), B.met fit ⟨(by decide : 0 < 25), le_rfl⟩ z fam⟩

end MoulinTables.Two.Run.Witness
