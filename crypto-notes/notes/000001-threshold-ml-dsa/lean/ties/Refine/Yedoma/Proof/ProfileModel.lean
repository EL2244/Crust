import Refine.Yedoma.Proof.Profile
/-! # A valid profile is one of the model -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 orOrder)

theorem exists_piece (g : ℕ → ℕ) (k : ℕ) (h0 : g 0 ≤ k) : ∀ t, k < g t → ∃ i < t, g i ≤ k ∧ k < g (i + 1)
  | 0, h => by omega
  | t + 1, h => if c : k < g t then let ⟨i, a, b⟩ := exists_piece g k h0 t c; ⟨i, by omega, b⟩ else ⟨t, by omega, by omega, h⟩
theorem panel_meets {n size i : ℕ} (hn : n ≤ 32) (O P : Finset (Fin n)) (h0 : 0 < size) (hs : size ≤ O.card)
    (a : ∀ j ∈ O, (panel (setOf (((List.finRange n).filter (· ∈ O)).map (·.val))) i size).val.testBit j → j ∈ P) : size ≤ P.card := by
  generalize hl : ((List.finRange n).filter (· ∈ O)).map (·.val) = l at a
  have mem : ∀ j ∈ l, ∃ x ∈ O, x.val = j := fun j hj => by simpa [← hl] using hj
  have small : ∀ j ∈ l, j < 32 := fun j hj => let ⟨x, _, e⟩ := mem j hj; by have := x.2; omega
  have hc : card (setOf l) = O.card := by
    rw [card_setOf (hl ▸ ((List.nodup_finRange _).filter _).map Fin.val_injective) small, ← hl, List.length_map,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext; simp
  have sub : (listed (panel (setOf l) i size)).toFinset ⊆ P.image (·.val) := fun j hj => by
    have hj := (mem_listed.1 (List.mem_toFinset.1 hj)).2
    obtain ⟨x, hx, rfl⟩ := mem j (testBit_setOf.1 (mem_panel (by omega) hj)).2
    exact Finset.mem_image_of_mem _ (a x hx hj)
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  rwa [List.toFinset_card_of_nodup (listed_nodup _), ← card, card_panel (by omega)] at this
theorem Proof.profileOfModel : ProfileOfModel := fun p h => by
  have s := h.sizes; have o := h.online; have f := h.forms
  refine ⟨⟨by dsimp only [Profile.model]; omega, by dsimp only [Profile.model]; omega, o.2.2.imp_right (·.2), fun x => f.1 x, f.2,
    fun x => ?_, fun O k => ⟨fun _ _ _ _ _ x _ => x, fun P _ P' _ hO a b => ?_⟩, by dsimp only [Profile.model]; omega⟩, rfl,
    Profile.decode_bytes h⟩
  · have x : p.flat = true ∧ p.fixed = true := by simpa [Profile.model] using x
    exact ⟨x.2, f.1 x.1⟩
  · have hO : O.card = p.t := hO
    obtain ⟨i, hi, c1, c2⟩ := exists_piece (cut 1536 · p.t) k (by simp [cut, show 0 ≠ p.t by omega]) p.t (by simp [cut])
    exact panel_meets (n := p.n) (size := p.f + 1) (by omega) O _ (by omega) (hO ▸ (by omega : p.f + 1 ≤ p.t)) fun j hj x =>
      Finset.mem_inter.2 ⟨a i hi c1 c2 j hj x, b i hi c1 c2 j hj x⟩

end Refine.Yedoma
