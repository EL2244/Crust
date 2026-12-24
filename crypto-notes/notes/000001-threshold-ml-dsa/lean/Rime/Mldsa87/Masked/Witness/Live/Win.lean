import Rime.Mldsa87.Masked.Witness.Live.Toy
import Rime.Mldsa87.Masked.Witness.Spec
import Rime.Mldsa87.Witness.Live.Win
open Rime.Mldsa87.MaskedForm.Bound
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Live
open Classical Finset Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Live (toyWorld toyF use_piece use_id lead_some toy_verifies)
attribute [local irreducible] keyCheck gaussianSample
theorem passes : Passes := fun ρ he W => by
  obtain ⟨a, b, c⟩ := piece_rows ρ he
  rcases c with c | ⟨g, c⟩
  · exact Live.rate_pos (G := Masked.setting ρ W) (.inl (.inr fun x => by simp [Row.keeps, c]))
  exact Live.rate_pos (G := Masked.setting ρ W) (a.imp .inl fun h =>
    ⟨Live.draw_gauss g ▸ samp_zero _ (c (.inr h)), by simp only [Row.keeps, keyCheck_zero _ _ _ _ b, Bool.or_true]⟩)
theorem met_at (ρ) (hl : ρ ∈ rows.take 2) (C : Finset (Fin ρ.n)) (h) (hh : h ∉ C) (a : #C ≤ ρ.t - 1) (b : ρ.t - 1 ≤ ρ.n) :
    ∃ W : World ρ.n, #W.C = #C ∧ MetBy (Masked.signer ρ W) := by
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ C) a (by simpa using b)
  let F := toyF ((ρ.vp1, 256), ρ.vp2, 256) (fun _ => 0) fun _ _ => 0
  have f := rowToy_fit ρ hl C h F (fun _ _ => use_piece ..) fun _ _ _ => use_id ..
  obtain ⟨ld, e⟩ := lead_some (G := (rowToy ρ C h F).G) f.one f.le ⟨D, d⟩
  exact ⟨toyWorld ρ.n C h F, rfl, by show 1 ≤ 99; decide, by show 1 ≤ 99; decide, ⟨D, d⟩, ld,
    ⟨hh, s, e, by show 99 ≤ _; norm_num, toy_verifies⟩,
    Live.metBy (y := rowToy ρ C h F) f (Masked.signer ρ _) (masked_given ρ _)⟩
theorem met_rows : ∀ z ∈ sizes, ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W : World ρ.n, #W.C = z.2.2 ∧ MetBy (Masked.signer ρ W) := by
  have m₀ : rows[0]'(by decide) ∈ rows.take 2 := List.mem_iff_getElem.2 ⟨0, by decide, by simp⟩
  have m₁ : rows[1]'(by decide) ∈ rows.take 2 := List.mem_iff_getElem.2 ⟨1, by decide, by simp⟩
  simp only [sizes, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨_, List.mem_of_mem_take m₁, rfl, rfl, met_at _ m₁ ({1} : Finset (Fin 3)) (0 : Fin 3)
      (notMem_singleton.2 (by decide : (0 : Fin 3) ≠ 1)) (by decide) (by decide)⟩,
    ⟨_, List.mem_of_mem_take m₀, rfl, rfl, met_at _ m₀ ({1} : Finset (Fin 2)) (0 : Fin 2)
      (notMem_singleton.2 (by decide : (0 : Fin 2) ≠ 1)) (by decide) (by decide)⟩,
    _, List.mem_of_mem_take m₀, rfl, rfl, met_at _ m₀ (∅ : Finset (Fin 2)) (0 : Fin 2) (notMem_empty _) (by decide) (by decide)⟩
end Rime.Mldsa87.MaskedForm.Live
