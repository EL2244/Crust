import SeedEngine.Main
import SeedEngine.Witness.PagesBits
import SeedEngine.Witness.PagesLinked
import SeedEngine.Witness.ProgramAtSize

/-! # Programs with a link and pages of bits at the sizes in use -/
noncomputable section
namespace SeedEngine.Witness.Lanes
open Common Finset Function Classical Setting Sizes

/-- **The premises of `PagedAtSize` can be met** by programs with a link that read their weights at positions of their own, with 47
pages of 92 bytes. -/
theorem paged_close (Z : Sizes) (pos : Fin 2 ⊕ ((G Z).Sums × Fin 4) ⊕ (G Z).Sums ≃ Fin 47) :
    let X := profile (n := names Z.N) (parse Z) Z.N
    let Y := Pages.spare Z (names Z.N) pos Pages.strings
    (G Z).Ok ∧ (G Z).Sized 256 ∧ (G Z).Rings 256 X.used ∧ Y.Near (1 / 2 ^ 260) ∧ ∃ M, X.Ok M ∧
      ∀ (α : Type) (A : Prog ((G Z).Call ⊕ Y.Raw) (Two (Call.Ans (G Z)) Y.Ans) α) (N : Counts) (m : ℕ), N.Paged m A →
        Counts.Capped { N with hashes := N.hashes + m } X →
        statDist ((Y.world (realStart X) (engine X)).law A) ((Y.world (idealStart X M) (joint X M)).law A) <
          1 / 2 ^ 120 + 1 / 2 ^ 129 := by
  intro X Y
  obtain ⟨ok, sized, rings, M, hM, -⟩ := close_of_rings (X := X) (Z.few.trans (by norm_num)) (lanes_ok Z).2.1
  have near : Y.Near (1 / 2 ^ 260) := (Pages.spare_near Z (names Z.N) pos Pages.strings).trans (by
    rw [Fintype.card_fin]
    set_option exponentiation.threshold 800 in norm_num)
  exact ⟨ok, sized, rings, near, M, hM, fun α A N m h cap => (pagedAtSize _ ok X M hM 256 (.inl sized) rings Y near α A N m h cap).1⟩

end SeedEngine.Witness.Lanes
