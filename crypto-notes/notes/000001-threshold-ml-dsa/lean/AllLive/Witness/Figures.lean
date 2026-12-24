import AllLive.Witness.Statement
import AllLive.Witness.FiguresCoarse
/-! # The tables of the rows meet the conditions of the masked sum -/
namespace AllLive.Witness

theorem ok_narrow5of9 : tableOk narrow5of9 (8060 / 10 ^ 4) (260 / 10 ^ 8) (22605 / 10 ^ 11) (515 / 10 ^ 5) := by decide +kernel
theorem figures_narrow5of9 {g} (hg : g ≤ narrow5of9.N) (α) : Nonempty (Figures narrow5of9 g α) :=
  figures_of ok_narrow5of9 (by decide +kernel) (by decide +kernel) hg α
theorem ok_narrow7of10 : tableOk narrow7of10 (7701 / 10 ^ 4) (88 / 10 ^ 8) (2440 / 10 ^ 11) (187 / 10 ^ 5) := by decide +kernel
theorem figures_narrow7of10 {g} (hg : g ≤ narrow7of10.N) (α) : Nonempty (Figures narrow7of10 g α) :=
  figures_of ok_narrow7of10 (by decide +kernel) (by decide +kernel) hg α
theorem ok_narrow11of15 : tableOk narrow11of15 (7743 / 10 ^ 4) (106 / 10 ^ 8) (2529 / 10 ^ 11) (194 / 10 ^ 5) := by decide +kernel
theorem figures_narrow11of15 {g} (hg : g ≤ narrow11of15.N) (α) : Nonempty (Figures narrow11of15 g α) :=
  figures_of ok_narrow11of15 (by decide +kernel) (by decide +kernel) hg α
theorem ok_narrow13of19 : tableOk narrow13of19 (7983 / 10 ^ 4) (4244 / 10 ^ 8) (40389 / 10 ^ 11) (923 / 10 ^ 5) := by decide +kernel
theorem figures_narrow13of19 {g} (hg : g ≤ narrow13of19.N) (α) : Nonempty (Figures narrow13of19 g α) :=
  figures_of ok_narrow13of19 (by decide +kernel) (by decide +kernel) hg α
theorem ok_narrow17of25 : tableOk narrow17of25 (8056 / 10 ^ 4) (18592 / 10 ^ 8) (137188 / 10 ^ 11) (1818 / 10 ^ 5) := by decide +kernel
theorem figures_narrow17of25 {g} (hg : g ≤ narrow17of25.N) (α) : Nonempty (Figures narrow17of25 g α) :=
  figures_of ok_narrow17of25 (by decide +kernel) (by decide +kernel) hg α
theorem ok_stock3of5 : tableOk stock3of5 (6211 / 10 ^ 4) (137 / 10 ^ 8) (2440 / 10 ^ 11) (200 / 10 ^ 5) := by decide +kernel
theorem figures_stock3of5 {g} (hg : g ≤ stock3of5.N) (α) : Nonempty (Figures stock3of5 g α) :=
  figures_of ok_stock3of5 (by decide +kernel) (by decide +kernel) hg α
theorem ok_stock4of7 : tableOk stock4of7 (6130 / 10 ^ 4) (180 / 10 ^ 8) (2440 / 10 ^ 11) (210 / 10 ^ 5) := by decide +kernel
theorem figures_stock4of7 {g} (hg : g ≤ stock4of7.N) (α) : Nonempty (Figures stock4of7 g α) :=
  figures_of ok_stock4of7 (by decide +kernel) (by decide +kernel) hg α
theorem ok_stock5of9 : tableOk stock5of9 (6066 / 10 ^ 4) (227 / 10 ^ 8) (2764 / 10 ^ 11) (229 / 10 ^ 5) := by decide +kernel
theorem figures_stock5of9 {g} (hg : g ≤ stock5of9.N) (α) : Nonempty (Figures stock5of9 g α) :=
  figures_of ok_stock5of9 (by decide +kernel) (by decide +kernel) hg α
theorem ok_stock7of10 : tableOk stock7of10 (5397 / 10 ^ 4) (207 / 10 ^ 8) (2440 / 10 ^ 11) (217 / 10 ^ 5) := by decide +kernel
theorem figures_stock7of10 {g} (hg : g ≤ stock7of10.N) (α) : Nonempty (Figures stock7of10 g α) :=
  figures_of ok_stock7of10 (by decide +kernel) (by decide +kernel) hg α
theorem figures_rows : ∀ r ∈ rows, ∀ g ≤ r.N, ∀ α, Nonempty (Figures r g α) := by
  intro r hr g hg α
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [figures_narrow5of9 hg α, figures_narrow7of10 hg α, figures_narrow11of15 hg α, figures_narrow13of19 hg α, figures_narrow17of25 hg α,
    figures_stock3of5 hg α, figures_stock4of7 hg α, figures_stock5of9 hg α, figures_stock7of10 hg α]
theorem figuresMet : FiguresMet := figures_rows
end AllLive.Witness
