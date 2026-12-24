import Rime.Estimates.Repair.Witness.Controls.Answer
import Rime.Estimates.Repair.Witness.Controls.Coin
import Rime.Estimates.Repair.Witness.Controls.Id
import Rime.Estimates.Repair.Witness.Controls.MoveAll
import Rime.Estimates.Repair.Witness.Live.All
import Rime.Estimates.Repair.Witness.Live.KeyTop
namespace Rime.Estimates.Repair
open Rime.Estimates.Live (row row_mem row_sizes row_hinted row_good row_harsh rowW)
open Rime.Estimates.Repair.Control
attribute [local irreducible] keyCheck gaussianSample in
theorem Control.claims : Control.Claims := by
  obtain ⟨t, n, k⟩ := row_sizes
  have four : 4 < row.n := by omega
  have e : (Finset.Iio (⟨4, four⟩ : Fin row.n)).card = 4 := Fin.card_Iio _
  have hh : (⟨4, four⟩ : Fin row.n) ∉ Finset.Iio (⟨4, four⟩ : Fin row.n) := Finset.notMem_Iio_self
  have hj : (⟨0, by omega⟩ : Fin row.n) ∈ Finset.Iio (⟨4, four⟩ : Fin row.n) := Finset.mem_Iio.2 (Fin.mk_lt_mk.2 (by omega))
  refine ⟨voidRefused, restRefused, ⟨row, row_mem, t, n, k, row_hinted, rowW row (Finset.Iio ⟨4, four⟩) ⟨4, four⟩ fun _ => 0,
    ⟨e, by decide, hh, Live.toyScheme_binds⟩, Live.toyKem_sound _ _ _ _, fun M => ?_⟩, answers⟩
  exact ⟨loadEnds_rest row_good Live.row_noised row_harsh hh, idEnds row_good hh (by omega) hj rfl,
    coinEnds row_good _ _ _ hh hj _, moveControls row_good _ _ _ (by omega) (by omega) M⟩
theorem witnesses : Live.Claims ∧ Control.Claims ∧ ∀ M : Caps, @Live.Lucky M := ⟨Live.claims, Control.claims, fun _ => Live.lucky⟩
end Rime.Estimates.Repair
