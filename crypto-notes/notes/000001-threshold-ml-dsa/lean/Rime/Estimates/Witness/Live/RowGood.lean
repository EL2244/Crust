import Rime.Estimates.Witness.Live.KeyRest
import Rime.Estimates.Witness.Live.RowOwn
import Rime.Estimates.Witness.Live.RowPair
import Rime.Estimates.Witness.Live.SignBase
namespace Rime.Estimates.Live
set_option maxRecDepth 100000
theorem row_one : Noisy row 1 := ⟨⟨row_pair₁.1, row_pair₂.1⟩, fun o e => ⟨(row_own₁ o e).1, (row_own₂ o e).1⟩⟩
theorem row_noised : Noised row := ⟨row_hinted, by decide +kernel, row_one, by decide +kernel⟩
theorem row_good : Good row := ⟨row_pieces, row_nonces, by decide, .inl row_noised⟩
theorem row_harsh : Harsh row :=
  ⟨⟨⟨row_pair₁.2, row_pair₂.2⟩, fun o e => ⟨(row_own₁ o e).2, (row_own₂ o e).2⟩⟩, by decide +kernel⟩
theorem row_coins : Sign.Coins row := by decide +kernel
end Rime.Estimates.Live
