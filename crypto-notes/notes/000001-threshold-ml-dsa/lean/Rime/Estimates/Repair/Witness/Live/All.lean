import Rime.Estimates.Repair.Witness.Live.Join
import Rime.Estimates.Witness.Live.RowGood
import Rime.Estimates.Witness.Stock.Rows
noncomputable section
namespace Rime.Estimates.Repair.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Rime.Estimates.Live (rowW Good row row_mem row_sizes row_hinted row_good row_coins stock_sizes stock_good stock_coins)
open Rime.Estimates.Live.Sign (Rowed Serves rowed serves ready_row)
open Rime.Estimates.Masked (setting)
attribute [local irreducible] keyCheck gaussianSample accept fine Masked.ready Masked.rest
variable {ρ : Row} (h : Good ρ) (hc : Live.Sign.Coins ρ) (hK : 0 < ρ.K) (ht : ρ.t ≤ 9)
include h hc hK ht
theorem runs_of {f : ℕ} (l : f < ρ.t) (hn : ρ.t + 1 ≤ ρ.n) : RunsAt ρ f := by
  have r := rowed h hc hK ht
  obtain ⟨C', -, e'⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.n))) (n := ρ.t - 1) (by simp; omega)
  obtain ⟨C, sub, e⟩ := exists_subset_card_eq (s := C') (n := f) (by omega)
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  have fair : Fair (rowW ρ C i fun _ => 0) ρ.t f := ⟨e, l, hi, toyScheme_binds⟩
  have few : #C < ρ.t := by omega
  let D : PieceSet (setting ρ (rowW ρ C i fun _ => 0)) := ⟨C', e'⟩
  have w := Sign.wins r (fun j _ => ready_row (C := C) (i₀ := i) h j fun _ => 0) D
  exact ⟨⟨_, fair, toyKem_sound _ _ _ _, fun M c => whole_row h hc hK ht few M c⟩,
    ⟨_, fair, toyKem_sound _ _ _ _, fun M hM c => moves_row h hc hK ht few hi (by omega) hn M hM c⟩,
    ⟨_, fair, D, sub, fun c => ⟨Sign.dealt_run r (serves h few 0) (fun j _ => ready_row h j fun _ => 0) D c,
      Sign.rest_run r (serves h few 0) D c⟩⟩,
    ⟨_, fair, D, sub, Sign.box_run r (serves h few 0) D⟩,
    ⟨_, fair, D, sub, fun c => ⟨fun M => ⟨_, good_wins (M := M) h C i _ c⟩, w.1 c⟩, w.2⟩⟩
omit h hc hK ht
theorem claims : Claims :=
  ⟨fun z m => have hz : row.t = z.1 ∧ row.n = z.2.1 ∧ z.2.2 < row.t := by revert z; decide
    ⟨row, row_mem, hz.1, hz.2.1, row_hinted, runs_of row_good row_coins (by decide) (by decide) hz.2.2 (by decide)⟩,
  by decide, fun ρ m e _ l => have s := stock_sizes ρ m e
    runs_of (stock_good m e) (stock_coins ρ s.1) s.2.2.2.1 s.2.2.2.2.1 l s.2.2.2.2.2⟩
end Rime.Estimates.Repair.Live
