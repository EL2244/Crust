import Refine.PingoHelped.Statement.DealtOwn
/-! # The rows for dealt masks, as signing and as Shape read them -/
namespace Refine.PingoHelped.Far
open Refine.Pingo _root_.Pingo pingo

def rows : List Coin.Row := dealtLines.map Dealt.shaping
def OnRow (d : params.Derived) (r : Coin.Row) : Prop := IsRow d r ∧ r ∈ rows
structure Bounds (r : Coin.Row) : Prop where
  Bt : 2 ^ 16 ≤ r.Bt ∧ r.Bt < 2 ^ 20
theorem OnRow.bounds {d r} (h : OnRow d r) : Bounds r := ⟨(by decide +kernel : ∀ r ∈ rows, 2 ^ 16 ≤ r.Bt ∧ r.Bt < 2 ^ 20) r h.2⟩
theorem on_shaping {d l} (hl : l ∈ dealtLines) (h : IsRow d (Dealt.shaping l)) : OnRow d (Dealt.shaping l) :=
  ⟨h, List.mem_map_of_mem hl⟩
namespace Base
def rows : List Coin.Row := dealtLines.map (·.base)
def OnRow (d : params.Derived) (r : Coin.Row) : Prop := IsRow d r ∧ r ∈ rows
theorem OnRow.bounds {d r} (h : OnRow d r) : Bounds r := ⟨(by decide +kernel : ∀ r ∈ rows, 2 ^ 16 ≤ r.Bt ∧ r.Bt < 2 ^ 20) r h.2⟩
theorem on_base {d l} (hl : l ∈ dealtLines) (h : IsRow d l.base) : OnRow d l.base := ⟨h, List.mem_map_of_mem hl⟩
end Base

end Refine.PingoHelped.Far
