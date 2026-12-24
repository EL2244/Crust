import Rime.Proof.Shake.StockSpec
noncomputable section
namespace Rime.Shake.Stock
open Shared.Games Shared.GamesRime Common
def Reads : Prop := ∀ L (g : (z : Hash) → Ans L z),
  (∀ y, fixed g ((Roster.Core.Stock.hash y).via (onto L)) = .pure fun i : Fin 256 => Whole.stream (g (.inr y)) i) ∧
  (∀ y, fixed g ((Roster.Core.Stock.stream y).via (onto L)) = .pure (List.ofFn fun i : Fin 640 => Whole.stream (g (.inr y)) i)) ∧
  ∀ rho : Key, fixed g ((Roster.Core.Stock.expandA rho).via (onto L)) = .pure fun (r : Fin 8) (s : Fin 7) =>
    Wide.intt (Wide.rej (g (.inl (rho.bytes ++ [.ofNat 256 s, .ofNat 256 r]))))
end Rime.Shake.Stock
