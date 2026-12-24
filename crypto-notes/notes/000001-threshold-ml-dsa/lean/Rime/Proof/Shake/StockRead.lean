import Rime.Proof.Shake.StockReadSpec
import Rime.Proof.Shake.Turn
noncomputable section
namespace Rime.Shake.Stock
open Shared.Games Shared.GamesRime Common
open Common.Hop (fixed_bind fixed_map)
theorem reads : Reads := fun L g => by
  refine ⟨fun y => congrArg PMF.pure (funext fun i => congrArg (Whole.stream (g (.inr y))) (Nat.zero_add i)), fun y => ?_, fun rho => ?_⟩
  · refine congrArg PMF.pure ?_
    rw [List.ofFn_add (n := 256) (m := 384)]
    exact congrArg₂ _ (congrArg _ (funext fun i => congrArg (Whole.stream (g (.inr y))) (Nat.zero_add i))) rfl
  · have e : fixed g (onto L (.inl (.inr rho))) = .pure fun (r : Fin 6) (s : Fin 5) => Wide.intt (Wide.rej (g (.inl (spot (rho, r, s))))) :=
      fixed_each g _ _ _ fun r => fixed_each g _ _ _ fun s => rfl
    rw [Roster.Core.Stock.expandA, via_bind, via_call, fixed_bind, e, PMF.pure_bind, via_each]
    refine fixed_each g _ _ _ fun r => ?_
    rw [via_each]
    refine fixed_each g _ _ _ fun s => ?_
    split_ifs <;> rfl
end Rime.Shake.Stock
