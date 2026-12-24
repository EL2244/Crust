import Graupel.Statement.LockUse
import Graupel.Proof.Top.NumSolvers
import Graupel.Proof.Top.NumSizes
import Graupel.LockHides.Proof.Pick
/-! The lock's claims at the setting of the bound on forgery. -/
namespace Graupel.Top
open Common Common.Hop Graupel.Lock Graupel.Proof.Sign
attribute [local irreducible] Law.Calls in
set_option exponentiation.threshold 600 in
theorem lockUse : LockUse := ⟨Boxed.fits (C := caps) (E := engine.toEngine) (by decide), fun _ F T N C A => by
  have d : advLock F T N C A = _ := Finset.sum_congr rfl fun m _ => lock_eq (asks_lock F T N C A m)
  rw [d]; rfl⟩
theorem lock_small : Small (Lock.Call.isOracle (S := lockSetting)) (Lock.Call.Reply lockSetting) :=
  ⟨Fintype.card Out + Fintype.card Fine + Fintype.card LockMatrix, fun
    | .oracle (.inl (.h _)), _ => Function.Embedding.nonempty_of_card_le (α := Out) (by rw [Fintype.card_fin]; omega)
    | .oracle (.inl (.hide ..)), _ => Function.Embedding.nonempty_of_card_le (α := Fine) (by rw [Fintype.card_fin]; omega)
    | .oracle (.inr _), _ => Function.Embedding.nonempty_of_card_le (α := LockMatrix) (by rw [Fintype.card_fin]; omega)
    | .challenge .., h => absurd h (by simp [Lock.Call.isOracle])
    | .lock .., h => absurd h (by simp [Lock.Call.isOracle])⟩
theorem lockReduces : LockReduces := fun m =>
  reduces _ _ _ _ _ _ _ _ _ (reduction lockSetting m) _ _ _ _ _ _ (fun _ => 1) (Lock.Few _) 16 2 (cost.1 _ m).1
    ((cost.1 _ m).2.1 16 (Proof.Two.Sign.profiles caps engine).2.2.2.2.2.1.2.2)
    (fun s h => h.1.trans (by exact_mod_cast Nat.mul_le_mul_left 16 h.2))
    ⟨fun | .inl (.h _) => ⟨inferInstanceAs (Fintype Out), inferInstanceAs (Nonempty Out), rfl⟩
         | .inl (.hide ..) => ⟨inferInstanceAs (Fintype Fine), inferInstanceAs (Nonempty Fine), rfl⟩
         | .inr _ => ⟨inferInstanceAs (Fintype LockMatrix), inferInstanceAs (Nonempty LockMatrix), rfl⟩,
      fun | .inl (.h _) => List.mem_cons_self
          | .inl (.hide ..) => List.mem_cons_of_mem _ List.mem_cons_self
          | .inr _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    lock_small ⟨0, fun _ h => absurd h (by simp)⟩ (.inl le_rfl)
end Graupel.Top
