import Aggregate.Honest.Proof.RegHash
import Aggregate.Unregistered.Statement.SampleTest

/-! # The hash of a list, which begins with the count of words -/

open Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Iop.Fields

namespace Aggregate.Honest.Reg

theorem counted_eq {s : ℕ → K} {salt : List UInt64} (hs : ∀ i < 7, s i = wd (salt.getD i 0)) (dom : ℕ) (m : List UInt64)
    {i : ℕ} (hi : i < 7) : Fidelity.chain limbs (m.length / 16) (word m.length :: m.map wd) (fun l => if l < 6 then s l else
      if l = 6 then word 1 + word (dom * 2 ^ 16) else s 6) (49 + i) = wd ((counted salt dom m).getD i 0) := by
  have := chain_eq (m.length / 16) (m.length.toUInt64 :: m) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, salt.getD 0 0,
    salt.getD 1 0, salt.getD 2 0, salt.getD 3 0, salt.getD 4 0, salt.getD 5 0, (1 : ℕ).toUInt64 ^^^ (dom * 2 ^ 16).toUInt64,
    salt.getD 6 0⟩ (cap := fun l => if l < 6 then s l else if l = 6 then word 1 + word (dom * 2 ^ 16) else s 6)
    (fun l hl => by interval_cases l <;> simp only [St.lane, wd_xor, wd_toUInt64] <;> simp [hs]) i hi
  rw [List.map_cons, wd_toUInt64] at this
  rw [this]
  interval_cases i <;> rfl

theorem toFin_num (w : UInt64) : KeyLists.wd (Ran.num (wd w)) = w.toFin := by
  have ex : ∃ v < 2 ^ 64, wd w = word v := ⟨_, w.toNat_lt, rfl⟩
  rw [Ran.num, dif_pos ex, ← word_injOn w.toNat_lt ex.choose_spec.1 ex.choose_spec.2]
  exact Fin.ext (Nat.mod_eq_of_lt w.toNat_lt)

end Aggregate.Honest.Reg
