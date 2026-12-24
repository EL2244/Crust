import MoulinMajority.Model.Field
noncomputable section
namespace MoulinMajority.Judge
open Classical Finset Polynomial

theorem natCast_injOn {p : ℕ} (hp : 128 < p) : Set.InjOn (Nat.cast : ℕ → ZMod p) (Set.Iic 128) := fun a ha b hb e => by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((Set.mem_Iic.1 ha).trans_lt hp),
    Nat.mod_eq_of_lt ((Set.mem_Iic.1 hb).trans_lt hp)] at e
  exact e

end MoulinMajority.Judge
