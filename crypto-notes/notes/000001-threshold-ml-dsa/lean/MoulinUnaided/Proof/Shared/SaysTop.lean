import MoulinUnaided.Proof.Whole.Channels.ComBase
import MoulinUnaided.Whole.Digest.SeedBytes
open Moulin MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.ProtocolLayer
open Classical Finset MoulinUnaided.Box MoulinUnaided.Join Polynomial
open MoulinUnaided.Whole.LatticeCommit (piece_digits)

theorem cast_inj {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : (a : F) = b) : a = b := by
  have inj : Function.Injective (algebraMap Fp F) := AdjoinRoot.of.injective_of_degree_ne_zero (by
    rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
  have e : (a : Fp) = b := inj (by rw [map_natCast, map_natCast]; exact h)
  have := (ZMod.natCast_eq_natCast_iff' a b _).1 e
  have big : 4 ≤ P := by norm_num [P]
  rwa [Nat.mod_eq_of_lt (ha.trans_le big), Nat.mod_eq_of_lt (hb.trans_le big)] at this
theorem said : Said := fun G => by
  refine ⟨fun α D last pk => ⟨fun _ => rfl, fun m x y h => ?_⟩, fun s s' h => ?_⟩
  · cases y <;> first | exact h | cases h
  · have e : digits s.val = digits s'.val := funext fun i => by
      have := congrFun (congrFun (Item.two.inj h) default) i
      simp only [word, Digits.list, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2, dif_pos, Option.getD_some] at this
      exact Fin.ext (cast_inj (Fin.is_lt _) (Fin.is_lt _) this)
    rw [← piece_digits s [], ← piece_digits s' [], e]
end MoulinUnaided.Whole.ProtocolLayer
