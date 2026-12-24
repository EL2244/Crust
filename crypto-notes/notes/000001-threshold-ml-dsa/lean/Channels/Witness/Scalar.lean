import Channels.Proof.ScalarLaw
import Channels.Witness.Toy
/-! Witnesses for the map to scalars. -/
namespace Channels.Witness
open Standards Curve

/-- The draw whose first 66 bytes write u. -/
def drawOf (u : ℕ) : Vector Byte 98 := bytesBE (.ofNat _ (u * 2 ^ 256 + 77))
/-- The loops, run in the kernel, at both ends and on both sides of n − 1. -/
theorem borders : [0, n - 2, n - 1, 2 ^ 521 - 1, 2 ^ 521].map (fun u => natOfBytesBE (scalar (drawOf u))) =
    [1, n - 1, 1, 2 ^ 521 - n + 1, 1] := by decide +kernel

/-- A stand-in for the multiple of the base point: the scalar in l bytes. -/
def written (l k : ℕ) : List.Vector (Fin 256) l := ⟨(bytesBE (n := l) (.ofNat _ k)).toList.map BitVec.toFin, by simp⟩
theorem written_inj (l m : ℕ) (h : m < 2 ^ (8 * l)) : Set.InjOn (written l) (Set.Icc 1 m) := fun a ha b hb e => by
  have e := List.map_injective_iff.2 (fun _ _ => BitVec.eq_of_toFin_eq (w := 8)) (congrArg Subtype.val e)
  have e := congrArg bitsOfBytesMsb e
  rw [bitsOfBytesMsb_bytesBE, bitsOfBytesMsb_bytesBE] at e
  have e := congrArg BitVec.toNat (bitsMsb_inj (Vector.toList_inj.1 e))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ha.2.trans_lt h), Nat.mod_eq_of_lt (hb.2.trans_lt h)] at e
theorem freshMet : ∃ (X : Parts) (point : ℕ → Channels.Point), Set.InjOn point (Set.Icc 1 (n - 1)) ∧
    ∀ x : Scalar, X.base x.1 = point (value x) := by
  generalize value = v
  exact ⟨{ parts with base x := written 133 (v (fix x)) }, written 133, written_inj _ _ (by decide +kernel),
    fun x => congrArg (written 133 ∘ v) (fix_val x)⟩

end Channels.Witness
