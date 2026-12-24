import Refine.Seed.Proof.MlKem
import Refine.Seed.Proof.Pack
/-! On the first 1,536 bytes of a key, unpack12 is ByteDecode12 of FIPS 203 under the modulus check. -/
namespace Refine.Seed
open Standards Standards.Fips203

theorem unpack12_standard (B : 𝔹 (32 * 12 * 4)) : unpack12 (B.toList.map (·.toNat)) 1024 =
    let t : Vector (Vector (Z q) 256) 4 := ByteDecode.vec 12 B
    if ByteEncode.vec 12 t = B then some (List.ofFn fun c : Fin 1024 => t[c.val / 256][c.val % 256].val) else none := by
  have eta (t : Vector (Vector (Z q) 256) 4) : (Vector.ofFn fun i : Fin 4 => Vector.ofFn fun j : Fin 256 => t[i][j]) = t := by
    ext1; ext1; simp
  dsimp only
  split
  next h =>
    generalize ByteDecode.vec 12 (m := q) B = t at h ⊢
    have e := vec_pack fun i j => t[i][j]
    rw [eta, h] at e
    rw [e]
    refine (congrArg _ List.length_ofFn.symm).trans (Proof.unpack12_pack12 _ fun x hx => ?_)
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hx
    exact Fin.isLt _
  next h =>
    refine Option.eq_none_iff_forall_ne_some.2 fun v hv => h ?_
    obtain ⟨a, l, s⟩ := Proof.unpack12_some (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.isLt) hv
    have e := vec_pack fun i j => ⟨v[256 * i.val + j.val]'(by omega), s _ (List.getElem_mem _)⟩
    have u : (List.ofFn fun c : Fin 1024 => v[256 * (c.val / 256) + c.val % 256]'(by omega)) = v :=
      List.ext_getElem (List.length_ofFn.trans l.symm) fun i _ _ => by simp only [List.getElem_ofFn, Nat.div_add_mod]
    rw [u, a] at e
    rw [← Vector.toList_inj.1 (List.map_injective_iff.2 (fun _ _ => BitVec.eq_of_toNat_eq) e), ByteDecode_ByteEncode_vec]

end Refine.Seed
