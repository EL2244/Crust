import Fips204.Witness.Parts
import Refine.Registry.Statement
open Fips204.Twin

namespace Refine.Registry
open Fips204 Fips204.Twin

set_option maxRecDepth 100000 in
theorem absent_check : Twin.hash ("aggregate/absent-key".toList.map fun c => (.ofNat _ c.toNat : Fin 256)) 1952
    (fun pk => matrix ml65 (pkDecode ml65 pk).1 fun _ => true) = true := by
  simp only [pkDecode]
  decide +kernel

theorem absent_expands : Expands absent := by
  have h := absent_check
  rw [Twin.hash_eq] at h
  obtain ⟨A, hA, -⟩ := matrix_spec h
  unfold Expands absent
  have e := expandA_keeps _ bnd Refine.Digest.used (by unfold Bound.Le bnd Refine.Digest.used; decide) _ hA
  simp only at e
  rw [e]; rfl

theorem absent_length : absent.length = 1952 := List.length_ofFn

theorem ofFn_fix {n : ℕ} {l : Common.Bytes} (h : l.length = n) : List.ofFn (Rust.fix n l) = l := by
  subst h
  exact List.ext_getElem (by simp) fun i _ h2 => by simp [Rust.fix, List.getElem?_eq_getElem h2]

theorem one_array (N : Aeneas.Std.Usize) (l : Common.Bytes) (h : l.length = N.val) :
    ∃ a : Aeneas.Std.Array Aeneas.Std.U8 N, Rust.bytes a.val = l :=
  ⟨Rust.arr N (Rust.fix N.val l), (Rust.bytes_arr ..).trans (ofFn_fix h)⟩

theorem zero_matrix (α) : (Digest.matrixOf (table (fun _ _ => 0) α)).isSome := by
  have e : Digest.kept (table (fun _ _ => 0) α) = List.ofFn fun _ : Fin 9656 => 0 := by
    have z : (fun i => (table (fun _ _ => 0) α i).val % 2 ^ 46) = fun _ => 0 := by
      funext i
      simp [table]
    rw [Digest.kept, z]
    exact List.filter_eq_self.2 fun x hx => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hx
      decide
  rw [Digest.matrixOf, e, List.length_ofFn, if_neg (by norm_num)]
  rfl

end Refine.Registry
