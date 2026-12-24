import Refine.Mqom.Proof.Pairs
/-! Parsing inverts the encoding of signatures -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem parse_bits (σ : Signature P) : Signature.parse P σ.bits = some σ := by
  obtain ⟨id, salt, nonce, z, c, aux, α⟩ := σ
  let g (e : Fin P.tau) := z[e].toList ++ [c[e].1, c[e].2, aux[e], α[e]]
  have hg : ∀ e ∈ List.finRange P.tau, (g e).length = P.ell + 4 := fun e _ => by simp [g]
  have hm := length_flatMap' g _ hg
  have e0 : Signature.bits ⟨id, salt, nonce, z, c, aux, α⟩ = toBits id ++ (toBits salt.val ++ (toBits nonce ++
      (((List.finRange P.tau).flatMap g).flatMap (toBits ·.val) ++ []))) := by
    simp [Signature.bits, g, List.flatMap_assoc]
  have len {n} (x : BitVec n) : (toBits x).length = n := by simp [toBits]
  have d1 {n} (x : BitVec n) (k y) : (toBits x ++ y).drop (n + k) = y.drop k := by
    rw [← List.drop_drop, List.drop_left' (len x)]
  have entry (e : Fin P.tau) (j) (hj : j < P.ell + 4) : blockAt (((List.finRange P.tau).flatMap g).flatMap
      (toBits ·.val) ++ []) ((P.ell + 4) * e + j) = (g e).getD j 0 := by
    have : (P.ell + 4) * (e.val + 1) ≤ (P.ell + 4) * P.tau := Nat.mul_le_mul_left _ e.isLt
    rw [Nat.mul_succ] at this
    have h := flatMap_slice g _ hg (e := e) (by simp)
    rw [List.getElem_finRange] at h
    rw [blockAt_flatMap _ _ (by simp only [hm, List.length_finRange]; omega)]
    rw [← show _ = g e from h]
    simp [List.getElem?_take, hj]
  rw [Signature.parse, e0, ite_eq_right (by
    rw [List.append_nil, List.length_append, List.length_append, List.length_append, len, len, len,
      length_flatMap' (k := 128) _ _ fun _ _ => len _, hm, List.length_finRange, Nat.mul_assoc]; omega)]
  rw [show 416 = 256 + (128 + (32 + 0)) from rfl, show 384 = 256 + (128 + 0) from rfl, d1, d1, d1, d1, d1, blockAt,
    show 128 * 2 = 256 + 0 from rfl, d1]
  simp only [List.drop_zero, TfCore.ofBits_toBits, entry _ _ (show P.ell < _ by omega),
    entry _ _ (show P.ell + 1 < _ by omega), entry _ _ (show P.ell + 2 < _ by omega), entry _ _ (show P.ell + 3 < _ by omega)]
  congr 2
  · ext e he h hh : 2
    simp only [Vector.getElem_ofFn]
    rw [entry ⟨e, he⟩ h (by omega)]
    simp [g, List.getElem?_append_left, hh]
  all_goals ext e he : 1; simp [g]

end Refine.Mqom
