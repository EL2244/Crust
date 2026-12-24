import Refine.MoulinCore.Statement.Readings.Fips
import Refine.MoulinHelped.Core.Proof.Stream.Xof
open Common
/-! # Steps of ML-DSA as plain functions of H -/
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Classical Shared.Games

namespace Fips

theorem shake_H (X : moulin_core.Ext) (y : Bytes) : (fun i : Fin 256 => X.shake256 y i) = X.H y := rfl
theorem first_take (X : moulin_core.Ext) (y : Bytes) {m : ℕ} (h : m ≤ 256) : Xof.first (X.shake256 y) m = take m (X.H y) :=
  List.ext_getElem (by simp only [Xof.first, take, List.length_take, List.length_ofFn, List.length_map, List.length_range]; omega)
    fun i _ _ => by simp only [Xof.first, take, List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_range, ← shake_H]
end Fips
end Refine.Helped
