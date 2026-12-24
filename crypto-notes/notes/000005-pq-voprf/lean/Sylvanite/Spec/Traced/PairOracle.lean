import Sylvanite.Spec.Traced.Pair
import Sylvanite.Spec.Leak.Ideal
import Sylvanite.Spec.Code.HashInst
/-! Two oracles under `idealTr`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Leak
open Impl

noncomputable def Pair.oracles (O O' : List Byte → Block) : Pair where
  s := (Hasher.oracle O).toHashState
  o := .of (Hasher.oracle O)
  o' := .of (Hasher.oracle O')
  d := idealTr
  d' := idealTr
  RS (a b : List Byte) := a.length = b.length
  RR (a b : List Byte) := a.length = b.length
  new := J.ok rfl rfl
  absorb h h' x x' r e := J.ok (by simp only [idealTr, e.length_eq]) (by
    simp only [List.length_append, bytesV, List.length_map, e.length_eq]; exact congrArg (· + _) r)
  absorb_word h h' x x' r := J.ok rfl (by
    simp only [List.length_append, Fips202.bytesOfLane, List.length_map, List.length_range]
    exact congrArg (· + _) r)
  finish h h' r := J.ok (congrArg (asks 0) r) (by simp only [Hash.length_bytes, List.length_ofFn])
  block h h' r := J.ok (congrArg (asks 0) r) trivial
  squeeze h h' x x' r e := J.ofV (by simp only [idealTr, e.length_eq]) fun a a' ha ha' => by
    dsimp only [Hasher.squeeze] at ha ha'
    split at ha <;> split at ha' <;> simp only [Result.ok.injEq, fail_not_ok] at ha ha'
    subst ha ha'
    have := e.length_eq
    refine ⟨by simp only [List.length_drop, Slice.length, this]; exact congrArg (· - _) r, lenS.rel ?_⟩
    rename_i h1 h2
    simp only [lenS, Slice.from_val, List.length_map, List.length_take]
    exact (min_eq_left h1).trans (this.trans (min_eq_left h2).symm)
  hash_block _ _ _ _ _ _ e e' := J.top _ _ (by simp only [idealTr, e.length_eq, e'.length_eq])
  hash4 _ _ _ _ e := J.top _ _ (by simp only [idealTr, e.length_eq])
  block4 _ _ _ _ _ _ _ _ := J.top _ _ rfl

end Sylvanite.Leak
