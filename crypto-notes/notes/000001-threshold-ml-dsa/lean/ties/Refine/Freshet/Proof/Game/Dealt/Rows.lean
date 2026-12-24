import Refine.Freshet.Statement.Game
import Refine.Freshet.Proof.Base
import Freshet.Proof.Basic
/-! # Rows and columns of a dealt polynomial -/
noncomputable section
namespace Refine.Freshet.Dealt
open Common Rust Spec Code Classical Polynomial _root_.Freshet
open Refine.RangeKeys.Spec (lagrange points)

section Form
variable {St : Views.Setting}
/-- The coefficients of the row at a. -/
def rowOf (ψ : Fin (St.N - St.f) → Fin (St.f + 1) → St.F) (a : St.F) : Fin (St.f + 1) → St.F := fun τ => ∑ l, ψ l τ * a ^ (l : ℕ)
theorem poly2_row (ψ : Fin (St.N - St.f) → Fin (St.f + 1) → St.F) (a : St.F) : Views.poly2 ψ a = Locks.evalRow (rowOf ψ a) := by
  funext b
  rw [Views.poly2, Finset.sum_comm, Locks.evalRow]
  exact Finset.sum_congr rfl fun τ _ => (Finset.sum_mul ..).symm
theorem poly2_column (ψ : Fin (St.N - St.f) → Fin (St.f + 1) → St.F) (b : St.F) :
    ∃ P : St.F[X], P.degree < (St.N - St.f : ℕ) ∧ ∀ a, Views.poly2 ψ a b = P.eval a := by
  refine ⟨∑ l : Fin (St.N - St.f), C (∑ τ, ψ l τ * b ^ (τ : ℕ)) * X ^ (l : ℕ), degree_sum_fin_lt _, fun a => ?_⟩
  simp only [Views.poly2, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => by ring
theorem poly2_mix (ψ : Fin 4 → Fin (St.N - St.f) → Fin (St.f + 1) → St.F) (α : Fin 2 → St.F) :
    Views.firstLock (fun k => Views.poly2 (ψ k)) α = Views.poly2 fun l τ => ψ 0 l τ + ψ 1 l τ * α 0 + ψ 2 l τ * α 1 := by
  funext a b
  simp only [Views.firstLock, Views.poly2, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => by ring
theorem rowOf_mix (ψ : Fin 4 → Fin (St.N - St.f) → Fin (St.f + 1) → St.F) (α : Fin 2 → St.F) (a : St.F) (τ : Fin (St.f + 1)) :
    rowOf (fun l τ => ψ 0 l τ + ψ 1 l τ * α 0 + ψ 2 l τ * α 1) a τ =
      rowOf (ψ 0) a τ + rowOf (ψ 1) a τ * α 0 + rowOf (ψ 2) a τ * α 1 := by
  simp only [rowOf, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring
theorem row_add {K : Type} [Field K] {f : ℕ} (u v : Fin (f + 1) → K) : Locks.evalRow u + Locks.evalRow v = Locks.evalRow (u + v) := by
  funext y
  simp only [Locks.evalRow, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem row_mix {f : ℕ} (r : Fin 4 → Fin (f + 1) → St.F) (α : Fin 2 → St.F) (a : St.F) :
    Views.firstLock (fun k _ => Locks.evalRow (r k)) α a = Locks.evalRow fun τ => r 0 τ + r 1 τ * α 0 + r 2 τ * α 1 := by
  funext b
  simp only [Views.firstLock, Locks.evalRow, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun τ _ => by ring
/-- The free part has the dealt form. -/
theorem poly2_shift (hC : St.C.card = St.f) (hN : 2 * St.f < St.N) (ψ : Fin (St.N - St.f) → Fin (St.f + 1) → St.F)
    (φ : Fin (St.N - 2 * St.f) → Fin 1 → St.F) :
    ∃ ψ', (fun a b => Views.poly2 ψ a b + Locks.shift St.x St.C φ a b) = Views.poly2 ψ' := by
  let R : St.F[X] := ∑ l : Fin (St.N - 2 * St.f), C (φ l 0) * X ^ (l : ℕ)
  have hR : R.natDegree < St.N - 2 * St.f := by
    by_cases e : R = 0
    · rw [e, natDegree_zero]; omega
    · exact (natDegree_lt_iff_degree_lt e).2 (degree_sum_fin_lt _)
  have hZ := (Locks.natDegree_Zp St.x St.C).trans hC
  have hP : (Locks.Zp St.x St.C * R).natDegree < St.N - St.f := natDegree_mul_le.trans_lt (by omega)
  refine ⟨fun l τ => ψ l τ + (Locks.Zp St.x St.C * R).coeff l * (Locks.Zp St.x St.C).coeff τ, ?_⟩
  funext a b
  have e1 := eval_eq_sum_range' hP a
  have e2 := eval_eq_sum_range' (show (Locks.Zp St.x St.C).natDegree < St.f + 1 by omega) b
  rw [← Fin.sum_univ_eq_sum_range fun l => (Locks.Zp St.x St.C * R).coeff l * a ^ l] at e1
  rw [← Fin.sum_univ_eq_sum_range fun l => (Locks.Zp St.x St.C).coeff l * b ^ l] at e2
  have e : Locks.shift St.x St.C φ a b = (Locks.Zp St.x St.C * R).eval a * (Locks.Zp St.x St.C).eval b := by
    simp only [Locks.shift, R, eval_mul, Locks.eval_Zp, eval_finsetSum, eval_C, eval_pow, eval_X, Fin.sum_univ_one,
      Fin.val_zero, pow_zero, mul_one]
    ring
  rw [e, e1, e2, Finset.sum_mul_sum]
  simp only [Views.poly2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun τ _ => by ring
end Form

variable [Lock]
theorem cast_injOn : Set.InjOn (Nat.cast : ℕ → F) (Set.Iio q) :=
  have := Lock.root.char
  CharP.natCast_injOn_Iio F 8380417
/-- A row has one list of coefficients, since the field has more than f + 1 elements. -/
theorem coeffs_row {Y : Code.Setting} (ok : Y.s.Ok) (c : Fin (Y.s.f + 1) → F) : coeffs Y (Locks.evalRow c) = .ofFn c := by
  have e := epsilon_spec (p := fun c' : Fin (Y.s.f + 1) → F => ∀ y, Locks.evalRow c' y = Locks.evalRow c y) ⟨c, fun _ => rfl⟩
  have hf := ok.sizes.2.1
  refine congrArg List.ofFn (Locks.row_ext_of_agree _ _ ((Finset.range (Y.s.f + 1)).image Nat.cast) ?_ fun y _ => e y)
  rw [Finset.card_image_of_injOn (cast_injOn.mono fun k hk => ?_), Finset.card_range]
  have : k < Y.s.f + 1 := by simpa using hk
  show k < 8380417
  omega
/-- Values mod q in the lock's field, as a map of fields. -/
def inHom : Fq →+* F :=
  have : CharP F q := Lock.root.char
  ZMod.castHom (dvd_refl q) F
theorem inHom_val (a : Fq) : (a.val : F) = inHom a := by
  have : CharP F q := Lock.root.char
  rw [inHom, ZMod.castHom_apply, ZMod.natCast_val]
/-- The weights of the base carry the values of a polynomial of degree below the size of the base to any point. -/
theorem carry_eval {s : Spec.Setting} {B : List ℕ} (hB : s.Rising B) (hs : s.Ok) (P : F[X]) (hP : P.degree < B.length) (x : ℕ) :
    carry (B.map fun b : ℕ => P.eval (b : F)) (lagrange (points B) x) = P.eval (x : F) := by
  have hl : (points B).length = B.length := List.length_map _
  have hp : ∀ k ∈ Finset.range B.length, inHom (points B)[k]! = (B[k]! : F) := fun k hk => by
    have := Finset.mem_range.1 hk
    simp [points, this]
  have inj : Set.InjOn (fun k : ℕ => (B[k]! : F)) (Finset.range B.length) := fun j hj k hk e => by
    have hj : j < B.length := by simpa using hj
    have hk : k < B.length := by simpa using hk
    have hq : ∀ i < B.length, B[i]! < q := fun i hi => by
      have := (hB.2 _ (Refine.QuorumLock.get_mem hi)).2
      have := hs.2
      rw [Refine.RangeKeys.q_val]; omega
    have := cast_injOn (hq j hj) (hq k hk) e
    rwa [getElem!_pos B j hj, getElem!_pos B k hk, List.Nodup.getElem_inj_iff (hB.1.imp ne_of_lt)] at this
  conv_rhs => rw [Lagrange.eq_interpolate (f := P) inj (by rwa [Finset.card_range]), Lagrange.interpolate_apply, eval_finsetSum]
  rw [carry, lagrange, List.length_map, List.length_range, hl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [Refine.RangeKeys.range_map_get _ hj', inHom_val, map_mul, map_inv₀, map_prod, map_prod, eval_mul, eval_C, Lagrange.basis,
    eval_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  congr 1
  · simp [hj']
  · refine Finset.prod_congr rfl fun k hk => ?_
    rw [map_sub, map_sub, map_natCast, hp j hj, hp k (Finset.mem_of_mem_erase hk), Lagrange.basisDivisor, eval_mul, eval_C,
      eval_sub, eval_X, eval_C, mul_comm]
/-- The mix of three parts. -/
theorem mix_append (O : Oracles) {a b d : List F} {n : ℕ} (ha : a.length = n) (hb : b.length = n) (dig : Bytes) :
    mix O (a ++ b ++ d) n dig =
      (List.range n).map fun k => a[k]! + b[k]! * multiplier O dig 0 + d[k]! * multiplier O dig 1 := by
  refine List.map_congr_left fun k hk => ?_
  have hk := List.mem_range.1 hk
  simp only [List.getElem!_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
    List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    show n + k - a.length = k by omega, show 2 * n + k - a.length - b.length = k by omega]

end Refine.Freshet.Dealt
