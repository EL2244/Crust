import Refine.FrazilLarge.Proof.Model.Weights
import Refine.FrazilLarge.Proof.View.Traces
import LargeTables.Proof.Rings.Fill
import LargeTables.Proof.Signer.Verdict.Constants
/-! # The point of the number -/
noncomputable section
namespace Refine.FrazilLarge.Model
open Aeneas Aeneas.Std Rust frazil_large Refine.SeedEngine Refine.LargeEngine Refine.LargeEngine.Proof Classical Finset
open frazil_large.profile (Profile)
open large_engine.base (Ring)
open Common (Vec)
open _root_.LargeTables (gain lead index Long)
open _root_.LargeTables.Wire (Rings Mine keepers share weighted cellOf)
open Common.Negacyclic (mul conj)
open _root_.MoulinCores (Chal)

theorem eq_of_traces {H σ : Type} (k : LargeTables.Ring H σ) {x x' : k.P} (h : ∀ y, k.tr (x * y) = k.tr (x' * y)) : x = x' := by
  have one (x : k.P) (u) : k.tr (x * k.dual u) = k.basis.repr x u := by
    conv_lhs => rw [← k.basis.sum_repr x, sum_mul, map_sum]
    simp [k.pairs]
  exact k.basis.ext_elem fun u => by rw [← one, ← one, h]
theorem cast_wide {N : ℕ} (h : N = 2 ^ 64) {a b : ℤ} (e : (a : ZMod (2 ^ 64)) = b) : (a : ZMod N) = b := h ▸ e

/-- The doubled weights on 128 wires give the sum on 256 wires. -/
theorem halved {A : Type} [CommRing A] {a : Fin 256 → ℤ} (ha : conj a = a) (g : ℕ → A) :
    ∑ i : Fin 256, (a i : A) * (if i.val < 128 then g i else if i.val = 128 then 0 else -g (256 - i)) =
      ∑ i ∈ range 128, (((if i = 0 then 1 else 2) * (List.ofFn a).getD i 0 : ℤ) : A) * g i := by
  have get (i : Fin 256) : (List.ofFn a).getD i 0 = a i := by
    rw [List.getD_eq_getElem _ _ (i.2.trans_eq List.length_ofFn.symm), List.getElem_ofFn]
  have sym (i) (h : i < 127) : (List.ofFn a).getD (128 + (127 - 1 - i + 1)) 0 = -(List.ofFn a).getD (i + 1) 0 := by
    have e := congrFun ha ⟨128 + (127 - 1 - i + 1), by omega⟩
    have ne : (⟨128 + (127 - 1 - i + 1), by omega⟩ : Fin 256) ≠ 0 := fun e => by simpa using congrArg Fin.val e
    rw [conj, if_neg ne] at e
    rw [get ⟨_, by omega⟩, get ⟨i + 1, by omega⟩, ← e]
    congr 2
    ext
    rw [Fin.val_neg, if_neg ne]
    dsimp only
    omega
  simp only [← get]
  generalize List.ofFn a = l at *
  rw [Fin.sum_univ_eq_sum_range (fun i => ((l.getD i 0 : ℤ) : A) * (if i < 128 then g i else if i = 128 then 0 else -g (256 - i))),
    show 256 = 128 + 128 from rfl, sum_range_add, sum_range_succ' _ 127, sum_range_succ' _ 127, sum_range_succ' _ 127,
    ← sum_range_reflect (fun i => ((l.getD (128 + (i + 1)) 0 : ℤ) : A) * _), add_add_add_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [sym i this, if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show 128 + 128 - (128 + (127 - 1 - i + 1)) = i + 1 by omega]
    push_cast
    ring
  · simp

variable {π : LargeTables.Profile} {p : Profile} {R : Rings π} {ρ : Reading R} (h : Reads ρ p)
include h
/-- The element of a lane is θ_b. -/
theorem lane_eq (b : R.long.Lane) : R.long.lane b = ρ.long (theta (ρ.wideLane b)) := by
  refine eq_of_traces _ fun y => ?_
  obtain ⟨y, rfl⟩ := h.values.2.2.1.2 y
  rw [LargeTables.Ring.tr_lane, ← map_mul, h.values.2.2.2.1, h.values.2.2.2.2.2.1]
  refine cast_wide h.values.2.1 ?_
  rw [← View.cast_traceOf, View.theta_reads]
  simp only [readRow, if_pos (h.numbers.2.2.2.2.1 b)]
  rfl
theorem masked_number (m : Mine R) (a κ) (c : Chal) (gamma : Grid) (x : stock.Attempt) (y : stock.Kit) (places) (hm : m.places a = some places)
    (hu : ∀ i, ρ.lane (places.u i) = i.val % 4) (hl : ρ.wideLane (m.lane κ) = y.lane.val)
    (hc : (m.kit κ).cover = ρ.long (pointIn y.cover)) (hr : (m.kit κ).rho = ρ.long (pointIn y.rho))
    (hx : ∀ i, (m.attempt a).u i = ρ.short (elem .Small fun d => (nats x.u.val).getD (64 * d + i.val / 4) 0))
    (hg : ∀ i, m.key.gram i = ρ.long (if i.val < 128 then gamma.point .Wide 0 i else if i.val = 128 then 0 else -gamma.point .Wide 0 (256 - i))) :
    m.masked a κ c = ρ.long (numberPoint gamma (.ofFn c) (.ofFn (mul c (conj c))) x y) +
      gain * (R.long.lane R.first - ρ.long (theta 4)) * ∑ i, (mul c (conj c) i : ℤ) * m.key.gram i := by
  have one : ∑ i, (mul c (conj c) i : ℤ) * m.key.gram i =
      ρ.long (∑ i ∈ range 128, ((if i = 0 then 1 else 2) * (List.ofFn (mul c (conj c))).getD i 0 : ℤ) * gamma.point .Wide 0 i) := by
    rw [← halved (Common.Negacyclic.conj_mul_conj c), map_sum]
    exact sum_congr rfl fun i _ => by rw [hg, map_mul, map_intCast]
  have two : ∑ k, c k * ((m.places a).map fun at' => R.long.lane (R.lane (at'.u k))).getD 0 * R.up.map ((m.attempt a).u k) =
      ρ.long (2 ^ 47 * ∑ i ∈ range 256, theta (i % 4) * ((List.ofFn c).getD i 0 : ℤ) *
        elem .Wide fun d => (nats x.u.val).getD (64 * d + i / 4) 0) := by
    rw [mul_sum, map_sum, sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [hm, Option.map_some, Option.getD_some, lane_eq h, h.numbers.2.2.2.2.2, hu, hx, h.values.2.2.2.2.2.2,
      List.getD_eq_getElem _ _ (i.2.trans_eq List.length_ofFn.symm), List.getElem_ofFn, ← map_intCast ρ.long, ← map_mul, ← map_mul]
    exact congrArg _ (by ring)
  rw [Mine.masked, two, numberPoint, map_add, map_add, map_add, map_mul ρ.long (_ * theta 4), ← one, map_mul ρ.long (theta _), map_mul ρ.long _ (theta 4), hc, hr,
    lane_eq h (m.lane κ), hl, LargeTables.Signer.constants.1, map_ofNat]
  push_cast
  ring

end Refine.FrazilLarge.Model
