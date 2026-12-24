import Graupel.Proof.BindWitSizes
import Graupel.Proof.NoiseRingAutos
import Graupel.Proof.NoiseSplitFold
import Graupel.Trace.Proof.LastLists
import Graupel.Trace.Witness.LastSpec
open Graupel.Proof
/-! # Controls for the lists of the last stage

The switch gives the pair (1, 0) for the key rs 3 and the pair 0 for all other keys but ks1. -/
noncomputable section
namespace Graupel.Trace.Last
open Classical
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise hiding Const
open Graupel.Proof.Noise.Name Graupel.Proof.Noise.Walk
open Graupel (RQ)

theorem folded_nat {m x : RingSk} {n : ℕ} (h : tr5 (m * x) = n) : folded m x = n := by
  obtain ⟨y, a, b⟩ := up_folded Noise.autos_held m x
  rw [b, up_injective (a.trans (h.trans (map_natCast RingSk.ofOk n).symm)), map_natCast]
theorem small_ne {n : ℕ} (h : (n : ZMod Q) ≠ 0) : (n : RQ) ≠ (0 : ℕ) := fun e => h (by
  have k := (ringElement_eq_iff ((n : ℤ) • Bind.ones) 0).1 (by
    rw [Bind.red_zero, ringElement, RingOk.element_smul, Bind.elt_ones]; simpa using e) 0
  simpa [Bind.ones] using k)
/-- The switch of the controls. ks1 sends w to 0 and all other pairs to (1, 0). -/
def probeSwitch (w : RingSk × RingSk) : Switch := fun n c => match keyCode n with
  | 13 => (1, 0) | 1 => if c = w then 0 else (1, 0) | _ => 0
theorem switched (w) : let sw := probeSwitch w; (∀ c, sw (rs 3) c = (1, 0)) ∧ (∀ c, sw ks1 c = if c = w then 0 else (1, 0)) ∧
    ∀ n ∈ [frob, rs 0, rs 1, rs 4, rs 5, rs 6, rs 7, rs 8, gol 1, gol 2, gol 3, gol 4, gol 5, z2, z4], ∀ c, sw n c = 0 := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  repeat' apply And.intro
  all_goals exact fun _ => rfl
theorem other_heads : OtherHeads := by
  refine ⟨rfl, fun h => ?_⟩
  let ins : ℕ → RingSk × RingSk := fun i => if h : i < 7 then (0 : Fin 7 → RingSk × RingSk) ⟨i, h⟩ else 0
  obtain ⟨v, -, hv⟩ := exists_obeys (probeSwitch 0) ins headLines 0 0 (by decide)
  obtain ⟨u, -, hu⟩ := exists_obeys (probeSwitch 0) ins (headLines.set 68 (.turn 67 (rs 4))) 0 0 (by decide)
  have e := congrArg Prod.fst ((head_lines hv).symm.trans (h _ _ _ hu))
  have s := switched 0
  simp only [List.forall_mem_cons] at s
  simp only [Obeys, headLines, List.set, Line.value, ins, scaled, s, Pi.zero_apply, dite_eq_ite, ite_self, Nat.reduceAdd] at hv hu
  simp only [fold, hv, hu, smul_zero, add_zero, zero_add, Prod.mk_eq_zero, one_ne_zero, false_and, if_true, if_false,
    five_neg_one, Prod.fst_zero] at e
  rw [folded_nat (n := 4) (by simp [tr5, maps_apply]), folded_nat (n := 0) (by simp)] at e
  exact small_ne (by decide +kernel) e
theorem other_split : OtherSplit := by
  refine ⟨rfl, fun h => ?_⟩
  let w : RingSk × RingSk := RingSk.zeta5 ^ 4 • ((1, 0) : RingSk × RingSk)
  obtain ⟨v, -, hv⟩ := exists_obeys (probeSwitch w) (fun _ => 0) splitLines 0 0 (by decide)
  obtain ⟨u, -, hu⟩ := exists_obeys (probeSwitch w) (fun _ => 0) (splitLines.set 49 (.turn 34 (rs 4))) 0 0 (by decide)
  have e := congrArg Prod.fst ((split_lines hv 0).symm.trans (h _ _ _ hu 0))
  have s := switched w
  have ne : RingSk.zeta5 • ((1, 0) : RingSk × RingSk) ≠ 0 := fun z => zeta5_prim.ne_zero (by norm_num) (by simpa using z)
  simp only [List.forall_mem_cons] at s
  simp only [Obeys, splitLines, List.set, Line.value, s, Nat.reduceAdd] at hv hu
  simp only [fold, strand, Fin.val_zero, Nat.zero_div, Nat.zero_mod, mul_zero, hv, hu, w, smul_zero, add_zero, zero_add, sub_zero, pow_one,
    add_eq_right, ne, if_true, if_false, Prod.fst_zero] at e
  clear s hv hu
  rw [folded_nat (n := 5) ?_, folded_nat (n := 0) (by simp)] at e
  · exact small_ne (by decide +kernel) e
  · have two : ∀ x : RingSk, 2 * x = x + x := two_mul
    simp only [five_even, mul_one, two, tr5, maps_apply, map_add, map_sub, map_one, auto_five Noise.autos_held, Fin.sum_univ_four,
      pow_mod_of_pow_eq_one zeta5_prim.pow_eq_one (_ * _)]
    simp
    linear_combination -phi5
theorem witnesses : Witnesses := ⟨other_split, other_heads⟩
end Graupel.Trace.Last
