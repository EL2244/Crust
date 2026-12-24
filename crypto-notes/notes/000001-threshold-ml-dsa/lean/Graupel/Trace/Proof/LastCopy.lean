import Graupel.Proof.RowsSbar
import Graupel.Trace.Proof.Sums
import Graupel.Trace.Statement.Last
/-! # Weights and conjugate factors in a form that the kernel and compiled code can run -/
namespace Graupel.Trace.Last
open Graupel.Proof.Rows hiding Name Near
open Graupel.Proof.Noise hiding Const
open Graupel.Trace.Copy (force force_eq)

/-! ## The powers of the root of order 385, in cells of 80 bits -/
def pack : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => force ((a * 258881275476 + 7 * b * 296689102883) % 349707832321) fun c =>
      force ((a * 296689102883 + b * 258881275476) % 349707832321) fun d => (pack n c d <<< 80) + ((a <<< 40) + b)
def table : ℕ := pack 385 1 0
def re (e : ℕ) : ℕ := (table >>> (80 * (e % 385) + 40)) % 1099511627776
def im (e : ℕ) : ℕ := (table >>> (80 * (e % 385))) % 1099511627776
set_option maxRecDepth 100000 in
theorem table_holds : ∀ e < 385, fast root385 9 e = ⟨re e, im e⟩ := by decide +kernel
theorem zeta_cells (e : ℕ) : pairRoot e = ⟨re e, im e⟩ := by
  rw [zeta_eq]
  simpa only [re, im, Nat.mod_mod] using table_holds (e % 385) (Nat.mod_lt _ (by norm_num))

/-! ## The reduction modulo tp^4 -/
def near (y : ℤ) : ℤ := (2 * y + 349707832321) / 699415664642
theorem near_eq : nearestP4 = near := rfl
theorem fourth_eq : fourthPower tp = ![-529061, -806786, -529061, -806786] ∧ fourthPower tpBar = ![-806786, -529061, -806786, -529061] := by
  decide +kernel
def shortAcross (a b c d : ℤ) : List ℕ :=
  let u := near (806786 * a + 277725 * (c + d)); let v := near (529061 * b - 277725 * (a + d))
  let w := near (806786 * c + 277725 * (a + b)); let x := near (529061 * d - 277725 * (b + c))
  [zig (a - (529061 * u + -277725 * (w + x))), zig (b - (806786 * v - -277725 * (u + x))),
    zig (c - (529061 * w + -277725 * (u + v))), zig (d - (806786 * x - -277725 * (v + w)))]
def shortTimes (a b c d : ℤ) : List ℕ :=
  let u := near (806786 * a + 277725 * (c - b)); let v := near (529061 * b + 277725 * (c - d))
  let w := near (806786 * c + 277725 * (a - d)); let x := near (529061 * d + 277725 * (a - b))
  [zig (a - (529061 * u + -277725 * (w - v))), zig (b - (806786 * v + -277725 * (w - x))),
    zig (c - (529061 * w + -277725 * (u - x))), zig (d - (806786 * x + -277725 * (u - v)))]
theorem across_eq (P Q : ℤ) (x : Zeta5) : acrossMul ![P, Q, P, Q] x = ![-P * x 0 + (Q - P) * (x 2 + x 3), -Q * x 1 - (Q - P) * (x 0 + x 3),
    -P * x 2 + (Q - P) * (x 0 + x 1), -Q * x 3 - (Q - P) * (x 1 + x 2)] := by
  funext a; fin_cases a <;> simp [acrossMul, times5_eq, Fin.sum_univ_four] <;> ring
theorem times_eq (P Q : ℤ) (x : Zeta5) : zeta5Mul ![P, Q, P, Q] x = ![-P * x 0 + (Q - P) * (x 2 - x 1), -Q * x 1 + (Q - P) * (x 2 - x 3),
    -P * x 2 + (Q - P) * (x 0 - x 3), -Q * x 3 + (Q - P) * (x 0 - x 1)] := by
  funext a; fin_cases a <;> simp [times5_eq] <;> ring
theorem short_across (y : Zeta5) : (List.ofFn fun a => zig ((y - acrossMul (fourthPower tp) fun a => nearestP4 (acrossMul (fourthPower tpBar) y a)) a)) =
    shortAcross (y 0) (y 1) (y 2) (y 3) := by
  simp only [fourth_eq, across_eq, near_eq, shortAcross, List.ofFn_succ, List.ofFn_zero, Pi.sub_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val, Int.reduceNeg, Int.reduceSub, neg_neg]
theorem short_times (y : Zeta5) : (List.ofFn fun a => zig ((y - zeta5Mul (fourthPower tp) fun a => nearestP4 (zeta5Mul (fourthPower tpBar) y a)) a)) =
    shortTimes (y 0) (y 1) (y 2) (y 3) := by
  simp only [fourth_eq, times_eq, near_eq, shortTimes, List.ofFn_succ, List.ofFn_zero, Pi.sub_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.reduceSucc, Matrix.cons_val, Int.reduceNeg, Int.reduceSub, neg_neg]

/-! ## The copies -/
def groups (short : ℤ → ℤ → ℤ → ℤ → List ℕ) (y : ℕ → ℕ) : List ℕ := (List.finRange 60).flatMap fun t : Fin 60 =>
  force (y t) fun a => force (y (60 + t)) fun b => force (y (120 + t)) fun c => force (y (180 + t)) fun d => short a b c d
def raw (rows : List ℕ) (part v r : ℕ) : ℕ :=
  (rows.map fun s => if part = 0 then re (rootExponents r s).sum else im (rootExponents r s).sum).sum * v % 349707832321
def weightCopy (rows : List ℕ) (part : ℕ) (scale F : ZMod P4) : List ℕ :=
  force (-(Graupel.Q * scale) * (1335847 * F * 340837298064 ^ part)⁻¹ : ZMod P4).val fun v => groups shortAcross (raw rows part v)
theorem groups_eq {short} {W : Weights} {y : ℕ → ℕ} (h : ∀ t : Fin 60, (List.ofFn fun a => zig (W t a)) =
    short (y t) (y (60 + t)) (y (120 + t)) (y (180 + t))) : weightCode W = groups short y := by
  simp only [weightCode, groups, force_eq, h]
theorem raw_eq {rows : List ℕ} (h : rows.Nodup) (part) (v : ZMod P4) (r : ℕ) : ((∑ s ∈ rows.toFinset, if part = 0 then
    (pairRoot ((rootExponents r s).sum % 385)).re else (pairRoot ((rootExponents r s).sum % 385)).im) * v).val = raw rows part v.val r := by
  rw [List.sum_toFinset _ h, raw]
  refine Eq.trans (congrArg _ ?_) (ZMod.val_natCast P4 _)
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_list_sum, List.map_map]
  simp only [zeta_cells, re, im, Nat.mod_mod, Function.comp_def, Nat.cast_ite]
theorem weight_copy {rows : List ℕ} (h : rows.Nodup) (part scale F) :
    weightCode (weightsAt rows.toFinset part scale F) = weightCopy rows part scale F := by
  rw [weightCopy, force_eq]
  refine groups_eq fun t => ?_
  simp only [weightsAt, short_across, raw_eq h, cofactor_eq, delta_eq, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceMul,
    Nat.zero_mod, mul_zero, zero_add]
def xCopy (k : Fin 7) (j : Fin 11) : List ℕ :=
  weightCopy [(nonceSource k j).2.1] (nonceSource k j).2.2 (32876 * if j.val < 5 then 6 else 1) 117630092161
theorem x_copy (k j) : weightCode (xWeights k j) = xCopy k j := by
  rw [xCopy, ← weight_copy (List.nodup_singleton _), ← factor_eq]
  refine congrArg _ (funext fun t => ?_)
  simp only [xWeights, readWeights, weightsAt, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton]
def headRows : Fin 7 → List ℕ := ![[60, 65], [62, 65, 181], [63, 181, 187], [64, 65, 185, 187], [61, 66, 181, 185], [61, 67, 68, 187], [65, 67, 69]]
def headCopy (k : Fin 7) : List ℕ := weightCopy (headRows k) 0 1 (230039041 : ZMod P4)⁻¹
theorem head_copy (k) : weightCode (headWeights k) = headCopy k := by
  have e : ∀ k : Fin 7, (((Finset.range 219).image (fun i => [5, 11, 17, 15, 1, 7].getD ((219 * k + i) / 256) 0) ∪
      {[5, 11, 17].getD (k % 3) 0, ![0, 2, 3, 4, 6, 8, 9] k}).image slotRow) = (headRows k).toFinset := by decide +kernel
  rw [headCopy, ← weight_copy (by revert k; decide), headWeights, e, show (chainPrime 6 : ZMod P4) = 230039041 from rfl]
def hotCopy (k : Fin 7) : List ℕ := weightCopy [slotRow ([5, 11, 17].getD (k % 3) 0) + 20 * (k / 3)] 1 481 117630092161
theorem hot_copy (k) : weightCode (hotWeights k) = hotCopy k := by
  rw [hotCopy, ← weight_copy (List.nodup_singleton _), ← factor_eq, hotWeights, show inverseMod 259 769 = 481 by decide +kernel,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Nat.cast_ofNat]
def mulCell (y : ℕ × ℕ) (e : ℕ) : ℕ × ℕ := force ((re (385 - e) + 349707832320) % 349707832321) fun a => force (im (385 - e)) fun b =>
  force ((y.1 * a + 7 * y.2 * b) % 349707832321) fun c => force ((y.1 * b + y.2 * a) % 349707832321) fun d => (c, d)
def sbarCopy (i : Fin 5) (j : Fin 11) : List ℕ := let x := nonceSource (if i.val < 3 then i.val else 6) j
  if 3 ≤ i.val ∧ x.1 ≠ i.val - 3 then List.replicate 240 0 else
    force (Graupel.Q * 378470401 * 40 * (if 5 ≤ j.val then 6 else 1) *
      (1335847 * 117630092161 * 385 * (7 * 340837298064) ^ x.2.2)⁻¹ : ZMod P4).val fun v =>
    groups shortTimes fun r => ((rootExponents r x.2.1).foldl mulCell (if x.2.2 = 0 then (v, 0) else (0, v))).1
def cast (y : ℕ × ℕ) : PairRing := ⟨y.1, y.2⟩
theorem mul_pair (y : ℕ × ℕ) (r i : ℕ) : cast y * ((⟨r, i⟩ : PairRing) - 1) = cast
    ((y.1 * ((r + 349707832320) % 349707832321) + 7 * y.2 * i) % 349707832321,
      (y.1 * i + y.2 * ((r + 349707832320) % 349707832321)) % 349707832321) := by
  have m (n : ℕ) : ((n % 349707832321 : ℕ) : ZMod P4) = n := ZMod.natCast_mod n P4
  have z : ((349707832320 : ℕ) : ZMod P4) = -1 := by decide +kernel
  ext <;> simp only [cast, m, z, Nat.cast_add, Nat.cast_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> push_cast <;> ring
theorem mul_cell (y : ℕ × ℕ) (e : ℕ) : cast y * (pairRoot (385 - e) - 1) = cast (mulCell y e) := by
  rw [zeta_cells, mul_pair, mulCell, force_eq, force_eq, force_eq, force_eq]
theorem cell_val (y : ℕ × ℕ) (e : ℕ) : (cast (mulCell y e)).re.val = (mulCell y e).1 := by
  rw [mulCell, force_eq, force_eq, force_eq, force_eq]
  exact ZMod.val_natCast_of_lt (Nat.mod_lt _ (by norm_num))
theorem fold_cast : ∀ (l : List ℕ) y, l.foldl (fun y e => y * (pairRoot (385 - e) - 1)) (cast y) = cast (l.foldl mulCell y)
  | [], _ => rfl
  | e :: l, y => by rw [List.foldl_cons, List.foldl_cons, mul_cell, fold_cast l]
theorem fold_three (a b c : ℕ) (y : ℕ × ℕ) : ([a, b, c].foldl (fun y e => y * (pairRoot (385 - e) - 1)) (cast y)).re.val =
    ([a, b, c].foldl mulCell y).1 := by
  rw [fold_cast, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, cell_val]
theorem fold_cells (r s : ℕ) (y : ℕ × ℕ) : ((rootExponents r s).foldl (fun y e => y * (pairRoot (385 - e) - 1)) (cast y)).re.val =
    ((rootExponents r s).foldl mulCell y).1 := fold_three ..
theorem sbar_copy (i j) : weightCode (fun t => keyRowFactorAt i j t) = sbarCopy i j := by
  rw [sbarCopy]
  by_cases h : 3 ≤ i.val ∧ (nonceSource (if i.val < 3 then i.val else 6) j).1 ≠ i.val - 3
  · rw [if_pos h, funext fun t : Fin 60 => show keyRowFactorAt i j t = 0 from if_pos h]
    decide +kernel
  rw [if_neg h, force_eq]
  refine groups_eq fun t => ?_
  have start (p : ℕ) (v : ZMod P4) : (if p = 0 then ⟨v, 0⟩ else ⟨0, v⟩ : PairRing) = cast (if p = 0 then (v.val, 0) else (0, v.val)) := by
    split_ifs <;> simp [cast]
  simp only [keyRowFactorAt, if_neg h, short_times, start, fold_cells, cofactor_eq, delta_eq, factor_eq,
    show (chainPrime 7 : ZMod P4) = 378470401 from rfl, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceMul, Nat.zero_mod, mul_zero, zero_add]
end Graupel.Trace.Last
