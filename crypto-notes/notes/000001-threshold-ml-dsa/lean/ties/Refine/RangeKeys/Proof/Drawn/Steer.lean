import Refine.RangeKeys.Proof.Drawn.Values
import Fips204.Witness.Twin
import Fips204.Proof.Derived.Values
import Refine.Nilas.Proof.Assemble
import Nilas.Proof.CorrectAlgebra
import Common.Tools.Verify
/-! # Twins of the model's vectors on natural numbers -/
noncomputable section
namespace Refine.RangeKeys.Drawn
open Common Fips204.Twin
open Fips204 (flat toMat ml65 ntt intt toRq)
variable {n : ℕ}

/-- The vector that n numbers hold. -/
def vecN (n : ℕ) (f : ℕ → ℕ) : Vec n Fq := flat (V n f)
theorem vecN_apply (f : ℕ → ℕ) (i : Fin (n * 256)) : vecN n f i = (dig 24 (f (i.val / 256)) (i.val % 256) : Fq) := by
  simp only [vecN, flat, Fin.getElem_fin, V_get, P_getElem, Fin.coe_divNat, Fin.coe_modNat]
theorem vecN_val (f : ℕ → ℕ) (i : Fin (n * 256)) : (vecN n f i).val = val (f (i.val / 256)) (i.val % 256) := by
  rw [vecN_apply, ZMod.val_natCast]; rfl
theorem vecN_cut (f : ℕ → ℕ) : vecN n (cut n f) = vecN n f := by rw [vecN, V_cut, vecN]
theorem vecN_mkq (g : ℕ → ℕ → ℕ) (i : Fin (n * 256)) : vecN n (fun r => mkq (g r)) i = (g (i.val / 256) (i.val % 256) : Fq) := by
  rw [vecN_apply, dig_mkq _ (Nat.mod_lt _ (by norm_num))]
theorem vecN_add (f g : ℕ → ℕ) : vecN n (fun r => addN (f r) (g r)) = vecN n f + vecN n g := by
  rw [vecN, V_add, Fips204.flat_add, vecN, vecN]
theorem vecN_sub (f g : ℕ → ℕ) : vecN n (fun r => subN (f r) (g r)) = vecN n f - vecN n g := by
  rw [vecN, V_sub, Fips204.flat_sub, vecN, vecN]
theorem vecN_off (y c : ℕ) (f : ℕ → ℕ) : vecN n (fun r => off y c (f r)) =
    modq fun i : Fin (n * 256) => (y : ℤ) - dig c (f (i.val / 256)) (i.val % 256) := by
  rw [vecN, V_off, Fips204.flat_modq]
  exact congrArg modq (funext fun i => by simp only [flat, U, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat])
theorem vecN_app (A f : ℕ → ℕ) : vecN 6 (fun r => inttN zetasN (dot (fun s => A (5 * r + s)) (cut 5 fun s => nttN zetasN (f s)) 5)) =
    (toMat (M 6 5 A)).app (vecN 5 f) := by
  rw [vecN, V_intt, V_dot, V_cut, V_ntt, Fips204.applied]
  refine funext fun x => Finset.sum_congr rfl fun j _ => congrArg (fun a => ringMul a _ j x.modNat) (funext fun k => ?_)
  rw [← Fips204.intt_get]; rfl
theorem vecN_scale {c : Fips204.R} {C : ℕ} (h : ntt (toRq c) = P C) (f : ℕ → ℕ) :
    vecN n (fun r => inttN zetasN (mulN C (nttN zetasN (f r)))) = scale c.get (vecN n f) := by
  rw [vecN, V_intt, V_mul, V_ntt, ← h, Fips204.scaled, vecN]
theorem vecN_column (A : ℕ → ℕ) : vecN 6 (fun r => inttN zetasN (A (5 * r))) = ShortLived.column (toMat (M 6 5 A)) := by
  rw [vecN, V_intt]
  funext i
  simp only [flat, ShortLived.column, toMat, M, Fin.getElem_fin, Vector.getElem_map, Vector.getElem_ofFn, V_get, Fin.val_zero, Nat.add_zero]

/-! ## Sums, sizes and packing -/
def sumN (m : ℕ) (f : ℕ → ℕ) : ℕ := m.rec 0 fun i r => Nat.add r (f i)
theorem sumN_eq (m : ℕ) (f : ℕ → ℕ) : sumN m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl
def sum2 (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ := sumN n fun r => sumN 256 (f r)
theorem sum2_eq (f : ℕ → ℕ → ℕ) : sum2 n f = ∑ i : Fin (n * 256), f (i.val / 256) (i.val % 256) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum2, sumN_eq, ← Fin.sum_univ_eq_sum_range (fun r => sumN 256 (f r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sumN_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := k.isLt
  have e : (finProdFinEquiv (r, k) : Fin (n * 256)).val = k.val + 256 * r.val := rfl
  rw [e, show (k.val + 256 * r.val) / 256 = r.val by omega, show (k.val + 256 * r.val) % 256 = k.val by omega]
theorem near_size (f : ℕ → ℕ) {B : ℕ} (hB : 0 < B) (h : (all2 n fun r x => near B (val (f r) x)) = true) :
    size (centred (vecN n f)) < B := by
  rw [vecN, ← Fips204.flat_centre, ← Fips204.norm_eq_size]; exact (near_iff rfl hB).1 h
theorem bitPack_enc (c : ℕ) (v : Vec n ℕ) (f : ℕ → ℕ → ℕ) (h : ∀ i, v i < 2 ^ c) (e : ∀ i, v i = f (i.val / 256) (i.val % 256)) :
    bitPack c v = enc n c f := by
  rw [← Fips204.flatMap_bitPack c v h, enc, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun r _ => ?_
  have s : ∑ k : Fin 256, Fips204.Ntt.elt v r k * 2 ^ (c * k.val) = mk c (fun x => Nat.mod (f r x) (Nat.pow 2 c)) 256 := by
    rw [mk_eq, Fips204.Pack.joined, ← Fin.sum_univ_eq_sum_range (fun k => Nat.mod (f r k) (Nat.pow 2 c) * 2 ^ (c * k))]
    refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
    have := k.isLt
    have b := h (finProdFinEquiv (r, k))
    have a := e (finProdFinEquiv (r, k))
    have d : (finProdFinEquiv (r, k) : Fin (n * 256)).val = k.val + 256 * r.val := rfl
    rw [d, show (k.val + 256 * r.val) / 256 = r.val by omega, show (k.val + 256 * r.val) % 256 = k.val by omega] at a
    rw [← a]; exact (Nat.mod_eq_of_lt b).symm
  rw [now_eq, bitPack, s]
  refine List.ext_getElem (by simp [Fips204.integerToBytes]; omega) fun i _ _ => ?_
  simp [Fips204.integerToBytes]

/-! ## Rounding and steering -/
def highN (x : ℕ) : ℕ := Nat.div (Nat.add x 4095) 8192
theorem high_val (t : Vec 6 Fq) (i) : (high t i).val = highN (t i).val := by
  have := ZMod.val_lt (t i)
  simp only [high_form, highN, modpm, Fin.val_ofNat, Nat.add_eq, q] at this ⊢
  generalize (t i).val = x at *
  show _ = (x + 4095) / 8192
  split_ifs <;> omega
theorem vecN_up (t : ℕ → ℕ) : vecN 6 (fun r => mkq fun x => Nat.mul (highN (val (t r) x)) 8192) = scaleUp (high (vecN 6 t)) :=
  funext fun i => by rw [vecN_mkq, scaleUp, high_val, vecN_val, Nat.mul_eq]; push_cast; rfl
def encN (x : ℕ) : ℕ := Nat.div (Nat.add (Nat.mul 1024 x) 8380417) 16760834
def decN (a b : ℕ) : ℕ := Nat.div (Nat.add (Nat.mul 16760834 (Nat.mod (Nat.add (encN a) (encN b)) 512)) 512) 1024
theorem vecN_dec (a b : ℕ → ℕ) : vecN 6 (fun r => mkq fun x => decN (val (a r) x) (val (b r) x)) =
    ShortLived.dec (ShortLived.enc 9 (vecN 6 a) + ShortLived.enc 9 (vecN 6 b)) := funext fun i => by
  rw [vecN_mkq, ShortLived.dec, Pi.add_apply, ShortLived.enc, ShortLived.enc, ← Nat.cast_add, ZMod.val_natCast, vecN_val, vecN_val]
  rfl
/-- Coefficient x of W + X^k c. -/
def shiftN (k W c x : ℕ) : ℕ :=
  Nat.add (dig 24 W x) (cond (Nat.ble k x) (dig 24 c (Nat.sub x k)) (Nat.mul 8380416 (dig 24 c (Nat.sub (Nat.add x 256) k))))
theorem vecN_shift (κ : Fin 16) (W c : ℕ → ℕ) : vecN 6 (fun r => mkq (shiftN κ.val (W r) (c r))) =
    vecN 6 W + rot (κ.val : ZMod 512) (vecN 6 c) := funext fun i => by
  have hk := κ.isLt
  have g : (κ.val : ZMod 512).val = κ.val := ZMod.val_cast_of_lt (by omega)
  have lt : i.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have sub : (i.modNat - (⟨(κ.val : ZMod 512).val % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256)).val =
      if κ.val ≤ i.val % 256 then i.val % 256 - κ.val else i.val % 256 + 256 - κ.val := by
    rw [Fin.sub_def]
    simp only [g, Fin.coe_modNat]
    split_ifs <;> omega
  have pos : (Negacyclic.shiftE (κ.val : ZMod 512) 6 i).val =
      (if κ.val ≤ i.val % 256 then i.val % 256 - κ.val else i.val % 256 + 256 - κ.val) + 256 * (i.val / 256) := by
    rw [← sub]; rfl
  have fl : Negacyclic.flip (κ.val : ZMod 512) 6 i = true ↔ ¬ κ.val ≤ i.val % 256 := by
    simp only [Negacyclic.flip, Fin.le_def, sub, Fin.coe_modNat]
    rw [decide_eq_false (by omega : ¬ 256 ≤ (κ.val : ZMod 512).val), Bool.false_xor, decide_eq_true_iff]
    split_ifs <;> omega
  rw [vecN_mkq, Pi.add_apply, Negacyclic.rot_apply, vecN_apply, vecN_apply, pos, shiftN, Nat.add_eq, Nat.cast_add, Bool.cond_eq_ite]
  congr 1
  by_cases c : κ.val ≤ i.val % 256
  · rw [if_pos (Nat.ble_eq.mpr c), if_pos c, if_neg (fun d => fl.1 d c),
      show (i.val % 256 - κ.val + 256 * (i.val / 256)) / 256 = i.val / 256 by omega,
      show (i.val % 256 - κ.val + 256 * (i.val / 256)) % 256 = i.val % 256 - κ.val by omega]
    rfl
  · rw [if_neg (by rwa [Nat.ble_eq]), if_neg c, if_pos (fl.2 c), Nat.mul_eq, Nat.cast_mul, minus,
      show (i.val % 256 + 256 - κ.val + 256 * (i.val / 256)) / 256 = i.val / 256 by omega,
      show (i.val % 256 + 256 - κ.val + 256 * (i.val / 256)) % 256 = i.val % 256 + 256 - κ.val by omega, neg_one_mul]
    rfl
def lowN (x : ℕ) : ℕ := cond (Nat.ble 8118529 x) (Nat.sub 8380417 x)
  (now (Nat.mod x 523776) fun r => cond (Nat.ble r 261888) r (Nat.sub 523776 r))
theorem low_abs (r : Fq) : |(decompose r).2| = lowN r.val := by
  have := ZMod.val_lt r
  simp only [decompose_form, lowN, now_eq, modpm, Bool.cond_eq_ite, Nat.ble_eq, Nat.sub_eq, q] at this ⊢
  generalize r.val = x at *
  rw [show Nat.mod x 523776 = x % 523776 from rfl]
  split_ifs <;> simp only [abs_eq_max_neg] <;> omega
def scoreN (v : ℕ → ℕ) : ℕ := sum2 6 fun r x => now (Nat.sub (Nat.add 46818 (lowN (val (v r) x))) 261888) fun d => Nat.mul d d
theorem score_eq (v : ℕ → ℕ) : ShortLived.score 46818 (vecN 6 v) = scoreN v := by
  rw [scoreN, sum2_eq, ShortLived.score, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [low_abs, vecN_val, now_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_eq, Nat.cast_mul, sq]
  generalize lowN _ = d
  have : max ((46818 : ℤ) + d - 261888) 0 = ((46818 + d - 261888 : ℕ) : ℤ) := by omega
  rw [this]
theorem pick_eq {R : ℤ} {A : Mat} {W : Vec 6 Fq} {k : Fin 16} (h : ∀ κ ≠ k,
    ShortLived.score R (W + rot k.val (ShortLived.column A)) < ShortLived.score R (W + rot κ.val (ShortLived.column A))) :
    ShortLived.pick R A W = k := by
  rw [ShortLived.pick, List.argmin_eq_some_iff.2 ⟨List.mem_finRange k, fun a _ => ?_, fun a _ c => ?_⟩]
  · rfl
  · by_cases e : a = k
    exacts [e ▸ le_rfl, (h a e).le]
  · by_cases e : a = k
    exacts [e ▸ le_rfl, absurd c (not_le.2 (h a e))]
def topN (x : ℕ) : ℕ := Nat.mod (cell 261888 x) 16
theorem top_val (v : ℕ → ℕ) (i) : (highBits (vecN 6 v) i).val = topN (val (v (i.val / 256)) (i.val % 256)) := by
  have a := Refine.Nilas.highBits_eq (vecN 6 v i)
  rw [(round_spec Fips204.Derived.stock65 _).1, vecN_val] at a
  exact (Int.natCast_inj.1 a).symm
theorem hints_eq (u v : ℕ → ℕ) : weight (Nilas.hintsFor (vecN 6 u) (highBits (vecN 6 v))) =
    sum2 6 fun r x => cond (Nat.beq (topN (val (u r) x)) (topN (val (v r) x))) 0 1 := by
  rw [sum2_eq, weight, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← top_val, ← top_val, Bool.cond_eq_ite]
  simp only [Nilas.hintsFor, Nat.beq_eq, decide_eq_true_eq, (ZMod.val_injective 16).eq_iff, ite_not]
theorem vecN_unit (k : Fin 16) : vecN 5 (fun r => mkq fun x => cond (Nat.beq r 0 && Nat.beq x k.val) 1 0) = modq (Nilas.unit k) :=
  funext fun i => by
    have hk := k.isLt
    have e : (finProdFinEquiv ((0 : Fin 5), (⟨k.val, by omega⟩ : Fin 256)) : Fin (5 * 256)).val = k.val + 256 * 0 := rfl
    rw [vecN_mkq, modq, Nilas.unit, Bool.cond_eq_ite]
    simp only [Bool.and_eq_true, Nat.beq_eq, Fin.ext_iff, e]
    split_ifs <;> first | omega | simp
theorem noise_eq (A : Mat) (c : Fin 256 → ℤ) (s y : Pair) (W : Vec 6 Fq) (k : Fin 16) :
    _root_.RangeKeys.Progress.noise A c s y W = W + rot k.val (ShortLived.column A) -
      (A.app (modq (y.1 + scale c s.1) + modq (Nilas.unit k)) - scale c (scaleUp (high (image A s)))) := by
  have := gap_of_response A c y s
  rw [_root_.RangeKeys.Progress.noise, add_sub_assoc (W - _), ← this]
  simp only [app_add, Nilas.app_unit]
  abel

end Refine.RangeKeys.Drawn
