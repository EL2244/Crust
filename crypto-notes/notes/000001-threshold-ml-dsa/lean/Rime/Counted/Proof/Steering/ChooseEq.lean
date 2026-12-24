import Rime.Counted.Proof.Steering.CellsEq
import Rime.Counted.Proof.Steering.SparseEq
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 400
namespace Rime.Counted.Steering.In
open Classical Finset Cost.Val
open Rime
open Common (q Bytes Mat Vec Fq Out Pair Prog PK Sig scale modq high sampleInBall w1Encode modpm ringMul)
open Common.Negacyclic (divNat_pair modNat_pair pair_div_mod)
open Cost.Data (code)
open scoped Rime.Counted.Steering.In.Quick
variable {a b k m m' n N : ℕ}

def gap (x y : ℕ) : ℕ := x - y + (y - x)
theorem gap_cast (x y : ℕ) : (gap x y : ℤ) = |(x : ℤ) - y| := by unfold gap; rw [abs_eq_max_neg]; omega
def raised (x : Challenge) (k : Fin 256) : ℕ := (conj x k + 1).toNat
theorem raised_spec {x : Challenge} (h : ∀ k, |x k| ≤ 1) (k) : raised x k ≤ 2 ∧ (raised x k : ℤ) = 1 + conj x k := by
  have := abs_le.1 (h 0); have := abs_le.1 (h (-k)); unfold raised conj; split_ifs <;> omega
def overlap (X : ℕ → ℕ) (L : List ℕ) : ℕ := ∑ m : Fin 127, gap (termSum X L (.ofNat _ ((m.val + 1) % 2 ^ 8))) 49 ^ 2
theorem admissible_iff {x : Challenge} (h : ∀ k, |x k| ≤ 1) :
    admissible x = true ↔ (starts x).length = 49 ∧ overlap (ext 2 (raised x)) (starts x) ≤ 2048 := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, h, implies_true, true_and, ← starts_length]
  refine and_congr_right fun l => ?_
  have e : ∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, times x (conj x) m ^ 2 = (overlap (ext 2 (raised x)) (starts x) : ℤ) := by
    rw [overlap, Nat.cast_sum]
    refine (sum_bij' (fun m : Fin 127 => fun _ => Fin.ofNat 256 ((m.val + 1) % 2 ^ 8)) (fun m hm => ⟨m.val - 1, by simp at hm; omega⟩)
      (fun m _ => by simp; omega) (fun _ _ => mem_univ _) (fun m _ => Fin.ext (by simp; omega))
      (fun m hm => Fin.ext (by simp at hm ⊢; omega)) fun m _ => ?_).symm
    rw [Nat.cast_pow, gap_cast, termSum_cast (raised_spec h) (by norm_num) h, l, sq_abs, times]; simp
  rw [e]; norm_cast
def lowKey (x : Fq) : ℕ := ((x.val + 4095) % 2 ^ 13 * 2 ^ 19 + 2617600) / q
theorem lowKey_spec (x : Fq) : lowKey x ≤ 512 ∧ (lowKey x : ℤ) = 256 + (modpm x.val 8192 * 2 ^ 19 + q / 2) / q := by
  have e : modpm x.val 8192 = ((x.val + 4095) % 2 ^ 13 : ℕ) - 4095 := by unfold modpm; split_ifs <;> omega
  have : (x.val + 4095) % 2 ^ 13 < 8192 := Nat.mod_lt _ (by norm_num)
  rw [e, lowKey]; generalize (x.val + 4095) % 2 ^ 13 = y at *; simp only [q]; omega
def keyGrid (t : Vec 6 Fq) (i : Fin 6) (k : Fin 256) : ℕ := lowKey (t (finProdFinEquiv (i, k)))
def reach (hid : ℕ) : ℕ := hid * 24 / 10 * 2 ^ 19 / q
theorem reach_le {hid : ℕ} (h : hid < 2 ^ 15) : reach hid ≤ 4920 := by simp only [reach, q]; omega
def costOf (r top a : ℕ) : ℕ := if a ≤ 16384 then ((r - (16384 - a)) / 2 ^ 2) ^ 2 else top - ((r - (a - 16384)) / 2 ^ 2) ^ 2
def sizeOf' (y : ℕ) : ℕ := min (gap ((y + 20224) % 2 ^ 16) 32768) 32767
def maskScore (r top : ℕ) (O : Flat) (C : Fin 256 → ℕ) : ℕ :=
  ∑ k : Fin 256, ∑ i : Fin 6, costOf r top (sizeOf' (O (finProdFinEquiv (i, k)) + lane 15 (C k) i))
theorem cost_cast (r : ℕ) {o s : ℤ} {y : ℕ} (e : o + 65536 + (s + 12544) = y) :
    (let x : ℤ := (o + s + 32768) % 2 ^ 16 - 32768; let d : ℤ := 16384 - min |x| 32767; let g : ℤ := max ((r : ℤ) - |d|) 0 / 4
      if 0 ≤ d then g ^ 2 else 2 * (r / 4) ^ 2 - g ^ 2 : ℤ) = costOf r (2 * (r / 4) ^ 2) (sizeOf' y) := by
  have e1 : min |(o + s + 32768) % 2 ^ 16 - 32768| 32767 = (sizeOf' y : ℤ) := by
    have : (o + s + 32768) % 2 ^ 16 = ((y + 20224) % 2 ^ 16 : ℕ) := by omega
    rw [this, sizeOf', Nat.cast_min, gap_cast]; rfl
  simp only [e1, costOf]
  generalize sizeOf' y = a
  by_cases g : a ≤ 16384
  · rw [if_pos (by omega), if_pos g, Nat.cast_pow, abs_of_nonneg (by omega)]; congr 1; omega
  · have : ((r - (a - 16384)) / 2 ^ 2) ^ 2 ≤ (r / 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [if_neg (by omega), if_neg g, Nat.cast_sub (by omega), abs_of_neg (by omega)]; push_cast; congr 2; omega
def scoreIf (r top : ℕ) (X : ℕ → ℕ) (O : Flat) (x : Challenge) : Option ℕ :=
  if admissible x then some (maskScore r top O (termSum X (starts x))) else none
def firstOf (S : Fin 8 → Option ℕ) : Option (Fin 8) := ((List.finRange 8).filter fun m => (S m).isSome).argmin fun m => (S m).getD 0
theorem choose_eq (hid : ℕ) (t : Vec 6 Fq) (C : Cells) {x : Fin 8 → Challenge} (h : ∀ m k, |x m k| ≤ 1) {O : Fin 8 → Flat}
    (hO : ∀ m p, C.o m p + 65536 = O m p) : choose hid t C x =
      firstOf fun m => scoreIf (reach hid) (2 * (reach hid / 4) ^ 2) (lanes 15 512 (keyGrid t)) (O m) (x m) := by
  have e (r top X O x) : (scoreIf r top X O x).isSome = admissible x := by unfold scoreIf; split_ifs with g <;> simp [g]
  rewrite [Rime.choose, Common.low_fun]
  simp only [firstOf, e]
  refine least_eq _ _ fun m e => ?_
  have a : admissible (x m) = true := (List.mem_filter.1 e).2
  have l := ((admissible_iff (h m)).1 a).1
  rw [scoreIf, if_pos a, Option.getD_some, Fin.getElem_fin, Vector.getElem_ofFn, sum_places, maskScore, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => cost_cast _ ?_
  rw [lane_sum (G := keyGrid t) (fun _ _ => (lowKey_spec _).1) (by rw [l]; norm_num), Nat.cast_add, ← hO,
    termSum_cast (P := keyGrid t i) (fun k => lowKey_spec _) (by norm_num) (h m), l]
  simp only [scale, ringMul, divNat_pair, modNat_pair]
  simp [add_comm]
end Rime.Counted.Steering.In
