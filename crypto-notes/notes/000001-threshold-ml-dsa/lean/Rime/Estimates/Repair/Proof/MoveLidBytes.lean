import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Rime.Estimates.Repair.Model.Protocol
import Rime.Proof.Functions
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Lidded
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setting} {α β : Type}
theorem zip_twice {f : α → α → α} (h : ∀ a b, f (f a b) b = a) : ∀ (x y : List α), x.length ≤ y.length →
    List.zipWith f (List.zipWith f x y) y = x
  | [], _, _ => by simp
  | _ :: _, [], l => by simp at l
  | a :: x, b :: y, l => by simp [h, zip_twice h x y (by simpa using l)]
theorem xor_twice (x y : Bytes) (l : x.length ≤ y.length) : xorBytes (xorBytes x y) y = x :=
  zip_twice (fun a b => Fin.ext (by
    have h := Nat.xor_lt_two_pow (n := 8) a.2 b.2
    simp only [Fin.ofNat, Nat.mod_eq_of_lt h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.mod_eq_of_lt a.2])) x y l
theorem flat_length (l : List Key) : (Rime.flat l).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [Rime.flat, List.flatMap_cons, List.length_append] at *; rw [ih]; simp [B.bytes]; omega
theorem flat_get (l : List Key) (k : ℕ) (h : k < l.length) (i : Fin 32) : (Rime.flat l).getD (32 * k + i) 0 = l[k] i := by
  induction l generalizing k with
  | nil => simp at h
  | cons a l ih =>
    have e : Rime.flat (a :: l) = List.ofFn a ++ Rime.flat l := rfl
    rw [e, List.getD_eq_getElem?_getD]
    cases k with
    | zero => rw [List.getElem?_append_left (by simp), List.getElem?_ofFn]; simp
    | succ k =>
      rw [List.getElem?_append_right (by simp; omega), ← List.getD_eq_getElem?_getD, List.length_ofFn,
        show 32 * (k + 1) + i - 32 = 32 * k + i by omega, ih k (by simpa using h)]; rfl
theorem keys_flat (l : List Key) : keys (Rime.flat l) = l := by
  refine List.ext_getElem (by simp [keys, flat_length]) fun k h h' => ?_
  simp only [keys, List.getElem_map, List.getElem_range]; exact funext (flat_get l k h')
theorem flat_inj {l l' : List Key} (h : Rime.flat l = Rime.flat l') : l = l' := by rw [← keys_flat l, h, keys_flat]
theorem xor_self {n : ℕ} (a : B n) : xor a a = 0 := by funext i; apply Fin.ext; simp [xor]
theorem xor_zero {n : ℕ} (a : B n) : xor a 0 = a := by funext i; apply Fin.ext; simp [xor]
theorem mem_parts (C : PieceSet G) : C ∈ pieceSets G := by
  refine List.mem_filterMap.2 ⟨Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1), List.mem_range.2 (Nat.ofBits_lt_two_pow _), ?_⟩
  have : (univ.filter fun i : Party G => (Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1)).testBit i) = C.1 := by
    ext i; simp
  simp only [this, C.2, dif_pos]
theorem mem_held {i : Party G} {C : PieceSet G} : C ∈ held i ↔ i ∉ C.1 := by simp [held, mem_parts]
theorem common_self (i : Party G) : common i i = held i := List.filter_eq_self.2 fun _ h => by simpa using mem_held.1 h
theorem held_le (i : Party G) : (held i).length ≤ G.width := (List.length_filter_le ..).trans (Nat.le_add_left ..)
theorem held_pos (le : G.t ≤ G.n) (i : Party G) : 1 ≤ (held i).length := by
  obtain ⟨C, h, c⟩ := exists_subset_card_eq (s := univ.erase i) (n := G.t - 1) (by simp; omega)
  exact List.length_pos_of_mem (mem_held.2 (show i ∉ (⟨C, c⟩ : PieceSet G).1 from fun m => by simpa using h m))
theorem num_inj {i j : Party G} (h : number i = number j) : i = j := Fin.ext (by simpa [number] using h)

theorem avg_comm (p : PMF α) (q : PMF β) (φ : α → β → ℝ≥0∞) :
    avg p (fun a => avg q fun b => φ a b) = avg q fun b => avg p fun a => φ a b := by
  simp only [avg, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm ..
theorem avg_pair [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (φ : α × β → ℝ≥0∞) :
    avg (unif (α × β)) φ = avg (unif α) fun a => avg (unif β) fun b => φ (a, b) := by
  simp only [avg, unif, PMF.uniformOfFintype_apply, ← ENNReal.tsum_mul_left, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.tsum_prod', ENNReal.mul_inv (by simp) (by simp)]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_assoc ..
def fill (n : ℕ) (x : Bytes) : B n := fun k => x.getD k 0
theorem take_fill {n : ℕ} (x : Bytes) (y : B n) : (xor (fill n x) y).bytes.take x.length = xorBytes x y.bytes := by
  refine List.ext_getElem (by simp [xorBytes, B.bytes]) fun k a b => Fin.ext ?_
  have : k < x.length := by simp [xorBytes] at b; exact b.1
  simp [xorBytes, B.bytes, xor, fill, this, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (Fin.isLt _) (Fin.isLt _))]
theorem avg_xor {n : ℕ} (a : B n) (φ : B n → ℝ≥0∞) : avg (unif (B n)) (fun y => φ (xor a y)) = avg (unif (B n)) φ := by
  conv_rhs => rw [← unif_xor_left a, avg_map]
  rfl
def unit : ℝ≥0∞ := (Fintype.card Key : ℝ≥0∞)⁻¹
theorem unit_real : unit.toReal = 1 / 2 ^ 256 := by
  simp only [unit, Fintype.card_fun, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]; norm_num
theorem unit_ne_top : unit ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
theorem zero_rare {n : ℕ} {x : Bytes} (lo : 32 ≤ x.length) (hi : x.length ≤ n) :
    avg (unif (B n)) (fun y => if xorBytes x y.bytes = x then 1 else 0) ≤ unit := by
  let top (y : B n) : Key := fun i => y ⟨i, by omega⟩
  have zero (y : B n) (h : xorBytes x y.bytes = x) : top y = 0 := by
    funext i
    have l : i.val < x.length := by omega
    have e := List.getElem_of_eq h (i := i) (by simp [xorBytes, B.bytes]; omega)
    have e' := congrArg Fin.val e
    simp only [xorBytes, B.bytes, List.getElem_zipWith, List.getElem_ofFn, Fin.ofNat,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (Fin.isLt _) (Fin.isLt _))] at e'
    exact Fin.ext (Nat.xor_right_inj.1 (e'.trans (Nat.xor_zero _).symm))
  refine (avg_le_avg (F' := fun y => if top y = 0 then 1 else 0) fun y _ => ?_).trans ?_
  · split_ifs with a b <;> simp_all
  refine ((avg_const (unif Key) _).symm.trans (congrArg (avg _) (funext fun k : Key =>
    (avg_xor (fill n k.bytes) fun y => if top y = 0 then (1 : ℝ≥0∞) else 0).symm))).le.trans ?_
  rw [avg_comm]
  refine (avg_le_avg fun y _ => ?_).trans (avg_const ..).le
  refine (avg_le_avg (F' := fun k => if k = top y then 1 else 0) fun k _ => ?_).trans (by simp [avg, unif, unit])
  split_ifs with a b
  · rfl
  · refine (b (funext fun i => Fin.ext ?_)).elim
    have := congrArg Fin.val (congrFun a i)
    have e : k.bytes.getD i 0 = k i := by rw [B.bytes, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simpa [top, xor, fill, e, -List.getD_eq_getElem?_getD] using this
  all_goals simp
end Rime.Estimates.Repair.Moves.Lidded
