import Refine.Serac.Statement.Keygen
import Refine.SeedEngine.Proof.Prime.Field
/-! # Key generation on true values -/
noncomputable section
namespace Refine.Serac.Proof
open Refine.SeedEngine Keygen
namespace Compare

/-- Run number t of 2^i bits. -/
def chunk (a i t : ℕ) : ℕ := a / 2 ^ (2 ^ i * t) % 2 ^ 2 ^ i
def node (a b : ℕ) : Fp × Fp := (if a < b then 1 else 0, if a = b then 1 else 0)
def width (n i : ℕ) : ℕ := (n + 2 ^ i - 1) / 2 ^ i
/-- The nodes of level i for the numbers a and b. -/
def nodes (n i a b : ℕ) : List (Fp × Fp) := (List.range (width n i)).map fun t => node (chunk a i t) (chunk b i t)
/-- One level, on the nodes of one number. -/
def up (l : List (Fp × Fp)) : List (Fp × Fp) :=
  (List.range (l.length / 2)).map (fun i => (l[2 * i + 1]!.2 * l[2 * i]!.1 + l[2 * i + 1]!.1, l[2 * i + 1]!.2 * l[2 * i]!.2)) ++ l.drop (2 * (l.length / 2))
def level (y : Nodes) : Nodes := joinUp y ((couples y).map (fun c => c.2.2 * c.1.1 + c.2.1) ++ (couples y).map fun c => c.2.2 * c.1.2)

theorem chunk_lt (a i t : ℕ) : chunk a i t < 2 ^ 2 ^ i := Nat.mod_lt _ (by positivity)
theorem chunk_succ (a i t : ℕ) : chunk a (i + 1) t = chunk a i (2 * t) + 2 ^ 2 ^ i * chunk a i (2 * t + 1) := by
  rw [chunk, chunk, chunk, show 2 ^ 2 ^ (i + 1) = 2 ^ 2 ^ i * 2 ^ 2 ^ i by rw [← pow_add]; congr 1; ring, Nat.mod_mul, Nat.div_div_eq_div_mul,
    ← pow_add, show 2 ^ (i + 1) * t = 2 ^ i * (2 * t) by ring, ← Nat.mul_succ]
theorem chunk_zero {a n i t : ℕ} (ha : a < 2 ^ n) (h : width n i ≤ t) : chunk a i t = 0 := by
  have : n ≤ 2 ^ i * t := by
    have p := Nat.two_pow_pos i
    have := (Nat.div_lt_iff_lt_mul p).1 (Nat.lt_succ_of_le h)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  rw [chunk, Nat.div_eq_of_lt (ha.trans_le (Nat.pow_le_pow_right (by norm_num) this)), Nat.zero_mod]
theorem width_succ (n i : ℕ) : width n (i + 1) = (width n i + 1) / 2 := by
  have p := Nat.two_pow_pos i
  rw [width, width, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.add_div_right _ p]
  congr 2; omega
theorem node_join {W a b a' b' : ℕ} (ha : a < W) (hb : b < W) : node (a + W * a') (b + W * b') =
    ((node a' b').2 * (node a b).1 + (node a' b').1, (node a' b').2 * (node a b).2) := by
  unfold node
  rcases lt_trichotomy a' b' with h | rfl | h
  · have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    rw [if_pos (by omega), if_neg (by omega), if_neg h.ne, if_pos h]; simp
  · simp
  · have := Nat.mul_le_mul_left W (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    rw [if_neg (by omega), if_neg (by omega), if_neg h.ne', if_neg h.not_gt]; simp
theorem nodes_length (n i a b : ℕ) : (nodes n i a b).length = width n i := by simp [nodes]
theorem up_nodes {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (i : ℕ) : up (nodes n i a b) = nodes n (i + 1) a b := by
  have w := width_succ n i
  have get {t} (h : t < width n i) : (nodes n i a b)[t]! = node (chunk a i t) (chunk b i t) := by simp [nodes, h]
  refine List.ext_getElem? fun t => ?_
  unfold up
  rw [nodes_length]
  by_cases h2 : t < width n (i + 1)
  · have e : (nodes n (i + 1) a b)[t]? = some (node (chunk a (i + 1) t) (chunk b (i + 1) t)) := by simp [nodes, h2]
    rw [e, chunk_succ, chunk_succ]
    by_cases c : t < width n i / 2
    · rw [List.getElem?_append_left (by simpa using c), List.getElem?_map, List.getElem?_range c, Option.map_some, get (by omega), get (by omega),
        node_join (chunk_lt ..) (chunk_lt ..)]
    · rw [List.getElem?_append_right (by simpa using c), chunk_zero ha (t := 2 * t + 1) (by omega), chunk_zero hb (t := 2 * t + 1) (by omega),
        List.getElem?_drop, List.length_map, List.length_range, show 2 * (width n i / 2) + (t - width n i / 2) = 2 * t by omega]
      simp [nodes, show 2 * t < width n i by omega]
  · rw [List.getElem?_eq_none (by simp [nodes_length]; omega), List.getElem?_eq_none (by simp [nodes_length]; omega)]

theorem flat_at {α β : Type} (f : α → List β) (h : ℕ) : ∀ (y : List α), (∀ l ∈ y, (f l).length = h) → ∀ c (hc : c < y.length) i, i < h →
    (y.flatMap f)[c * h + i]? = (f y[c])[i]?
  | l :: y, H, 0, _, i, hi => by simp [List.getElem?_append_left, H l, hi]
  | l :: y, H, c + 1, hc, i, hi => by
    have := H l (by simp)
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [Nat.succ_mul]; omega), show (c + 1) * h + i - (f l).length = c * h + i by rw [Nat.succ_mul]; omega,
      flat_at f h y (fun l hl => H l (by simp [hl])) c (by simpa using hc) i hi]
    simp
theorem level_eq {y : Nodes} {w : ℕ} (h : ∀ l ∈ y, l.length = w) : level y = y.map up := by
  refine List.ext_getElem (by simp [level, joinUp]) fun c h1 h2 => ?_
  have hc : c < y.length := by simpa using h2
  have lw := h _ (List.getElem_mem hc)
  simp only [level, joinUp, List.getElem_mapIdx, List.getElem_map, up]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  have at' : (couples y)[c * (y[c].length / 2) + i]? = some (y[c][2 * i]!, y[c][2 * i + 1]!) := by
    rw [couples, flat_at _ (y[c].length / 2) y (fun l hl => by simp [h l hl, lw]) c hc i hi]; simp [hi]
  have lt := (List.getElem?_eq_some_iff.1 at').1
  generalize c * (y[c].length / 2) = z at at' lt
  generalize couples y = all at at' lt
  have half : all.length + all.length = 2 * all.length := by omega
  simp [half, add_assoc, List.getElem?_append_left, List.getElem?_append_right, lt, (List.getElem?_eq_some_iff.1 at').2]
theorem levels {n : ℕ} {x bounds : List ℕ} (h : ∀ a ∈ x ++ bounds, a < 2 ^ n) (k : ℕ) :
    level^[k] (List.zipWith (nodes n 0) x bounds) = List.zipWith (nodes n k) x bounds := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, level_eq (w := width n k) fun l hl => by
      obtain ⟨i, _, rfl⟩ := List.getElem_of_mem hl; simp [nodes_length]]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_zipWith]
    exact up_nodes (h _ (by simp)) (h _ (by simp)) k
theorem leaves_eq {n : ℕ} {x bounds : List ℕ} (hl : x.length = bounds.length) :
    leaves (x.flatMap fun a => (List.range n).map fun j => ((a.testBit j).toNat : Fp)) bounds = List.zipWith (nodes n 0) x bounds := by
  refine List.ext_getElem (by simp [leaves, hl]) fun c h1 h2 => ?_
  have hc : c < bounds.length := by simpa [leaves] using h1
  have total : (x.flatMap fun a => (List.range n).map fun j => ((a.testBit j).toNat : Fp)).length = n * bounds.length := by
    simp [List.length_flatMap, List.map_const', hl, mul_comm]
  have room := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hc)
  rw [Nat.mul_succ] at room
  simp only [leaves, List.getElem_mapIdx, List.getElem_zipWith, total, Nat.mul_div_cancel _ (show 0 < bounds.length by omega)]
  refine List.ext_getElem (by simp [total, nodes_length, width]; omega) fun j h3 h4 => ?_
  have hj : j < n := by simpa [nodes_length, width] using h4
  have at' := flat_at (fun a => (List.range n).map fun j => ((a.testBit j).toNat : Fp)) n x (by simp) c (by omega) j hj
  rw [List.getElem?_map, List.getElem?_range hj, mul_comm, Option.map_some, List.getElem?_eq_some_iff] at at'
  simp only [List.getElem_mapIdx, List.getElem_take, List.getElem_drop, at'.2, nodes, List.getElem_map, List.getElem_range, chunk, node, pow_zero,
    one_mul, pow_one, ← Nat.toNat_testBit]
  cases x[c].testBit j <;> cases bounds[c].testBit j <;> simp
theorem last_level : ∀ n ≤ 128, 1 ≤ n → width n (widths n).length = 1 ∧ n ≤ 2 ^ (widths n).length := by decide +kernel
end Compare
open Compare

theorem trit_forms {p : ℕ} (hp : p.Prime) (a s c : ZMod p) :
    (a * Ring.inverse s - a ^ 2 * Ring.inverse (s ^ 2)) * Ring.inverse c = (a * s⁻¹ - a ^ 2 * s⁻¹ ^ 2) * c⁻¹ := by
  have := Fact.mk hp
  have e (x : ZMod p) : Ring.inverse x = x⁻¹ := Ring.inverse_eq_inv x
  rw [e, e, e]
  exact congrArg (fun z => (a * s⁻¹ - a ^ 2 * z) * c⁻¹) (inv_pow s 2).symm

theorem keygenTrueValues : Keygen.TrueValues := by
  refine ⟨fun n x bounds h1 h2 hl h => ?_, fun a => trit_forms SeedEngine.Proof.wideP_prime a _ _, fun Y R i hi => ?_⟩
  · show (level^[_] _).map _ = _
    obtain ⟨w, r⟩ := last_level n h2 h1
    rw [leaves_eq hl, levels h]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have small {a} (ha : a < 2 ^ n) : chunk a (widths n).length 0 = a := by
      rw [chunk, mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (ha.trans_le (Nat.pow_le_pow_right (by norm_num) r))]
    simp only [List.getElem_map, List.getElem_zipWith, nodes, w, List.range_one, List.map_singleton, node]
    rw [small (h _ (by simp)), small (h _ (by simp))]
  · intro D
    have hc : ((cap i : ℕ) : Fp).val = cap i := ZMod.val_cast_of_lt (by
      have : ∀ i < 2, cap i < wideP := by decide +kernel
      exact this i hi)
    show _ = (if R.val ≤ D.val then 1 else 0) - (if R.val < (D - cap i).val then 1 else 0) + if D.val < ((cap i : ℕ) : Fp).val then 1 else 0
    simp only [hc, Nat.lt_succ_iff]

end Refine.Serac.Proof
