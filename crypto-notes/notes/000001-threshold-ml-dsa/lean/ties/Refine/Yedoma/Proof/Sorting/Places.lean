import Refine.Yedoma.Statement.Sorting
import ExactSeeds.Proof.Sorting
/-! # The numbers of the three shapes, and the lanes of nodes -/
namespace Refine.Yedoma.Proof.Sorting
open yedoma Finset
open _root_.ExactSeeds.Sorter (blocks)

/-- The lane of node v among the nodes under one child of the root, whose levels above have these fans. -/
def pos : List ℕ → ℕ → ℕ
  | [], _ => 0
  | m :: l, v => v % m * l.prod + pos l (v / m)
theorem pos_lt : ∀ (l : List ℕ) (v : ℕ), 0 < l.prod → pos l v < l.prod
  | [], _, _ => by simp [pos]
  | m :: l, v, h => by
    rw [List.prod_cons] at h ⊢
    have h1 := pos_lt l (v / m) (Nat.pos_of_mul_pos_left h)
    have h2 := Nat.mul_le_mul_right l.prod (show v % m + 1 ≤ m from Nat.mod_lt _ (Nat.pos_of_mul_pos_right h))
    rw [Nat.succ_mul] at h2
    simp only [pos]; omega
theorem pos_cons {m k : ℕ} (l : List ℕ) (v : ℕ) (h : k < m) : pos (m :: l) (m * v + k) = k * l.prod + pos l v := by
  rw [pos, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]

/-- The fans from level i up to the children of the root, and the levels under level i as the model lists them. -/
def fansFrom (s : Shape) (i : ℕ) : List ℕ := (s.fans.take s.levels).drop i
def width (s : Shape) (i : ℕ) : ℕ := (fansFrom s i).prod
def lowerLevels (s : Shape) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 => (s.fans[i]!, s.caps[i + 1]!) :: lowerLevels s i

variable (kind : profile.Kind)
theorem fansFrom_cons : ∀ i < (shape kind).levels, fansFrom (shape kind) i = (shape kind).fans[i]! :: fansFrom (shape kind) (i + 1) := by
  cases kind <;> decide
theorem fansFrom_top : fansFrom (shape kind) (shape kind).levels = [] := by cases kind <;> decide
theorem level_facts : ∀ i < (shape kind).levels, let s := shape kind
    2 ≤ s.fans[i]! ∧ s.fans[i]! ≤ 4 ∧ s.caps[i]! ≤ s.caps[i + 1]! ∧ s.caps[i + 1]! ≤ 2 * s.caps[i]! ∧ s.caps[i + 1]! ≤ 30 ∧
    s.fans[i]! = 2 ^ s.fans[i]!.log2 := by cases kind <;> decide
theorem width_facts : ∀ i ≤ (shape kind).levels, let s := shape kind
    0 < width s i ∧ width s i ≤ 32 ∧ blocks (lowerLevels s i) * width s i = width s 0 ∧
    blocks (lowerLevels s i) = 2 ^ ∑ j ∈ range i, s.fans[j]!.log2 := by cases kind <;> decide
theorem shape_numbers : let s := shape kind
    s.blocks = s.wide * width s 0 ∧ s.places = 8 * s.blocks ∧ 3 ≤ s.wide ∧ s.wide ≤ 6 ∧ 15 ≤ s.slots ∧ s.slots ≤ 26 ∧
    (s.caps[0]! = 7 ∨ s.caps[0]! = 8) ∧ s.levels ≤ 4 ∧ 0 < s.blocks ∧ s.blocks ≤ 192 ∧ s.prefixes[0]! = s.caps[s.levels]! ∧
    s.prefixes[s.wide - 1]! = s.slots ∧ s.wide ≤ 2 ^ Nat.clog 2 s.wide ∧ Nat.clog 2 s.wide ≤ 3 ∧
    3 + (∑ j ∈ range s.levels, s.fans[j]!.log2) + Nat.clog 2 s.wide = s.inner + s.outer := by cases kind <;> decide
theorem blocks_facts : let s := shape kind
    64 ≤ s.blocks ∧ 4 * s.slots ≤ s.blocks ∧ 4608 / s.blocks * s.blocks = 4608 ∧
    ∑ i ∈ range s.levels, (s.fans[i]! - 1) * width s (i + 1) ≤ width s 0 ∧ ∑ i ∈ range s.levels, (s.fans[i]! - 1) ≤ 6 := by
  cases kind <;> decide
/-- The price of the sums of all levels, where a sum on the lanes of one node has the price d. -/
theorem levels_price (d : ℕ) : ∑ i ∈ range (shape kind).levels, ((shape kind).fans[i]! - 1) * (d * width (shape kind) (i + 1) + 1) ≤
    d * width (shape kind) 0 + 6 := by
  obtain ⟨-, -, -, a, b⟩ := blocks_facts kind
  simp only [Nat.mul_add, Nat.mul_one, sum_add_distrib, Nat.mul_left_comm _ d, ← mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_left d a) b
theorem root_facts : ∀ i < (shape kind).wide, 0 < i → let s := shape kind
    s.prefixes[i]! ≤ 31 ∧ s.prefixes[i]! ≤ (if i = 1 then s.caps[s.levels]! else s.prefixes[i - 1]!) + s.caps[s.levels]! := by
  cases kind <;> decide
theorem layout_facts : let s := shape kind; let T := layoutOf kind
    T.inner = lowerLevels s s.levels ∧ T.block = s.caps[0]! ∧ T.slots = s.slots ∧ T.starts.length + 1 = s.wide ∧ T.size = s.blocks ∧
    ∀ k < s.wide, T.late k = s.prefixes[k]! := by cases kind <;> decide
theorem position_eq : ∀ b < (shape kind).blocks, let s := shape kind
    s.position b = b / width s 0 * width s 0 + pos (fansFrom s 0) (b % width s 0) := by cases kind <;> decide +kernel
theorem position_perm : ((List.range (shape kind).blocks).map (shape kind).position).Perm (List.range (shape kind).blocks) := by
  cases kind <;> decide +kernel
theorem position_below {b : ℕ} (h : b < (shape kind).blocks) : (shape kind).position b < (shape kind).blocks :=
  List.mem_range.1 ((position_perm kind).subset (List.mem_map_of_mem (List.mem_range.2 h)))
theorem position_onto {p : ℕ} (h : p < (shape kind).blocks) : ∃ b < (shape kind).blocks, (shape kind).position b = p := by
  simpa using (position_perm kind).symm.subset (List.mem_range.2 h)
theorem position_inj {a b : ℕ} (ha : a < (shape kind).blocks) (hb : b < (shape kind).blocks)
    (h : (shape kind).position a = (shape kind).position b) : a = b :=
  List.inj_on_of_nodup_map ((position_perm kind).nodup_iff.2 List.nodup_range) (List.mem_range.2 ha) (List.mem_range.2 hb) h
theorem places_le : (shape kind).places ≤ 2 ^ ((shape kind).inner + (shape kind).outer) := by cases kind <;> decide
theorem lane_eq (n b a : ℕ) {t : ℕ} (ht : t < 8) :
    (shape kind).lane n (8 * b + t) a = (t * (shape kind).blocks + (shape kind).position b) * n + a := by
  rw [Shape.lane, show (8 * b + t) % 8 = t by omega, show (8 * b + t) / 8 = b by omega]
theorem sum_position {M : Type} [AddCommMonoid M] (g : ℕ → M) :
    ∑ p ∈ range (shape kind).blocks, g p = ∑ b ∈ range (shape kind).blocks, g ((shape kind).position b) := by
  have := ((position_perm kind).map g).sum_eq
  rw [List.map_map] at this
  simpa [Finset.sum, Finset.range, Multiset.range, Function.comp_def] using this.symm
theorem width_cons {i : ℕ} (h : i < (shape kind).levels) : width (shape kind) i = (shape kind).fans[i]! * width (shape kind) (i + 1) := by
  rw [width, fansFrom_cons kind i h, List.prod_cons, width]
theorem width_top : width (shape kind) (shape kind).levels = 1 := by rw [width, fansFrom_top, List.prod_nil]
end Refine.Yedoma.Proof.Sorting
