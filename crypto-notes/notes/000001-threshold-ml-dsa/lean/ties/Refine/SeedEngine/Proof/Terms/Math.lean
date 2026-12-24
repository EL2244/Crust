import Refine.SeedEngine.Statement.Terms
import Refine.SeedEngine.Proof.Small
import Refine.SeedEngine.Proof.Wire
/-! # The field E inside K, and planes of words -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine.Proof Finset
variable {m n c : ℕ}

@[simp] theorem bitK_false : bitK false = 0 := by simp [bitK]
@[simp] theorem bitK_true : bitK true = 1 := by simp [bitK]
theorem bitK_xor (a b : Bool) : bitK (a ^^ b) = bitK a + bitK b := castK_xor a b
theorem bitK_and (a b : Bool) : bitK (a && b) = bitK a * bitK b := by cases a <;> simp
theorem bitK_inj {a b : Bool} (h : bitK a = bitK b) : a = b := by cases a <;> cases b <;> simp_all
theorem negK (y : K) : -y = y := CharTwo.neg_eq y

/-! ## The field E inside K -/
/-- y lies in E. -/
def Lies (m : ℕ) (y : K) : Prop := ∃ a < 2 ^ m, inE m a = y
theorem Lies.zero : Lies m 0 := ⟨0, by positivity, digits_zero _⟩
theorem Lies.one (h : Degree m) : Lies m 1 := ⟨1, Nat.one_lt_two_pow (by have := h.bounds; omega), digits_one _⟩
theorem Lies.add {x y} (hx : Lies m x) (hy : Lies m y) : Lies m (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a ^^^ b, Nat.xor_lt_two_pow ha hb, digits_xor _ a b⟩
theorem Lies.mul (h : Degree m) {x y} (hx : Lies m x) (hy : Lies m y) : Lies m (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨_, Rings.mulE_lt h ha b, Rings.inE_mulE h a b⟩
theorem Lies.bit (h : Degree m) (b : Bool) : Lies m (bitK b) := by cases b; exacts [by simpa using .zero, by simpa using .one h]
theorem Lies.zeta (h : Degree m) : Lies m (zeta m) :=
  ⟨2, by have := h.bounds; calc 2 < 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) this.1, Rings.digits_two _⟩
theorem Lies.pow (h : Degree m) {x} (hx : Lies m x) (k : ℕ) : Lies m (x ^ k) := by
  induction k with
  | zero => simpa using .one h
  | succ k ih => rw [pow_succ]; exact ih.mul h hx
theorem Lies.sum {ι : Type} {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, Lies m (f i)) : Lies m (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Lies.add) .zero h
theorem IsE.lies {a : U8} {x} (h : IsE m a x) : Lies m x := ⟨_, h.1, h.2⟩
theorem pr_inE (h : Degree m) {a} (ha : a < 2 ^ m) : pr m (inE m a) = a.testBit 0 := by rw [pr, coords_inE h ha]
theorem pr_add (h : Degree m) {x y} (hx : Lies m x) (hy : Lies m y) : pr m (x + y) = (pr m x ^^ pr m y) := by
  obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
  rw [← Rings.inE_xor, pr_inE h ha, pr_inE h hb, pr_inE h (Nat.xor_lt_two_pow ha hb), Nat.testBit_xor]
theorem pr_zero (h : Degree m) : pr m 0 = false := by
  have := pr_inE h (a := 0) (by positivity); rwa [inE, digits_zero, Nat.zero_testBit] at this
theorem pr_bit (h : Degree m) (b : Bool) : pr m (bitK b) = b := by
  cases b
  · simpa using pr_zero h
  · have := pr_inE h (a := 1) (Nat.one_lt_two_pow (by have := h.bounds; omega)); rwa [inE, digits_one] at this
theorem pr_mul_bit (h : Degree m) (b : Bool) (y : K) : pr m (bitK b * y) = (b && pr m y) := by
  cases b <;> simp [pr_zero h]
theorem pr_sum (h : Degree m) {ι : Type} {s : Finset ι} {f : ι → K} (hf : ∀ i ∈ s, Lies m (f i)) :
    bitK (pr m (∑ i ∈ s, f i)) = ∑ i ∈ s, bitK (pr m (f i)) := by
  induction s using Finset.cons_induction with
  | empty => simp [pr_zero h]
  | cons a s ha ih =>
    rw [sum_cons, sum_cons, pr_add h (hf _ (mem_cons_self ..)) (.sum fun i hi => hf i (mem_cons_of_mem hi)), bitK_xor,
      ih fun i hi => hf i (mem_cons_of_mem hi)]

/-! ## Planes of words -/
/-- The point in lane i of n planes with w words each. -/
def pt (m n w : ℕ) (l : List U64) (i : ℕ) : K := ∑ e ∈ range n, bitK (bit l (64 * (e * w) + i)) * zeta m ^ e
theorem pt_lies (h : Degree m) (w l i) : Lies m (pt m n w l i) := .sum fun e _ => (Lies.bit h _).mul h ((Lies.zeta h).pow h e)
theorem pt_one (w l i) : pt m 1 w l i = bitK (bit l i) := by simp [pt]
theorem bit_high {l : List U64} {i : ℕ} (h : 64 * l.length ≤ i) : bit l i = false :=
  Nat.testBit_lt_two_pow ((wide_lt l).trans_le (Nat.pow_le_pow_right (by norm_num) h))
theorem bit_zeros (k i : ℕ) : bit (List.replicate k 0#u64) i = false := by
  rw [bit_eq]
  by_cases h : i / 64 < k <;> simp [h]
theorem _root_.Refine.SeedEngine.Batch.Planes.eq {l x} (h : Planes m n c l x) : x = (List.range c).map (pt m n ((c + 63) / 64) l) := h.2.2
theorem _root_.Refine.SeedEngine.Batch.Planes.length {l x} (h : Planes m n c l x) : x.length = c := by rw [h.eq]; simp
/-- One plane has no bit from lane c on. -/
theorem _root_.Refine.SeedEngine.Batch.Planes.high {l x} (h : Planes m 1 c l x) {i} (hi : c ≤ i) : bit l i = false := by
  by_cases b : i < 64 * ((c + 63) / 64)
  · simpa using h.2.1 0 (by omega) i hi b
  · exact bit_high (by rw [h.1]; omega)
theorem zip_range {R : Type} (g : R → R → R) (a b : ℕ → R) :
    List.zipWith g ((List.range c).map a) ((List.range c).map b) = (List.range c).map fun i => g (a i) (b i) := by
  simp [List.zipWith_map, List.zipWith_self]
theorem planes_zero : Planes m n c (List.replicate (n * ((c + 63) / 64)) 0#u64) (List.replicate c 0) := by
  refine ⟨by simp, fun _ _ _ _ _ => bit_zeros .., ?_⟩
  simp [bit_zeros, List.map_const']
theorem planes_xor {a b r x y} (ha : Planes m n c a x) (hb : Planes m n c b y) (hl : r.length = a.length)
    (h : ∀ i, bit r i = (bit a i ^^ bit b i)) : Planes m n c r (List.zipWith (· + ·) x y) := by
  refine ⟨hl.trans ha.1, fun e he i h1 h2 => by rw [h, ha.2.1 e he i h1 h2, hb.2.1 e he i h1 h2]; rfl, ?_⟩
  rw [ha.eq, hb.eq, zip_range]
  refine List.map_congr_left fun i _ => ?_
  simp only [pt, h, bitK_xor, add_mul, sum_add_distrib]
/-- Bits f on the lanes, added to the first plane. -/
theorem planes_first {a r x} {f : ℕ → Bool} (ha : Planes m n c a x) (hn : 1 ≤ n) (hf : ∀ i, c ≤ i → f i = false) (hl : r.length = a.length)
    (h : ∀ i, bit r i = (bit a i ^^ f i)) : Planes m n c r (List.zipWith (· + ·) x ((List.range c).map fun i => bitK (f i))) := by
  have far : ∀ e i, e ≠ 0 → f (64 * (e * ((c + 63) / 64)) + i) = false := fun e i he => hf _ (by
    have : (c + 63) / 64 ≤ e * ((c + 63) / 64) := Nat.le_mul_of_pos_left _ (by omega)
    omega)
  refine ⟨hl.trans ha.1, fun e he i h1 h2 => by rw [h, ha.2.1 e he i h1 h2, hf _ (by omega)]; rfl, ?_⟩
  rw [ha.eq, zip_range]
  refine List.map_congr_left fun i _ => ?_
  simp only [pt, h, bitK_xor, add_mul, sum_add_distrib]
  congr 1
  rw [sum_eq_single 0 (fun e _ he => by rw [far e i he]; simp) (fun hh => absurd (mem_range.2 hn) hh)]
  simp
theorem planes_flip {a b r x y} (ha : Planes m n c a x) (hb : Planes m 1 c b y) (hn : 1 ≤ n) (hl : r.length = a.length)
    (h : ∀ i, bit r i = (bit a i ^^ bit b i)) : Planes m n c r (List.zipWith (· + ·) x y) := by
  have := planes_first ha hn (fun i hi => hb.high hi) hl h
  rwa [hb.eq, show pt m 1 _ b = fun i => bitK (bit b i) from funext (pt_one _ _)]
theorem planes_not {a r x} (ha : Planes m n c a x) (hn : 1 ≤ n) (hl : r.length = a.length)
    (h : ∀ i, bit r i = (bit a i ^^ decide (i < c))) : Planes m n c r (List.zipWith (· + ·) x (List.replicate c 1)) := by
  have := planes_first ha hn (fun i hi => by simpa using hi) hl h
  rwa [List.map_congr_left (g := fun _ => 1) (fun i hi => by simp [List.mem_range.1 hi]), List.map_const', List.length_range] at this
theorem planes_and {a b r x y} (ha : Planes m n c a x) (hb : Planes m 1 c b y) (hl : r.length = a.length)
    (h : ∀ e < n, ∀ i < 64 * ((c + 63) / 64), bit r (64 * (e * ((c + 63) / 64)) + i) = (bit a (64 * (e * ((c + 63) / 64)) + i) && bit b i)) :
    Planes m n c r (List.zipWith (· * ·) x y) := by
  refine ⟨hl.trans ha.1, fun e he i h1 h2 => by rw [h e he i h2, ha.2.1 e he i h1 h2]; rfl, ?_⟩
  rw [ha.eq, hb.eq, zip_range]
  refine List.map_congr_left fun i hi => ?_
  rw [pt_one, pt, sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [h e (mem_range.1 he) i (by have := List.mem_range.1 hi; omega), bitK_and]; ring

end Refine.SeedEngine.Batch.Proof
