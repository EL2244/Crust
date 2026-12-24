import NistP.SmallBase.Math.Tabled
import NistP.SmallBase.Math.Shapes
/-! # The digits of windows, as integers -/
namespace NistP.SmallBase
open Finset

/-- The sum of ±2^v over v < τ, with the bits of u from place p on as signs -/
def oddAt (τ u p : ℕ) : ℤ := 2 * (u / 2 ^ p % 2 ^ τ : ℕ) - (2 ^ τ - 1)

theorem oddAt_add (a b u p : ℕ) : oddAt (a + b) u p = oddAt a u p + 2 ^ a * oddAt b u (p + a) := by
  simp only [oddAt, pow_add, Nat.mod_mul, Nat.div_div_eq_div_mul]; push_cast; ring
theorem oddAt_run (τ u p : ℕ) : ∀ c, ∑ j ∈ range c, 2 ^ (τ * j) * oddAt τ u (p + τ * j) = oddAt (τ * c) u p
  | 0 => by simp [oddAt, Nat.mod_one]
  | c + 1 => by rw [sum_range_succ, oddAt_run τ u p c, mul_add_one, oddAt_add]
theorem oddAt_odd {τ : ℕ} (h : 1 ≤ τ) (u p) : oddAt τ u p % 2 = 1 := by
  obtain ⟨τ, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [oddAt, pow_succ (2 : ℤ)]; omega
theorem oddAt_lt (τ u p : ℕ) : |oddAt τ u p| < 2 ^ τ := by
  have : ((u / 2 ^ p % 2 ^ τ : ℕ) : ℤ) < 2 ^ τ := by exact_mod_cast Nat.mod_lt _ (Nat.two_pow_pos τ)
  rw [oddAt, abs_lt]; omega

/-- The digits at the places g·m, for m < k -/
def lowest (τ g k u : ℕ) : ℤ := ∑ m ∈ range k, 2 ^ (g * m) * oddAt τ u (g * m)
theorem lowest_succ (τ g k u : ℕ) : lowest τ g (k + 1) u = oddAt τ u 0 + 2 ^ g * lowest τ g k (u / 2 ^ g) := by
  simp only [lowest, sum_range_succ', mul_sum, oddAt, Nat.div_div_eq_div_mul, mul_add_one, pow_add, mul_comm (2 ^ g)]
  rw [add_comm]; congr 1
  · simp
  · exact sum_congr rfl fun _ _ => by ring

/-- Taking these digits off changes their signs. -/
theorem lowest_flip {τ g : ℕ} (h : τ ≤ g) : ∀ k u : ℕ, ∃ u' : ℕ, (u' : ℤ) = u - lowest τ g k u ∧ lowest τ g k u' = -lowest τ g k u
  | 0, u => ⟨u, by simp [lowest]⟩
  | k + 1, u => by
    obtain ⟨v, e, f⟩ := lowest_flip h k (u / 2 ^ g)
    obtain ⟨H, rfl⟩ := Nat.exists_eq_add_of_le h
    have d := Nat.mod_lt u (Nat.two_pow_pos τ)
    have l := Nat.mod_lt (u / 2 ^ τ) (Nat.two_pow_pos H)
    have s : (u : ℤ) = (u % 2 ^ τ : ℕ) + 2 ^ τ * (u / 2 ^ τ % 2 ^ H : ℕ) + 2 ^ (τ + H) * (u / 2 ^ (τ + H) : ℕ) := by
      have := Nat.mod_add_div u (2 ^ (τ + H)); rw [pow_add, Nat.mod_mul, ← pow_add] at this; exact_mod_cast this.symm
    obtain ⟨c, hc⟩ : ∃ c, c + u % 2 ^ τ + 1 = 2 ^ τ := ⟨2 ^ τ - 1 - u % 2 ^ τ, by omega⟩
    have hc' : (c : ℤ) + (u % 2 ^ τ : ℕ) + 1 = 2 ^ τ := by exact_mod_cast hc
    have q : (c + 2 ^ τ * (u / 2 ^ τ % 2 ^ H + 2 ^ H * v)) / 2 ^ (τ + H) = v := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos τ), Nat.div_eq_of_lt (by omega : c < _), zero_add,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos H), Nat.div_eq_of_lt l, zero_add]
    refine ⟨c + 2 ^ τ * (u / 2 ^ τ % 2 ^ H + 2 ^ H * v), ?_, ?_⟩ <;> simp only [lowest_succ, oddAt, pow_zero, Nat.div_one, q, f]
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, e, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]; linear_combination hc' - s
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : c < _)]; linear_combination 2 * hc'

/-- R ← W·R + T, from the column top down -/
def down (W : ℤ) (T : ℕ → ℤ) (top : ℕ) : ℕ → ℤ
  | 0 => T top
  | k + 1 => W * down W T top k + T (top - (k + 1))
theorem down_eq (W T top) : ∀ k ≤ top, down W T top k = ∑ i ∈ range (k + 1), W ^ i * T (top - k + i)
  | 0, _ => by simp [down]
  | k + 1, h => by
    rw [down, down_eq W T top k (by omega), sum_range_succ' _ (k + 1), mul_sum, pow_zero, one_mul, add_zero]
    exact congrArg (· + _) (sum_congr rfl fun i _ => by rw [show top - (k + 1) + (i + 1) = top - k + i by omega]; ring)

/-- One table of τ neighbouring teeth -/
def near (τ : ℕ) : Shape := ⟨1, τ, 1, 0, 0⟩

namespace Chain
variable (h : Chain) (C : Curve)

/-- Twice the number of the entry of table m for column j, plus 1 if it is negated -/
def digit (bits u m j : ℕ) : ℕ := (near h.teeth).mark (u / 2 ^ h.place bits m j) 0 0
/-- What look_up reads, table by table -/
def rows (t : List (List (C.F × C.F))) (u : ℕ) : List (C.F × C.F) :=
  (List.range (h.tables * h.columns C.bits)).map fun i => (ops C).entry (t.getD (i / h.columns C.bits) []) (h.digit C.bits u (i / h.columns C.bits) (i % h.columns C.bits))
def offset : ℕ := (2 ^ (h.tables * h.teeth * h.columns C.bits) - C.n) / 2
def part (u m j : ℕ) : ℤ := 2 ^ (h.gap C.bits * m) * oddAt h.teeth u (h.place C.bits m j)
def column (u j : ℕ) : ℤ := ∑ m ∈ range h.tables, h.part C u m j
/-- The k, up to its sign, at which adding the last column is a doubling -/
def bad : ℕ := (-h.column C (h.offset C + C.n) 0 % C.n).toNat
def Fails (k : ℕ) : Prop := (C.n : ℤ) ∣ 2 * k - 2 * h.column C (k + h.offset C) 0

def Room : Prop := (h.tables = 1 ∨ h.tables = 2 ∨ h.tables = 4) ∧ (h.parts → h.tables = 2) ∧ (h.selected → h.tables = 4) ∧ 3 ≤ h.columns C.bits ∧ 4 ≤ h.teeth ∧
  SmallBase.Room C (near h.teeth) ∧ C.n < 2 ^ (h.tables * h.teeth * h.columns C.bits) ∧ 64 * 2 ^ (h.gap C.bits * (h.tables - 1) + h.teeth) < C.n ∧
  (h.selected → h.Fails C (h.bad C) ∧ h.Fails C (C.n - h.bad C) ∧ (C.n : ℤ) ∣ h.column C (h.offset C) 0 - h.bad C)
instance : Decidable (h.Room C) := by unfold Room Fails; infer_instance

theorem all_room : ∀ h ∈ all, h.Room P384 ∧ h.Room P521 := by decide +kernel

variable {h C} (r : h.Room C)
include r

theorem Room.entry {F P t} (ht : h.Tabled F P t) {m} (hm : m < h.tables) (u j : ℕ) :
    h.digit C.bits u m j / 2 < (t.getD m []).length ∧ Over F (h.part C u m j • P) ((ops C).entry (t.getD m []) (h.digit C.bits u m j)) := by
  have ro := r.2.2.2.2.2.1
  have f1 : (near h.teeth).first (0 + 1) = h.teeth := by simp [near, Shape.first]
  have f0 : (near h.teeth).first 0 = 0 := by simp [near, Shape.first]
  have s : Scaled F (near h.teeth) (2 ^ (h.gap C.bits * m) • P) [t.getD m []] := fun i hi => by
    obtain rfl : i = 0 := by simpa [near] using hi
    have := ht m hm
    unfold Chain.entry at this
    simpa [f1, f0, near, Shape.tooth, Shape.first, smul_smul, pow_add, mul_comm] using this
  refine ⟨(ht m hm).1 ▸ by simpa [f1, f0, digit] using ro.mark_lt (u / 2 ^ h.place C.bits m j) 0 0, ?_⟩
  have e : (near h.teeth).part (2 ^ (h.gap C.bits * m) • P) (u / 2 ^ h.place C.bits m j) 0 0 = h.part C u m j • P := by
    rw [Shape.part, Shape.point_apply, Shape.val_apply, sum_congr rfl (g := fun i => sg ((u / 2 ^ h.place C.bits m j).testBit i) * 2 ^ i) fun v hv => by
      simp [Shape.seg, near, Shape.tooth, Shape.first, show v < h.teeth from mem_range.1 hv], show (near h.teeth).teeth = h.teeth from rfl, sum_sg, part, mul_comm, mul_smul, ← natCast_zsmul]
    simp only [oddAt]; push_cast; module
  exact e ▸ s.entry ro (m := 0) (by simp [near]) _ 0

theorem Room.rows {F P t} (ht : h.Tabled F P t) (u : ℕ) :
    Holds F (fun i => h.part C u (i / h.columns C.bits) (i % h.columns C.bits) • P) (h.tables * h.columns C.bits) (h.rows C t u) :=
  ⟨by simp [Chain.rows], fun i hi => by
    simpa [Chain.rows] using (r.entry ht (Nat.div_lt_of_lt_mul (by simpa [Chain.rows, mul_comm] using hi)) u _).2⟩

/-- Parts are odd for the first table, and even, but an odd number times a power of two, for the others. -/
theorem Room.part (u j) {m} (hm : m < h.tables) : (-C.n < 64 * h.part C u m j ∧ 64 * h.part C u m j < C.n) ∧ (h.part C u m j % 2 = if m = 0 then 1 else 0) := by
  obtain ⟨-, -, -, c, τ, -, -, b, -⟩ := r
  have g : 0 < h.gap C.bits := by unfold gap; split <;> positivity
  constructor
  · have : |h.part C u m j| ≤ 2 ^ (h.gap C.bits * (h.tables - 1) + h.teeth) := by
      rw [Chain.part, abs_mul, abs_of_pos (by positivity), pow_add]
      exact mul_le_mul (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega))) (oddAt_lt ..).le (abs_nonneg _) (by positivity)
    have b' : (64 * 2 ^ (h.gap C.bits * (h.tables - 1) + h.teeth) : ℤ) < C.n := by exact_mod_cast b
    rw [abs_le] at this; omega
  · split <;> rename_i z
    · simpa [Chain.part, z] using oddAt_odd (by omega) ..
    · exact Int.emod_eq_zero_of_dvd ((dvd_pow_self 2 (by positivity)).mul_right _)

theorem Room.column (u j) : (-C.n < 16 * h.column C u j ∧ 16 * h.column C u j < C.n) ∧ h.column C u j % 2 = 1 := by
  have p (m) := r.part u j (m := m)
  rcases r.1 with e | e | e <;> simp only [Chain.column, e, sum_range_succ, sum_range_zero] at p ⊢ <;> have := p 0 (by decide)
  · simp at this; omega
  · have := p 1 (by decide); simp at *; omega
  · have := p 1 (by decide); have := p 2 (by decide); have := p 3 (by decide); simp at *; omega

/-- All columns together give 2k − n. -/
theorem Room.total {k : ℕ} (hk : k < C.n) : ∑ j ∈ range (h.columns C.bits), (2 ^ h.width) ^ j * h.column C (k + h.offset C) j = 2 * k - C.n := by
  have odd : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left (by have := C.three_lt_n; omega)
  have n := r.2.2.2.2.2.2.1
  have all : oddAt (h.tables * h.teeth * h.columns C.bits) (k + h.offset C) 0 = 2 * k - C.n := by
    have ev : 2 ∣ 2 ^ (h.tables * h.teeth * h.columns C.bits) := dvd_pow_self _ fun z => by rw [z] at n; have := C.three_lt_n; omega
    rw [oddAt, pow_zero, Nat.div_one, offset, show (2 : ℤ) ^ _ = ((2 ^ (h.tables * h.teeth * h.columns C.bits) : ℕ) : ℤ) by push_cast; rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [← all]
  generalize k + h.offset C = u
  rcases r.1 with e | e | e <;> simp only [Chain.column, Chain.part, place, gap, width, e, sum_range_succ, sum_range_zero, ← pow_mul, reduceIte, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff]
  · rw [one_mul, ← oddAt_run]; simp
  · rw [← oddAt_run]; exact sum_congr rfl fun j _ => by rw [two_mul h.teeth, oddAt_add]; simp [add_comm]
  · have four (g : ℕ) : oddAt (g * 4) u 0 = ∑ m ∈ range 4, 2 ^ (g * m) * oddAt g u (g * m) := by simpa using (oddAt_run g u 0 4).symm
    rw [show 4 * h.teeth * h.columns C.bits = h.teeth * h.columns C.bits * 4 by ring, four]
    simp only [sum_range_succ, sum_range_zero, ← oddAt_run h.teeth, mul_sum, ← sum_add_distrib, zero_add]
    exact sum_congr rfl fun j _ => by ring

/-- The last addition is a doubling exactly for k = ±bad. -/
theorem Room.fails (s : h.selected) {k : ℕ} (h0 : 0 < k) (hk : k < C.n) : h.Fails C k ↔ (k : C.S) ^ 2 = (h.bad C : C.S) ^ 2 := by
  obtain ⟨a, b, c⟩ := r.2.2.2.2.2.2.2.2 s
  have n0 : (0 : ℤ) < C.n := by exact_mod_cast C.n_prime.pos
  have lt : h.bad C < C.n := by have := Int.emod_lt_of_pos (-h.column C (h.offset C + C.n) 0) n0; unfold bad; omega
  have low (u) : h.column C u 0 = lowest h.teeth (h.gap C.bits) 4 u := by simp [Chain.column, Chain.part, place, lowest, r.2.2.1 s]
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · intro f
    obtain ⟨u, e, g⟩ := lowest_flip (show h.teeth ≤ h.gap C.bits by rw [gap, if_pos (r.2.2.1 s)]; exact Nat.le_mul_of_pos_right _ (by have := r.2.2.2.1; omega)) 4 (k + h.offset C)
    simp only [← low] at e g
    have t := r.column (k + h.offset C) 0
    have odd : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left (by have := C.three_lt_n; omega)
    have : (C.n : ℤ) ∣ 2 * k - C.n - 2 * h.column C (k + h.offset C) 0 := by have := dvd_sub f (dvd_refl _); convert this using 1; ring
    have : u = h.offset C + C.n ∨ u = h.offset C := by
      by_contra z
      exact not_dvd_two (by rw [abs_lt]; omega) (by omega) (by omega) (by omega) this
    have cast (x : ℤ) (d : (C.n : ℤ) ∣ x) : (x : C.S) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 d
    rcases this with rfl | rfl
    · have : (C.n : ℤ) ∣ k - h.bad C := by
        rw [bad, Int.toNat_of_nonneg (Int.emod_nonneg _ n0.ne'), Int.emod_def, show (k : ℤ) = C.n - h.column C (h.offset C + C.n) 0 by omega]; exact ⟨1 + -h.column C (h.offset C + C.n) 0 / C.n, by ring⟩
      exact .inl (sub_eq_zero.1 (by simpa using cast _ this))
    · have := cast _ c
      rw [show h.column C (h.offset C) 0 = -k by omega] at this
      exact .inr (by push_cast at this; linear_combination -this)
  · rintro (e | e)
    · have := (ZMod.natCast_eq_natCast_iff' ..).1 e
      rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt lt] at this
      rwa [this]
    · have : ((k + h.bad C : ℕ) : C.S) = 0 := by rw [Nat.cast_add, e, neg_add_cancel]
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega) ((ZMod.natCast_eq_zero_iff ..).1 this) (by omega)
      rwa [show k = C.n - h.bad C by omega]

end Chain
end NistP.SmallBase
