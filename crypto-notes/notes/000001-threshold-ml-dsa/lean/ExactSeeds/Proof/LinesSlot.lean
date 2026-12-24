import ExactSeeds.Proof.LinesFold
import ExactSeeds.Statement.Circuits
import Common.Tools.Mean
/-! # The wires of a slot, and the gate -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Lines
open Finset hiding fold

theorem fold_lt {T : ℕ} (h : T / 2 ^ 10 ≤ 19) : fold 10 3 T < 1088 := by unfold fold; omega
theorem fold_castP (T : ℕ) : (fold 10 3 T : Fp) = T + 3 := by
  simpa using fold_cast (n := 10) (m := 1021) (δ := 3) (by norm_num) T
theorem cast_val_one_add (a : Bit) : ((1 + a).val : ℤ) = 1 - a.val := by revert a; decide
/-- The number of a payload is the number that it names, plus its borrow. -/
theorem payNumber_eq (x : ℕ → Bit) : (payNumber x : ℤ) = spot x + (x 9).val := by
  have e : num 9 (fun i => if i < 9 then x i else 1 + x 10) = num 9 x := num_congr fun i hi => if_pos hi
  rw [payNumber, num_succ, e, if_neg (by norm_num), spot]
  push_cast
  rw [cast_val_one_add]; ring
theorem slotMask : SlotMask := by
  refine ⟨fun T => fold_lt, fun T₀ ζ x a => ⟨fun h0 hs => ?_, fun h0 hs h9 => ?_⟩⟩
  · have e : (payNumber x : ℤ) + (1 + x 9).val = a + 513 := by rw [payNumber_eq, cast_val_one_add, hs]; ring
    have e' := congrArg (Int.cast : ℤ → Fp) e
    rw [fold_castP]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at e'
    simp only [Nat.cast_add]
    linear_combination h0 + e'
  · have e : (payNumber x : ℤ) = a + 511 := by rw [payNumber_eq, hs, h9]; simp
    have e' := congrArg (Int.cast : ℤ → Fp) e
    rw [fold_castP]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at e'
    simp only [Nat.cast_add]
    linear_combination h0 + e'

theorem hot_bit {b k : ℕ} (n : ℕ) (hk : k < 2 ^ b) : hot b (bit n) k = if n % 2 ^ b = k then 1 else 0 := by
  apply bit_ext
  have e : (if n % 2 ^ b = k then (1 : Bit) else 0) = 1 ↔ n % 2 ^ b = k := by split_ifs with h <;> simp [h]
  simp only [e, hot, prod_eq_one, same_eq_one, mem_range]
  refine ⟨fun h => ?_, fun h i hi => by rw [← h, bit_mod_of_lt _ hi]⟩
  rw [← num_bit, num_congr h, num_bit, Nat.mod_eq_of_lt hk]
theorem tableA_bit {n h : ℕ} (ν : Bit) (hn : n < 1088) (hh : h < 34) :
    tableA ν (bit n) h = ν * if n / 32 = h then 1 else 0 := by
  have key : ∀ H < 34, ∀ h < 34, ∀ ν : Bit, tableA ν (bit (32 * H)) h = ν * if H = h then 1 else 0 := by decide +kernel
  have e (i : ℕ) : bit n (5 + i) = bit (32 * (n / 32)) (5 + i) := by
    rw [← bit_div, ← bit_div]; congr 1; omega
  rw [← key _ (by omega) h hh]
  simp only [tableA, e, show bit n 10 = _ from e 5, show bit n 5 = _ from e 0]
theorem tables : Tables := fun n ν hn => ⟨fun _ hl => hot_bit n hl, fun _ hh => tableA_bit ν hn hh⟩

theorem mark_eq {n : ℕ} (ν lam : Bit) (v : Fp) (hn : n < 1088) :
    mark lam (tableA ν (bit n)) (tableB (bit n)) v = lam + ν * if Table (n + v) then 1 else 0 := by
  have e : (32 : Fp) * (n / 32 : ℕ) + (n % 32 : ℕ) = n := by exact_mod_cast congrArg Nat.cast (Nat.div_add_mod n 32)
  refine congrArg (lam + ·) ?_
  rw [sum_eq_single_of_mem (n / 32) (mem_range.2 (by omega)), sum_eq_single_of_mem (n % 32) (mem_range.2 (by omega)),
    tableA_bit ν hn (by omega), (tables n ν hn).1 _ (by omega), if_pos rfl, if_pos rfl, e, mul_one, mul_one]
  · intro l hl hne
    rw [(tables n ν hn).1 l (mem_range.1 hl), if_neg (Ne.symm hne), mul_zero, zero_mul]
  · intro h hh hne
    refine sum_eq_zero fun l _ => ?_
    rw [tableA_bit ν hn (mem_range.1 hh), if_neg (Ne.symm hne), mul_zero, zero_mul, zero_mul]
theorem table_nat_iff (x : ℕ) (v : Fp) : Table (x + v) ↔ (x + (v + 196).val) % 1021 < 393 := by
  rw [Table, ← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, add_assoc]
theorem table_rows (v : Fp) :
    #{h ∈ range 34 | ∃ l < 32, ¬ (Table (32 * (h : ℕ) + (l : ℕ) + v) ↔ Table (32 * (h : ℕ) + v))} ≤ 3 := by
  have hc : (v + 196).val < 1021 := ZMod.val_lt _
  refine (card_le_card (t := {(1021 - (v + 196).val) % 1021 / 32, (1414 - (v + 196).val) % 1021 / 32,
    (min ((1021 - (v + 196).val) % 1021) ((1414 - (v + 196).val) % 1021) + 1021) / 32}) fun h hh => ?_).trans card_le_three
  obtain ⟨h34, l, hl, hne⟩ := mem_filter.1 hh
  have e1 := table_nat_iff (32 * h + l) v
  have e2 := table_nat_iff (32 * h) v
  push_cast at e1 e2
  rw [e1, e2] at hne
  rw [mem_range] at h34
  simp only [mem_insert, mem_singleton]
  generalize (v + 196).val = c at *
  have k1 : (32 * h + c) / 1021 = 0 ∨ (32 * h + c) / 1021 = 1 ∨ (32 * h + c) / 1021 = 2 := by omega
  have k2 : (32 * h + l + c) / 1021 = 0 ∨ (32 * h + l + c) / 1021 = 1 ∨ (32 * h + l + c) / 1021 = 2 := by omega
  have k3 : (1021 - c) / 1021 = 0 ∨ (1021 - c) / 1021 = 1 := by omega
  have k4 : (1414 - c) / 1021 = 0 ∨ (1414 - c) / 1021 = 1 := by omega
  rcases k1 with k1 | k1 | k1 <;> rcases k2 with k2 | k2 | k2 <;> rcases k3 with k3 | k3 <;> rcases k4 with k4 | k4 <;> omega
theorem markForm : MarkForm := by
  refine ⟨fun n ν lam v hn => mark_eq ν lam v hn, fun n ν lam k a e ζ δ hn hl hν ha => ?_, table_rows⟩
  rw [mark_eq ν lam _ hn]
  by_cases live : k = .live
  · have l0 : lam = 0 := (bit_cases lam).resolve_right fun h => by rw [hl.1 h] at live; cases live
    have e' : (n : Fp) + (ζ + e + δ) = ((a + e : ℤ) : Fp) + δ := by rw [ha live]; push_cast; ring
    rw [l0, hν.2 live, e']
    simp only [Refused, leakAt, live, if_true]
    split_ifs with t <;> simp [-Int.cast_add, t]
  · have n0 : ν = 0 := (bit_cases ν).resolve_right fun h => live (hν.1 h)
    rw [n0, zero_mul, add_zero, hl]
    simp [Refused, leakAt, live]

/-- Uniform bits give a uniform number. -/
theorem unif_num (b : ℕ) : (unif (Fin b → Bit)).map (fun y => num b fun i => if h : i < b then y ⟨i, h⟩ else 0) =
    (unif (Fin (2 ^ b))).map Fin.val := by
  let f (y : Fin b → Bit) : Fin (2 ^ b) := ⟨num b fun i => if h : i < b then y ⟨i, h⟩ else 0, num_lt _ _⟩
  have inj : Function.Injective f := fun y y' h => funext fun i => by
    have := congrFun (congrArg bit (congrArg Fin.val h)) i
    simpa [f, bit_num, below] using this
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by simp⟩
  rw [← unif_map_equiv (Equiv.ofBijective f bij), PMF.map_comp]
  rfl
theorem gateSum : GateSum := by
  intro f b N x hN
  refine ⟨fun point => ?_, ?_, unif_map_sub _, unif_num b⟩
  · simp only [Fintype.sum_option, sum_sub_distrib]
    push_cast
    constructor <;> ring
  · have : ∑ d, num b (x d) ≤ f * (2 ^ b - 1) := by
      simpa using sum_le_card_nsmul univ (fun d => num b (x d)) (2 ^ b - 1) fun d _ => Nat.le_sub_one_of_lt (num_lt _ _)
    rw [add_mul]; omega
end ExactSeeds.Proof
