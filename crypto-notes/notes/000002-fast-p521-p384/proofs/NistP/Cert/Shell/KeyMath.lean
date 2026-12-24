import NistP.Cores.Key.Spec
import NistP.Protocol.KeyTableExec
import NistP.Cert.Shell.Wires
import Mathlib.Algebra.BigOperators.Intervals
/-! # Combs of signs: the entries that a number picks add up to it -/
namespace NistP.Shell
open Finset Isa

def sgn (b : Bool) : ℤ := if b then 1 else -1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> rfl

theorem signedSum_range (g : ℕ → ℤ) (n i : ℕ) :
    Sched.signedSum ((List.range n).map g) i = ∑ u ∈ range n, sgn (i.testBit u) * g u := by
  induction n generalizing g i with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Sched.signedSum, ih, sum_range_succ', add_comm]
    congr 1
    · exact sum_congr rfl fun u _ => by rw [Nat.testBit_succ]; rfl
    · rw [Nat.testBit_zero]; by_cases h : i % 2 = 1 <;> simp [sgn, h]

/-- The entry whose index has the bits that agree with the top one. -/
theorem entry_signs {cols first t row : ℕ} {bit : ℕ → Bool} (h : ∀ u < t, row.testBit u = (bit u == bit t)) :
    sgn (bit t) * (Api.comb cols first (t + 1)).entry row = ∑ u ∈ range (t + 1), sgn (bit u) * 2 ^ (cols * (first + u)) := by
  rw [Sched.Table.entry, Api.comb, Nat.add_sub_cancel, signedSum_range, sum_range_succ, mul_add, add_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun u hu => by
    rw [h u (mem_range.1 hu), ← mul_assoc]
    cases bit u <;> cases bit t <;> rfl

theorem sum_signs (h n : ℕ) : ∑ i ∈ range n, sgn (h.testBit i) * 2 ^ i = 2 * (h % 2 ^ n : ℕ) - (2 ^ n - 1) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (h / 2 ^ n) with e | e <;> simp [e, sgn] <;> ring

theorem sum_grid (f : ℕ → ℤ) (c n : ℕ) : ∑ j ∈ range c, ∑ u ∈ range n, f (c * u + j) = ∑ i ∈ range (c * n), f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ← ih, ← sum_add_distrib]; exact sum_congr rfl fun j _ => sum_range_succ _ _

/-- What column `j` takes from the table of the teeth `first .. first + t - 1`. -/
def toothSum (h cols first t j : ℕ) : ℤ := ∑ u ∈ range t, sgn (h.testBit (cols * (first + u) + j)) * 2 ^ (cols * (first + u))

theorem sum_columns {h cols s t : ℕ} (lt : h < 2 ^ (cols * (s + t))) :
    ∑ r ∈ range cols, 2 ^ (cols - 1 - r) * (toothSum h cols 0 s (cols - 1 - r) + toothSum h cols s t (cols - 1 - r)) =
      2 * h - (2 ^ (cols * (s + t)) - 1) := by
  rw [sum_range_reflect (fun j => 2 ^ j * (toothSum h cols 0 s j + toothSum h cols s t j)), ← Nat.mod_eq_of_lt lt, ← sum_signs,
    Nat.mod_eq_of_lt lt, ← sum_grid]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_range_add, toothSum, toothSum, mul_add, mul_sum, mul_sum]
  congr 1 <;> exact sum_congr rfl fun u _ => by simp only [zero_add, pow_add]; ring

theorem keySum_rows {A : Type} [AddCommGroup A] (cols flips : ℕ) (E : ℕ → A) : Cores.keySum cols flips E =
    ∑ r ∈ range cols, (sgn (!flips.testBit r) * 2 ^ (cols - 1 - r)) • (E (4 * r) + E (4 * r + 1) + E (4 * r + 2) + E (4 * r + 3)) := by
  have : ∀ n, ((List.range (4 * n)).map fun i => Cores.keyWeight cols flips i • E i).sum =
      ∑ r ∈ range n, (sgn (!flips.testBit r) * 2 ^ (cols - 1 - r)) • (E (4 * r) + E (4 * r + 1) + E (4 * r + 2) + E (4 * r + 3)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have w : ∀ k < 4, Cores.keyWeight cols flips (4 * n + k) = sgn (!flips.testBit n) * 2 ^ (cols - 1 - n) := fun k hk => by
        rw [Cores.keyWeight, show (4 * n + k) / 4 = n by omega]; cases flips.testBit n <;> rfl
      rw [sum_range_succ, ← ih, show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, smul_add]
      rw [show Cores.keyWeight cols flips (4 * n) = _ from w 0 (by omega), w 1 (by omega),
        show Cores.keyWeight cols flips (4 * n + 1 + 1) = _ from w 2 (by omega), show Cores.keyWeight cols flips (4 * n + 1 + 1 + 1) = _ from w 3 (by omega)]
      abel
  exact this cols

/-- The points that two numbers pick, turned by the flips, add up. -/
theorem keySum_picks {A : Type} [AddCommGroup A] {cols s t flips g h : ℕ} (P Q : A) (hg : g < 2 ^ (cols * (s + t)))
    (hh : h < 2 ^ (cols * (s + t))) :
    Cores.keySum cols flips (fun i => (sgn (!flips.testBit (i / 4)) *
      toothSum (if i % 4 < 2 then g else h) cols (if i % 2 = 0 then 0 else s) (if i % 2 = 0 then s else t) (cols - 1 - i / 4)) •
        if i % 4 < 2 then P else Q) =
      (2 * (g : ℤ) - (2 ^ (cols * (s + t)) - 1)) • P + (2 * (h : ℤ) - (2 ^ (cols * (s + t)) - 1)) • Q := by
  rw [keySum_rows, ← sum_columns hg, ← sum_columns hh, sum_smul, sum_smul, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have d : ∀ k < 4, (4 * r + k) / 4 = r ∧ (4 * r + k) % 4 = k ∧ (4 * r + k) % 2 = k % 2 := fun k _ => by omega
  have d0 : 4 * r / 4 = r ∧ 4 * r % 4 = 0 ∧ 4 * r % 2 = 0 := by omega
  simp only [d0, d 1, d 2, d 3, Nat.lt_add_one, Nat.reduceLT, Nat.reduceMod, ite_true, ite_false, Nat.one_ne_zero, Nat.ofNat_pos, lt_self_iff_false]
  have := sgn_mul_self (!flips.testBit r)
  generalize sgn (!flips.testBit r) = e at *
  simp only [smul_add, smul_smul, ← add_smul, add_assoc]
  have k : ∀ a b c : ℤ, e * a * (e * b + e * c) = a * (b + c) := fun a b c => by linear_combination (a * (b + c)) * this
  rw [k, k]

/-! ## Shifts as pieces -/

def asCat : Stmt → Stmt
  | .op .shr a (.c k) c => if k.toNat < 64 then .cat [⟨a, k.toNat, 64 - k.toNat⟩] else .op .shr a (.c k) c
  | .op .shl a (.c k) c => if k.toNat < 64 then .cat [⟨.c 0, 0, k.toNat⟩, ⟨a, 0, 64 - k.toNat⟩] else .op .shl a (.c k) c
  | s => s

theorem asCat_width (s : Stmt) : (asCat s).width = s.width := by
  unfold asCat; split <;> first | rfl | (split <;> rfl)

theorem sat_asCat {F σ} : ∀ {l : List Stmt} {i}, Sat F σ i l → Sat F σ i (l.map asCat)
  | [], _, _ => trivial
  | s :: l, i, h => by
    refine ⟨?_, asCat_width s ▸ sat_asCat h.2⟩
    have h := h.1
    unfold asCat
    split
    · rename_i a k c _
      split
      · rename_i hk
        refine BitVec.eq_of_toNat_eq ?_
        have lt := (a.eval σ).isLt
        rw [n_shr k.toNat h rfl hk]
        simp only [catEval, catNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.add_zero]
        have : (a.eval σ).toNat / 2 ^ k.toNat < 2 ^ (64 - k.toNat) :=
          Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, Nat.add_sub_cancel' hk.le]; exact lt)
        rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lt)]
      · exact h
    · rename_i a k c _
      split
      · rename_i hk
        refine BitVec.eq_of_toNat_eq ?_
        rw [n_shl k.toNat h rfl hk]
        simp only [catEval, catNat, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mul_zero, Nat.add_zero, Atom.eval]
        rw [show (18446744073709551616 : ℕ) = 2 ^ 64 from rfl, show (0 : W).toNat = 0 from rfl, Nat.zero_mod, Nat.zero_add, ← Nat.mul_mod_mul_left,
          ← Nat.pow_add, Nat.add_sub_cancel' hk.le, Nat.mod_mod, Nat.mul_comm]
      · exact h
    · exact h

/-! ## Arguments that are runs of nodes -/

def nodes (s n : ℕ) : List Atom := (List.range' s n).map .n

theorem word_nodes (σ : ℕ → W) {s n i : ℕ} (h : i < n) (r : List Atom) : word ((nodes s n ++ r).map (·.eval σ)) i = σ (s + i) := by
  simp [word, nodes, List.getD_eq_getElem?_getD, List.getElem?_append_left, h, Atom.eval]

theorem word_after (σ : ℕ → W) (l r : List Atom) {n : ℕ} (h : l.length = n) (i : ℕ) :
    word ((l ++ r).map (·.eval σ)) (n + i) = word (r.map (·.eval σ)) i := by
  subst h; simp [word, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem word_consts (σ : ℕ → W) (g : List W) {i : ℕ} (h : i < g.length) (r : List Atom) :
    word ((g.map Atom.c ++ r).map (·.eval σ)) i = word g i := by
  simp [word, List.getD_eq_getElem?_getD, List.getElem?_append_left, h, Atom.eval]

theorem length_nodes (s n : ℕ) : (nodes s n).length = n := by simp [nodes]

theorem sub_congr {x y : List W} {o o' k : ℕ} (h : ∀ j < k, word x (o + j) = word y (o' + j)) : sub x o k = sub y o' k :=
  seg_congr h

end NistP.Shell
