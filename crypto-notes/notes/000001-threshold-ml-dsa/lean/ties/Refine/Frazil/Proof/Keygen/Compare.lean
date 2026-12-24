import Refine.Frazil.Proof.Keygen.Base
/-! # The trees compare -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Classical
open Refine.SeedEngine.Large (P Fp)
open _root_.MoulinTables (testBit)

/-- The digit with number i, at 2^s values a digit. -/
def digit (s x i : ℕ) : ℕ := x / 2 ^ (s * i) % 2 ^ s
def truth (p : Prop) : Fp := if p then 1 else 0
/-- Node i compares the digits i, and only the lowest node may lack its test of equality. -/
def Compared (s x y : ℕ) (v : List Node) : Prop := x < 2 ^ (s * v.length) ∧ y < 2 ^ (s * v.length) ∧ ∀ i < v.length,
  v[i]!.1 = truth (digit s x i < digit s y i) ∧ (0 < i → v[i]!.2 = truth (digit s x i = digit s y i))

theorem digit_lt (s x i : ℕ) : digit s x i < 2 ^ s := Nat.mod_lt _ (by positivity)
theorem digit_double (s x i : ℕ) : digit (2 * s) x i = digit s x (2 * i) + 2 ^ s * digit s x (2 * i + 1) := by
  unfold digit
  rw [show 2 * s * i = s * (2 * i) by ring, show s * (2 * i + 1) = s * (2 * i) + s by ring, pow_add, ← Nat.div_div_eq_div_mul,
    two_mul s, pow_add, Nat.mod_mul]
theorem digit_top {s x n : ℕ} (h : x < 2 ^ (s * n)) : digit s x n = 0 := by rw [digit, Nat.div_eq_of_lt h, Nat.zero_mod]
theorem two_digits {B a b c d : ℕ} (ha : a < B) (hc : c < B) :
    (a + B * b < c + B * d ↔ b < d ∨ b = d ∧ a < c) ∧ (a + B * b = c + B * d ↔ b = d ∧ a = c) := by
  rcases lt_trichotomy b d with h | rfl | h
  · have : B * (b + 1) ≤ B * d := Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at this
    omega
  · omega
  · have : B * (d + 1) ≤ B * b := Nat.mul_le_mul_left _ h
    rw [Nat.mul_succ] at this
    omega

/-- The forms of the first n pairs. -/
def pairs (v : List Node) (n : ℕ) : List (Fp × Fp × Fp) := (List.range n).flatMap fun i =>
  (v[2 * i + 1]!.2, v[2 * i]!.1, v[2 * i + 1]!.1) :: if i = 0 then [] else [(v[2 * i + 1]!.2, v[2 * i]!.2, 0)]
theorem formsOf_eq (v : List Node) : formsOf v = pairs v (v.length / 2) := rfl
theorem pairs_succ (v : List Node) (n : ℕ) : pairs v (n + 1) = pairs v n ++
    ((v[2 * n + 1]!.2, v[2 * n]!.1, v[2 * n + 1]!.1) :: if n = 0 then [] else [(v[2 * n + 1]!.2, v[2 * n]!.2, 0)]) := by
  simp [pairs, List.range_succ]
theorem pairs_length (v : List Node) : ∀ n, (pairs v n).length = 2 * n - 1
  | 0 => rfl
  | n + 1 => by rw [pairs_succ, List.length_append, pairs_length v n]; split <;> simp <;> omega
theorem formsOf_length (v : List Node) : (formsOf v).length = products v.length := pairs_length ..
theorem pairs_get (v : List Node) : ∀ n, ∀ i < n, (pairs v n)[2 * i - 1]? = some (v[2 * i + 1]!.2, v[2 * i]!.1, v[2 * i + 1]!.1) ∧
    (0 < i → (pairs v n)[2 * i]? = some (v[2 * i + 1]!.2, v[2 * i]!.2, 0))
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
    have hl := pairs_length v n
    rw [pairs_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · have := pairs_get v n i h
      exact ⟨by rw [List.getElem?_append_left (by omega)]; exact this.1,
        fun h0 => by rw [List.getElem?_append_left (by omega)]; exact this.2 h0⟩
    · refine ⟨by rw [List.getElem?_append_right (by omega), hl]; simp, fun h0 => ?_⟩
      rw [List.getElem?_append_right (by omega), hl, if_neg (by omega), show 2 * i - (2 * i - 1) = 1 by omega]
      rfl

theorem compared_join {s x y : ℕ} {v : List Node} (h : Compared s x y v) :
    Compared (2 * s) x y (joinedOf v ((formsOf v).map fun x => x.1 * x.2.1 + x.2.2)) := by
  have hl : (joinedOf v ((formsOf v).map fun x => x.1 * x.2.1 + x.2.2)).length = (v.length + 1) / 2 := by simp [joinedOf]
  have up : 2 ^ (s * v.length) ≤ 2 ^ (2 * s * ((v.length + 1) / 2)) := Nat.pow_le_pow_right (by norm_num) (by
    rw [mul_comm 2 s, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨hl ▸ h.1.trans_le up, hl ▸ h.2.1.trans_le up, fun i hi => ?_⟩
  rw [getElem!_pos _ i hi]
  rw [hl] at hi
  simp only [joinedOf, List.getElem_map, List.getElem_range, digit_double]
  split
  · rename_i e
    rw [e, digit_top h.1, digit_top h.2.1]
    have := h.2.2 (2 * i) (by omega)
    exact ⟨by simpa using this.1, fun h0 => by simpa using this.2 (by omega)⟩
  · have g := pairs_get v (v.length / 2) i (by omega)
    have lo := h.2.2 (2 * i) (by omega)
    have hi' := h.2.2 (2 * i + 1) (by omega)
    have t := two_digits (b := digit s x (2 * i + 1)) (d := digit s y (2 * i + 1)) (digit_lt s x (2 * i)) (digit_lt s y (2 * i))
    have first : ((formsOf v).map fun x => x.1 * x.2.1 + x.2.2)[2 * i - 1]! =
        truth (digit s x (2 * i) + 2 ^ s * digit s x (2 * i + 1) < digit s y (2 * i) + 2 ^ s * digit s y (2 * i + 1)) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, formsOf_eq, g.1]
      simp only [Option.map_some, Option.getD_some, lo.1, hi'.1, hi'.2 (by omega), truth, t.1]
      split_ifs <;> first | (simp; done) | omega
    split
    · rename_i e
      subst e
      exact ⟨first, fun h0 => absurd h0 (by omega)⟩
    · refine ⟨first, fun h0 => ?_⟩
      dsimp only
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, formsOf_eq, g.2 h0]
      simp only [Option.map_some, Option.getD_some, lo.2 (by omega), hi'.2 (by omega), truth, t.2]
      split_ifs <;> first | (simp; done) | omega

theorem compared_settle {x y : ℕ} : ∀ n s (v : List Node), Compared s x y v → 1 ≤ v.length → v.length ≤ 2 ^ n →
    (settle n v).map (·.1) = [truth (x < y)]
  | 0, s, v, h, h1, h2 => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (show v.length = 1 by omega)
    have := (h.2.2 0 (by simp)).1
    have hx := h.1
    have hy := h.2.1
    simp only [List.length_singleton, mul_one] at hx hy
    simpa [settle, digit, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
  | n + 1, s, v, h, h1, h2 => compared_settle n _ _ (compared_join h) (by simp [joinedOf]; omega) (by simp [joinedOf]; omega)

theorem compared_leaves {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) : Compared 1 x y (leaves w (bitsOf w x) y) := by
  have hl : (leaves w (bitsOf w x) y).length = w := by simp [leaves]
  refine ⟨by rwa [hl, one_mul], by rwa [hl, one_mul], fun i hi => ?_⟩
  rw [getElem!_pos _ i hi]
  rw [hl] at hi
  have e : (bitsOf w x)[i]! = if x.testBit i then 1 else 0 := by rw [getElem!_pos _ i (by simpa [bitsOf] using hi)]; simp [bitsOf]
  have d (z : ℕ) : digit 1 z i = (z.testBit i).toNat := by simp [digit, Nat.toNat_testBit]
  simp only [leaves, List.getElem_map, List.getElem_range, e, d]
  cases x.testBit i <;> cases y.testBit i <;> simp [truth]

/-- A level reads its own kept values alone. -/
theorem joined_append (v : List Node) (k m : List Fp) (hk : k.length = products v.length) : joinedOf v (k ++ m) = joinedOf v k := by
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  have get (j : ℕ) (hj : j < k.length) : (k ++ m)[j]! = k[j]! := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getElem!_eq_getElem?_getD]
  rw [products] at hk
  split_ifs
  · rfl
  · rw [get 0 (by omega)]
  · rw [get _ (by omega), get _ (by omega)]
theorem take_rows (w : ℕ) (f : Fp × Fp × Fp → Fp) : ∀ rows : List (List Node), (∀ row ∈ rows, row.length = w) →
    (rows.mapIdx fun c row => joinedOf row (((rows.flatMap formsOf).map f).drop (c * products w))) = rows.map fun v => joinedOf v ((formsOf v).map f)
  | [], _ => rfl
  | v :: rows, h => by
    have hv : ((formsOf v).map f).length = products w := by rw [List.length_map, formsOf_length, h v List.mem_cons_self]
    rw [List.mapIdx_cons, List.map_cons, ← take_rows w f rows fun x hx => h x (List.mem_cons_of_mem _ hx), List.flatMap_cons, List.map_append,
      Nat.zero_mul, List.drop_zero, joined_append _ _ _ (by rw [hv, h v List.mem_cons_self])]
    congr 2
    funext c row
    rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' hv]

theorem compares_holds : Compares := by
  refine ⟨fun T h => take_rows _ _ _ h, fun w n x y h1 h2 hx hy => ?_, fun Y y R => ?_⟩
  · rw [compared_settle n 1 _ (compared_leaves hx hy) (by simpa [leaves]) (by simpa [leaves]), truth]
    congr
  simp only [verdictBit, testBit, Nat.lt_succ_iff]
  push_cast
  rfl

end Refine.Frazil.Keygen.Proof
