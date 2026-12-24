import Refine.Flat.Proof.Table.Walk
import Refine.Flat.Statement.Tables
/-! # The numbers of a file in a tree, and the shape of the two files -/
namespace Refine.Flat.Table
open Refine.Flat.Tables

/-- Number i of the parts of a file. -/
def numberAt (parts : List ℕ) (i : ℕ) : ℕ := parts.getD (i / 256) 0 / 2 ^ (32 * (i % 256)) % 2 ^ 32

theorem bytes_length (len : ℕ) (parts : List ℕ) : (bytes len parts).length = len := by simp [bytes]
theorem integer_bytes (len : ℕ) (parts : List ℕ) (i : ℕ) :
    integer (bytes len parts) i = if i < len / 4 then numberAt parts i else 0 := by
  rw [integer, bytes_length]
  split
  · have get (j) (hj : j < 4) : ((bytes len parts).getD (4 * i + j) 0).val =
        parts.getD (i / 256) 0 / 2 ^ (32 * (i % 256)) / 256 ^ j % 256 := by
      rw [bytes, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, Fin.val_ofNat,
        show (4 * i + j) / 1024 = i / 256 by omega, show (4 * i + j) % 1024 = 4 * (i % 256) + j by omega,
        Nat.div_div_eq_div_mul, pow_add, pow_mul, pow_mul]
      norm_num
    have h0 := get 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, get 1 (by omega), get 2 (by omega), get 3 (by omega), numberAt]
    omega
  · rfl

/-- A tree of numbers, whose nodes name the bit of the index that they read. -/
inductive Tree
  | leaf (n : ℕ)
  | fork (d : ℕ) (a b : Tree)

noncomputable section
def Tree.get (t : Tree) (i : ℕ) : ℕ := @Tree.rec (fun _ => ℕ) (fun n => n) (fun d _ _ a b => cond (clear i d) a b) t
/-- The test k on the tree of depth d over the first numbers of a list. -/
def grow (d : ℕ) : List ℕ → (Tree → List ℕ → Bool) → Bool :=
  @Nat.rec (fun _ => List ℕ → (Tree → List ℕ → Bool) → Bool)
    (fun l k => @List.rec _ (fun _ => Bool) (k (.leaf 0) []) (fun x t _ => lit x fun x => k (.leaf x) t) l)
    (fun d ih l k => ih l fun a r => ih r fun b r' => k (.fork d a b) r') d
/-- The children of node i of a file with K levels. -/
def kidsOf (K : ℕ) (t : Tree) : Kids := fun i k => lit (Nat.add i (Nat.sub K 1)) fun j =>
  lit (Nat.land (Nat.shiftRight (t.get (Nat.shiftRight j 7)) (Nat.mul 64 (Nat.land j 127))) 18446744073709551615) fun v =>
    lit (Nat.land v 4294967295) fun a => lit (Nat.shiftRight v 32) fun b => k a b
def below (f : ℕ → Bool) (n : ℕ) : Bool := @Nat.rec (fun _ => Bool) true (fun i r => cond (f i) r false) n
/-- The children of each node of the listed levels lie before the level. -/
def earlyAll (kids : Kids) (lv : List (ℕ × ℕ × ℕ)) : Bool :=
  @List.rec _ (fun _ => Bool) true (fun l _ r => cond (below (fun j => lit (Nat.add l.2.1 j) fun i =>
    kids i fun a b => cond (Nat.ble (Nat.succ a) l.2.1) (Nat.ble (Nat.succ b) l.2.1) false) (Nat.sub l.2.2 l.2.1)) r false) lv
end

theorem below_lt {f : ℕ → Bool} : ∀ {n}, below f n = true → ∀ i < n, f i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h' : f n = true ∧ below f n = true := both.1 h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with a | rfl
    · exact below_lt h'.2 i a
    · exact h'.1

theorem grow_spec : ∀ (d : ℕ) (l : List ℕ), ∃ t, (∀ k, grow d l k = k t (l.drop (2 ^ d))) ∧
    ∀ i, t.get i = l.getD (i % 2 ^ d) 0
  | 0, [] => ⟨.leaf 0, fun _ => rfl, fun _ => rfl⟩
  | 0, x :: l => ⟨.leaf x, fun k => lit_at x fun x => k (.leaf x) l, fun i => by rw [pow_zero, Nat.mod_one]; rfl⟩
  | d + 1, l => by
    obtain ⟨a, a1, a2⟩ := grow_spec d l
    obtain ⟨b, b1, b2⟩ := grow_spec d (l.drop (2 ^ d))
    refine ⟨.fork d a b, fun k => ?_, fun i => ?_⟩
    · change grow d l _ = _
      rw [a1]
      change grow d _ _ = _
      rw [b1, List.drop_drop, pow_succ, Nat.mul_two]
    · change cond (clear i d) (a.get i) (b.get i) = _
      rw [clear_eq, a2, b2, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ d) with h | h <;> rw [h] <;> simp [Nat.add_comm]

theorem serves {len K d : ℕ} {parts : List ℕ} {t : Tree} (ht : ∀ i, t.get i = parts.getD (i % 2 ^ d) 0)
    (hd : len ≤ 1024 * 2 ^ d) (hK : integer (bytes len parts) 0 = K) (h1 : 1 ≤ K)
    (hf : 2 * K + 2 + 2 * (start (integer (bytes len parts)) K - 2) ≤ len / 4) :
    Serves (integer (bytes len parts)) K (kidsOf K t) := fun i k h2 hi => by
  change lit (i + (K - 1)) (fun j => lit ((t.get (j >>> 7) >>> (64 * (j &&& (2 ^ 7 - 1)))) &&& (2 ^ 64 - 1)) fun v =>
    lit (v &&& (2 ^ 32 - 1)) fun a => lit (v >>> 32) fun b => k a b) = _
  simp only [lit_at, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, ht]
  rw [low, high, hK, integer_bytes, integer_bytes, if_pos (by omega), if_pos (by omega), numberAt, numberAt,
    Nat.mod_eq_of_lt (show (i + (K - 1)) / 2 ^ 7 < 2 ^ d by omega),
    show (2 * K + 2 + 2 * (i - 2)) / 256 = (i + (K - 1)) / 2 ^ 7 by omega,
    show (2 * K + 2 + 2 * (i - 2) + 1) / 256 = (i + (K - 1)) / 2 ^ 7 by omega,
    show 32 * ((2 * K + 2 + 2 * (i - 2)) % 256) = 64 * ((i + (K - 1)) % 2 ^ 7) by omega,
    show 32 * ((2 * K + 2 + 2 * (i - 2) + 1) % 256) = 64 * ((i + (K - 1)) % 2 ^ 7) + 32 by omega, pow_add,
    ← Nat.div_div_eq_div_mul]
  congr 1 <;> omega

theorem early_of {w : ℕ → ℕ} {K : ℕ} {kids : Kids} (h : Serves w K kids) : ∀ j ≤ K, earlyAll kids (upperSpans w 0 j) = true →
    ∀ k < j, ∀ i, start w k ≤ i → i < start w (k + 1) → low w i < start w k ∧ high w i < start w k
  | 0, _, _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | j + 1, hj, e, k, hk, i, h1, h2 => by
    obtain ⟨e1, e2⟩ := both.1 e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with a | rfl
    · exact early_of h j (by omega) e2 k a i h1 h2
    · have := below_lt e1 (i - start w k) (by show _ < start w (0 + k + 1) - start w (0 + k); rw [Nat.zero_add]; omega)
      rw [lit_at] at this
      change kids (start w (0 + k) + (i - start w k)) (fun a b => cond (Nat.ble (Nat.succ a) (start w (0 + k)))
        (Nat.ble (Nat.succ b) (start w (0 + k))) false) = true at this
      rw [Nat.zero_add, show start w k + (i - start w k) = i by omega, h.at (by omega) ⟨h1, h2⟩, both, Nat.ble_eq,
        Nat.ble_eq] at this
      exact this

/-! ## The two files -/

/-- The heads of the files: the count of levels, the levels and the root. -/
def termsHead : List ℕ := [39, 33, 2, 0, 10, 34, 36, 1, 95, 35, 188, 2, 326, 36, 573, 3, 732, 37, 933, 4, 783, 38, 1052,
  5, 736, 7, 1109, 8, 979, 9, 844, 20, 787, 10, 813, 21, 738, 11, 696, 22, 605, 12, 619, 23, 535, 13, 520, 24, 480, 14,
  413, 25, 338, 15, 221, 26, 193, 16, 171, 27, 96, 17, 67, 28, 37, 18, 32, 29, 17, 19, 16, 30, 8, 31, 4, 32, 2, 6, 1, 15808]
@[inherit_doc termsHead]
def constantsHead : List ℕ := [20, 0, 2, 1, 9, 2, 19, 3, 22, 4, 26, 5, 26, 6, 45, 7, 52, 8, 68, 9, 52, 10, 40, 11, 25,
  12, 21, 13, 15, 14, 10, 15, 6, 16, 4, 17, 3, 18, 2, 19, 1, 449]
def headOf (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

theorem terms_head : ∀ i < 80, integer terms i = headOf termsHead i := fun i hi => by
  rw [terms, integer_bytes, if_pos (by omega)]
  revert i
  decide +kernel
theorem constants_head : ∀ i < 42, integer constants i = headOf constantsHead i := fun i hi => by
  rw [constants, integer_bytes, if_pos (by omega)]
  revert i
  decide +kernel

section
variable {w v : ℕ → ℕ} {K : ℕ} (h : ∀ i < 2 * K + 2, w i = v i)
include h
theorem start_head : ∀ k ≤ K, start w k = start v k
  | 0, _ => rfl
  | k + 1, hk => by rw [start, start, start_head k (by omega), h _ (by omega)]
theorem coord_head {k : ℕ} (hk : k < K) : coord w k = coord v k := h _ (by omega)
theorem lower_head : ∀ k ≤ K, lowerSpans w k = lowerSpans v k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [lowerSpans, lowerSpans, lower_head k (by omega), start_head h k (by omega), start_head h (k + 1) hk]
theorem upper_head (k₀ : ℕ) : ∀ j, k₀ + j ≤ K → upperSpans w k₀ j = upperSpans v k₀ j
  | 0, _ => rfl
  | j + 1, hk => by
    rw [upperSpans, upperSpans, upper_head k₀ j (by omega), start_head h _ (by omega), start_head h (k₀ + j + 1) hk,
      coord_head h (by omega)]
theorem place_head (x : ℕ) : ∀ k ≤ K, place w x k = place v x k
  | 0, _ => rfl
  | k + 1, hk => by rw [place, place, place_head x k (by omega), coord_head h (by omega)]
theorem agree_head (fm k₀ x key : ℕ) : ∀ j, k₀ + j ≤ K → agree w fm k₀ x key j = agree v fm k₀ x key j
  | 0, _ => rfl
  | j + 1, hk => by rw [agree, agree, agree_head fm k₀ x key j (by omega), coord_head h (by omega)]
end

noncomputable section
/-- The test k on the values of a list of levels. -/
def forced (lv : List (ℕ × ℕ × ℕ)) : (List (ℕ × ℕ × ℕ) → Bool) → Bool :=
  @List.rec _ (fun _ => (List (ℕ × ℕ × ℕ) → Bool) → Bool) (fun k => k [])
    (fun l _ ih k => lit l.1 fun a => lit l.2.1 fun b => lit l.2.2 fun c => ih fun r => k ((a, b, c) :: r)) lv
end
theorem forced_at : ∀ (lv : List (ℕ × ℕ × ℕ)) (k), forced lv k = k lv
  | [], _ => rfl
  | l :: lv, k => by
    change lit l.1 (fun a => lit l.2.1 fun b => lit l.2.2 fun c => forced lv fun r => k ((a, b, c) :: r)) = _
    simp only [lit_at, forced_at lv]

theorem good_of {len K d n : ℕ} {parts head : List ℕ} (hh : ∀ i < 2 * K + 2, integer (bytes len parts) i = headOf head i)
    (hd : len ≤ 1024 * 2 ^ d) (hK : headOf head 0 = K) (h1 : 1 ≤ K)
    (hf : 2 * K + 2 + 2 * (start (headOf head) K - 2) ≤ len / 4)
    (ha : ∀ k < K, coord (headOf head) k < n ∧ ∀ l < k, coord (headOf head) l ≠ coord (headOf head) k)
    (he : (grow d parts fun t _ => forced (upperSpans (headOf head) 0 K) (earlyAll (kidsOf K t))) = true) :
    Good (integer (bytes len parts)) ((bytes len parts).length / 4) n := by
  obtain ⟨t, t1, t2⟩ := grow_spec d parts
  have k0 := (hh 0 (by omega)).trans hK
  rw [← start_head hh K le_rfl] at hf
  rw [t1, forced_at, ← upper_head hh 0 K (by omega)] at he
  refine ⟨by rwa [k0, bytes_length], k0 ▸ early_of (serves t2 hd k0 h1 hf) K le_rfl he, fun k hk l hl => ?_, fun k hk => ?_⟩
  · rw [k0] at hk
    rw [coord_head hh hk, coord_head hh (hl.trans hk)]
    exact (ha k hk).2 l hl
  · rw [k0] at hk
    rw [coord_head hh hk]
    exact (ha k hk).1

theorem terms_early : (grow 7 termsParts fun t _ => forced (upperSpans (headOf termsHead) 0 39) (earlyAll (kidsOf 39 t))) = true := by
  decide +kernel
theorem constants_early :
    (grow 2 constantsParts fun t _ => forced (upperSpans (headOf constantsHead) 0 20) (earlyAll (kidsOf 20 t))) = true := by
  decide +kernel
theorem terms_fit : 2 * 39 + 2 + 2 * (start (headOf termsHead) 39 - 2) ≤ 126776 / 4 := by decide +kernel
theorem constants_fit : 2 * 20 + 2 + 2 * (start (headOf constantsHead) 20 - 2) ≤ 3752 / 4 := by decide +kernel
theorem terms_good : Good (integer terms) (terms.length / 4) 39 := by
  have := terms_head
  rw [show terms = bytes 126776 termsParts from rfl] at this ⊢
  exact good_of (K := 39) this (by norm_num) (by decide +kernel) (by norm_num) terms_fit (by decide +kernel) terms_early
theorem constants_good : Good (integer constants) (constants.length / 4) 20 := by
  have := constants_head
  unfold constants at this ⊢
  exact good_of (K := 20) this (by norm_num) (by decide +kernel) (by norm_num) constants_fit (by decide +kernel)
    constants_early

/-- The sizes that the code's loop meets. -/
theorem sizes : terms.length = 126776 ∧ integer terms 0 = 39 ∧ (∀ l < 39, integer terms (2 * l + 2) ≤ 1109) ∧
    constants.length = 3752 ∧ integer constants 0 = 20 ∧ ∀ l < 20, integer constants (2 * l + 2) ≤ 68 := by
  refine ⟨bytes_length _ _, terms_head 0 (by norm_num), fun l hl => ?_, bytes_length _ _, constants_head 0 (by norm_num),
    fun l hl => ?_⟩
  · rw [terms_head _ (by omega)]; revert l; decide
  · rw [constants_head _ (by omega)]; revert l; decide

end Refine.Flat.Table
