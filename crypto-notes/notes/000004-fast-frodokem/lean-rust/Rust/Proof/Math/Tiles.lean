import Rust.Proof.Math.Bits
import Rust.Proof.Math.Packing
import Rust.Proof.Math.Sha3
import Rust.Proof.Math.Sponge
import Rust.Proof.Math.Division
import Rust.Proof.Math.Words
import Rust.Proof.Math.Splice

/-! The lemmas of the Verus module frodo::math::tiles. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_pair (before part after : Seq u64) (first second : Bool)
    (h1 : Seq.len before = 50)
    (h2 :
      let lo : Int := if first = true then 0 else 25
      let hi : Int := if second = true then 50 else 25
      permuted (Seq.subrange before lo hi) part ∧ after = Seq.add (Seq.add (Seq.subrange before 0 lo) part) (Seq.subrange before hi 50)) :
    group after 0 = (if first = true then keccak_p (group before 0) else group before 0) ∧
    group after 1 = (if second = true then keccak_p (group before 1) else group before 1) := by
  let lo : Int := if first = true then 0 else 25
  let hi : Int := if second = true then 50 else 25
  let old_part : Seq u64 := Seq.subrange before lo hi
  by_cases h3 : first = true
  · have h4 : group old_part 0 = group before 0 := by (apply Seq.ext <;> grind [vd, permuted])
    have h5 : group after 0 = group part 0 := by (apply Seq.ext <;> grind [vd, permuted])
    by_cases h6 : second = true
    · have h7 : group old_part 1 = group before 1 := by (apply Seq.ext <;> grind [vd, permuted])
      have h8 : group after 1 = group part 1 := by (apply Seq.ext <;> grind [vd, permuted])
      refine ⟨?_, ?_⟩
      · grind [permuted]
      · grind [permuted]
    · have h9 : group after 1 = group before 1 := by (apply Seq.ext <;> grind [vd, permuted])
      refine ⟨?_, ?_⟩
      · grind [permuted]
      · grind [permuted]
  · have h10 : group after 0 = group before 0 := by (apply Seq.ext <;> grind [vd, permuted])
    by_cases h11 : second = true
    · have h12 : group old_part 0 = group before 1 := by (apply Seq.ext <;> grind [vd, permuted])
      have h13 : group after 1 = group part 0 := by (apply Seq.ext <;> grind [vd, permuted])
      refine ⟨?_, ?_⟩
      · grind [permuted]
      · grind [permuted]
    · have h14 : group after 1 = group before 1 := by (apply Seq.ext <;> grind (splits := 30) (ematch := 10) (gen := 12) [vd, vr, permuted])
      refine ⟨?_, ?_⟩
      · grind [permuted]
      · grind [permuted]

theorem lemma_given_start (start : Seq u64) (r : Nat)
    (h1 : r = 136 ∨ r = 168) :
    has_given start r 0 start := by
  grind [vd, vr, has_given]

theorem lemma_given (start : Seq u64) (r : Nat) (len : Int) (x : Seq u64)
    (h1 : has_given start r len x) :
    mod len (r : Int) = 0 ∧
    x = iter_p start (asNat (div len (r : Int))) := by
  refine ⟨?_, ?_⟩
  · grind [has_given]
  · grind [has_given]

theorem lemma_room (len total r : Int)
    (h1 : r = 136 ∨ r = 168)
    (h2 : mod len r = 0)
    (h3 : mod total r = 0) :
    (len < total → len + r ≤ total) ∧
    mod (total - len) r = 0 := by
  have h4 := lemma_whole_difference total len r (by assumption) (by assumption) (by assumption)
  by_cases h5 : 0 < total - len ∧ total - len < r
  · have h6 := Div.mod_eq_of_lt ((asNat (total - len) : Nat) : Int) ((asNat r : Nat) : Int) (by omega) (by exact_mod_cast (by grind : (asNat (total - len)) < (asNat r)))
    refine ⟨?_, ?_⟩
    · grind
    · assumption
  · refine ⟨?_, ?_⟩
    · omega
    · assumption

theorem lemma_given_next (start : Seq u64) (r : Nat) (len : Int) (x : Seq u64) (total : Nat)
    (h1 : r = 136 ∨ r = 168)
    (h2 : has_given start r len x)
    (h3 : mod (total : Int) (r : Int) = 0)
    (h4 : len < (total : Int)) :
    len + (r : Int) ≤ (total : Int) ∧
    has_given start r (len + (r : Int)) (keccak_p x) ∧
    state_bytes (keccak_p x) r = Seq.subrange (squeezed start r total) len (len + (r : Int)) := by
  let k : Int := div len (r : Int)
  have h5 := Div.mul_div_add_mod len (r : Int) (by omega)
  have h6 := Div.div_nonneg len (r : Int) (by grind [has_given, squeezed]) (by omega)
  have h7 : (len = k * (r : Int) ∧ len + (r : Int) = (k + 1) * (r : Int)) := by
    have h8 : len = (r : Int) * k := by grind [has_given, squeezed]
    grind
  have h9 := Div.div_mod_unique (len + (r : Int)) (r : Int) (k + 1) 0 (by grind) (by omega) (by omega)
  have h10 := lemma_room len (total : Int) (r : Int) (by omega) (by grind [has_given, squeezed]) (by assumption)
  have h11 : iter_p start (asNat (k + 1)) = keccak_p x := by grind [vd, vr, has_given, squeezed]
  let want : Seq u8 := Seq.subrange (squeezed start r total) len (len + (r : Int))
  let got : Seq u8 := state_bytes (keccak_p x) r
  have h13 : ∀ (j : Int), 0 ≤ j ∧ j < (r : Int) → Seq.index want j = Seq.index got j := by
    intro j h12
    have h14 := lemma_block_index k j (r : Int) (total : Int) (by assumption) (by assumption) (by omega) (by assumption)
    grind [vd, has_given, squeezed]
  have h15 : want = got := by (apply Seq.ext <;> grind [vd, has_given, squeezed])
  refine ⟨?_, ?_, ?_⟩
  · omega
  · grind [has_given, squeezed]
  · grind [has_given, squeezed]

theorem lemma_taken_start (start : Seq u64) (r : Nat) (input : Seq u8)
    (h1 : r = 136 ∨ r = 168) :
    has_taken start r input 0 start := by
  grind [vd, vr, has_taken]

theorem lemma_taken (start : Seq u64) (r : Nat) (input : Seq u8) (len : Int) (y : Seq u64)
    (h1 : has_taken start r input len y) :
    (0 ≤ len ∧ len ≤ (Seq.len input : Int)) ∧
    mod len (r : Int) = 0 ∧
    y = absorb_blocks start (Seq.take input len) r := by
  refine ⟨?_, ?_, ?_⟩
  · grind [has_taken]
  · grind [has_taken]
  · grind [has_taken]

theorem lemma_taken_next (start : Seq u64) (r : Nat) (input : Seq u8) (len : Int) (y : Seq u64)
    (h1 : r = 136 ∨ r = 168)
    (h2 : has_taken start r input len y)
    (h3 : len + (r : Int) ≤ (Seq.len input : Int)) :
    has_taken start r input (len + (r : Int)) (keccak_p (xor_block y (Seq.subrange input len (len + (r : Int))))) := by
  let block : Seq u8 := Seq.subrange input len (len + (r : Int))
  have h4 := lemma_absorb_blocks_append start (Seq.take input len) block r (by omega) (by grind [has_taken])
  have h5 := lemma_absorb_one_block y block r (by omega) (by grind [has_taken])
  have h6 : Seq.add (Seq.take input len) block = Seq.take input (len + (r : Int)) := by (apply Seq.ext <;> grind [vd, has_taken])
  have h7 : mod (len + (r : Int)) (r : Int) = 0 := by
    have h8 := lemma_mod_whole len (r : Int) (by omega)
    grind [has_taken]
  grind [has_taken]

theorem lemma_taken_same (start : Seq u64) (r : Nat) (input other : Seq u8) (len upto : Int) (y : Seq u64)
    (h1 : has_taken start r input len y)
    (h2 : len ≤ upto ∧ upto ≤ (Seq.len input : Int))
    (h3 : Seq.len other = Seq.len input)
    (h4 : Seq.take other upto = Seq.take input upto) :
    has_taken start r other len y := by
  have h5 : Seq.take other len = Seq.take (Seq.take other upto) len := by (apply Seq.ext <;> grind [vd, has_taken])
  have h6 : Seq.take input len = Seq.take (Seq.take input upto) len := by (apply Seq.ext <;> grind [vd, has_taken])
  grind [has_taken]

theorem lemma_agree_next (before after y : Seq u8) (from_ to_ : Int) (block : Seq u8)
    (h1 : 0 ≤ from_ ∧ from_ ≤ to_)
    (h2 : to_ + (Seq.len block : Int) ≤ (Seq.len before : Int))
    (h3 : to_ + (Seq.len block : Int) ≤ (Seq.len y : Int))
    (h4 : tiles_agree before y from_ to_)
    (h5 : block = Seq.subrange y to_ (to_ + (Seq.len block : Int)))
    (h6 : after = Seq.add (Seq.add (Seq.take before to_) block) (Seq.skip before (to_ + (Seq.len block : Int)))) :
    tiles_agree after y from_ (to_ + (Seq.len block : Int)) := by
  have h8 : ∀ (t : Int), from_ ≤ t ∧ t < to_ + (Seq.len block : Int) → Seq.index after t = Seq.index y t := by
    intro t h7
    by_cases h9 : t < to_
    · have h10 : Seq.index after t = Seq.index before t := by grind [tiles_agree]
      grind [tiles_agree]
    · have h11 : Seq.index after t = Seq.index block (t - to_) := by grind [tiles_agree]
      grind [tiles_agree]
  assumption

theorem lemma_agree_empty (x y : Seq u8) (at_ : Int) :
    tiles_agree x y at_ at_ := by
  grind [tiles_agree]

theorem lemma_agree_front (x back : Seq u8) (done_ : Int)
    (h1 : 0 ≤ done_ ∧ done_ ≤ (Seq.len x : Int)) :
    tiles_agree x (Seq.add (Seq.take x done_) back) 0 done_ := by
  grind [tiles_agree]

theorem lemma_agree_part (x y : Seq u8) (from_ to_ end_ : Int)
    (h1 : 0 ≤ from_ ∧ from_ ≤ end_ ∧ end_ ≤ to_)
    (h2 : to_ ≤ (Seq.len x : Int))
    (h3 : to_ ≤ (Seq.len y : Int))
    (h4 : tiles_agree x y from_ to_) :
    Seq.subrange x from_ end_ = Seq.subrange y from_ end_ := by
  have h5 : Seq.subrange x from_ end_ = Seq.subrange y from_ end_ := by (apply Seq.ext <;> grind [vd, tiles_agree])
  assumption

theorem lemma_agree_skip (before after y : Seq u8) (from_ to_ : Int) (part : Seq u8)
    (h1 : 0 ≤ from_)
    (h2 : from_ + (Seq.len part : Int) ≤ to_ ∧ to_ ≤ (Seq.len before : Int))
    (h3 : tiles_agree before y from_ to_)
    (h4 : after = Seq.add (Seq.add (Seq.take before from_) part) (Seq.skip before (from_ + (Seq.len part : Int)))) :
    tiles_agree after y (from_ + (Seq.len part : Int)) to_ := by
  have h6 : ∀ (t : Int), from_ + (Seq.len part : Int) ≤ t ∧ t < to_ → Seq.index after t = Seq.index y t := by
    intro t h5
    have h7 : Seq.index after t = Seq.index before t := by grind [tiles_agree]
    grind [tiles_agree]
  assumption

theorem lemma_given_rest (start : Seq u64) (r : Nat) (len : Int) (paused : Seq u64) (begun left_ : Seq u8)
    (h1 : r = 136 ∨ r = 168)
    (h2 : 0 ≤ len ∧ len ≤ (Seq.len begun : Int))
    (h3 : mod (Seq.len begun : Int) (r : Int) = 0)
    (h4 : has_given start r len paused)
    (h5 : tiles_agree begun (squeezed start r (Seq.len begun)) 0 len)
    (h6 : left_ = squeezed paused r (asNat ((Seq.len begun : Int) - len))) :
    Seq.add (Seq.take begun len) left_ = squeezed start r (Seq.len begun) := by
  have h7 := lemma_room len (Seq.len begun : Int) (r : Int) (by omega) (by grind [has_given, tiles_agree]) (by assumption)
  have h8 := lemma_squeezed_append start r (asNat len) (asNat ((Seq.len begun : Int) - len)) (by assumption) (by grind [has_given, tiles_agree]) (by grind [has_given, tiles_agree])
  have h9 := lemma_squeezed_len start r (asNat len)
  let whole : Seq u8 := squeezed start r (Seq.len begun)
  let front : Seq u8 := squeezed start r (asNat len)
  have h11 : ∀ (t : Int), 0 ≤ t ∧ t < len → Seq.index front t = Seq.index begun t := by
    intro t h10
    have h12 : Seq.index (Seq.add front left_) t = Seq.index whole t := by grind [has_given, tiles_agree]
    grind [has_given, tiles_agree]
  have h13 : Seq.take begun len = front := by (apply Seq.ext <;> grind [vd, has_given, tiles_agree])
  grind [has_given, tiles_agree]

theorem lemma_tiles_ends (n : Nat) (a : Int → Int → Int) (s out : Seq u8) :
    tiles_below n a s out 0 ∧
    (tiles_below n a s out (n : Int) → is_sa true n a s out) := by
  refine ⟨?_, ?_⟩
  · grind [tiles_below, is_sa]
  · grind [tiles_below, is_sa]

theorem lemma_spliced_word (before after : Seq u8) (at_ : Int) (part : Seq u8) (i : Int)
    (h1 : 0 ≤ i)
    (h2 : 0 ≤ at_)
    (h3 : Seq.len part = 128)
    (h4 : 2 * at_ + 128 ≤ (Seq.len before : Int))
    (h5 : after = Seq.add (Seq.add (Seq.take before (2 * at_)) part) (Seq.skip before (2 * at_ + 128))) :
    (i < at_ → word after i = word before i) ∧
    (at_ ≤ i ∧ i < at_ + 64 → word after i = word part (i - at_)) := by
  refine ⟨?_, ?_⟩
  · grind [vd]
  · grind [vd]

theorem lemma_place (n : Nat) (k j first : Int)
    (h1 : 0 ≤ k ∧ k < 8)
    (h2 : 0 ≤ j ∧ j < first + 8)
    (h3 : first % 8 = 0) :
    (j < first → 0 ≤ place true n k j ∧ place true n k j < 8 * first) ∧
    (first ≤ j → place true n k j = 8 * first + 8 * k + (j - first)) := by
  refine ⟨?_, ?_⟩
  · grind [vd]
  · grind [vd]

theorem lemma_tiles_next (n : Nat) (a : Int → Int → Int) (s before after : Seq u8) (first : Int) (tile : Seq u8)
    (h1 : 0 ≤ first)
    (h2 : first % 8 = 0)
    (h3 : Seq.len tile = 128)
    (h4 : 16 * first + 128 ≤ (Seq.len before : Int))
    (h5 : after = Seq.add (Seq.add (Seq.take before (16 * first)) tile) (Seq.skip before (16 * first + 128)))
    (h6 : tiles_below n a s before first)
    (h7 : is_sa_tile n a first s tile) :
    tiles_below n a s after (first + 8) := by
  have h9 : ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < first + 8 → word after (place true n k j) = dot n (fun (i : Int) => word s (k * (n : Int) + i)) (fun (i : Int) => a i j) % 65536 := by
    intro k j h8
    have h10 := lemma_place n k j first (by omega) (by omega) (by assumption)
    have h11 := lemma_spliced_word before after (8 * first) tile (place true n k j) (by omega) (by omega) (by assumption) (by omega) (by grind [tiles_below, is_sa_tile])
    by_cases h12 : j ≥ first
    · let t : Int := j - first
      have h13 : word after (place true n k j) = word tile (8 * k + t) := by rw [h11.2 (by omega)]; congr 1; omega
      have h14 : (fun (i : Int) => a i j) = (fun (i : Int) => a i (first + t)) := by grind [tiles_below, is_sa_tile]
      rw [h13, h14]; exact h7 k t (by omega)
    · grind [tiles_below, is_sa_tile]
  assumption

theorem lemma_halves (n : Nat) (a : Int → Int → Int) (first : Int) (st upper lower : Seq u8)
    (h1 : Seq.len upper = 64)
    (h2 : Seq.len lower = 64)
    (h3 : is_as n a first 4 st upper)
    (h4 : is_as n a (first + 4) 4 st lower) :
    is_as n a first 8 st (Seq.add upper lower) := by
  let tile : Seq u8 := Seq.add upper lower
  have h6 : ∀ (r k : Int), 0 ≤ r ∧ r < 8 ∧ 0 ≤ k ∧ k < 8 → word tile (8 * r + k) = dot n (fun (j : Int) => a (first + r) j) (fun (j : Int) => word st (k * (n : Int) + j)) % 65536 := by
    intro r k h5
    by_cases h7 : r < 4
    · have h8 : word tile (8 * r + k) = word upper (8 * r + k) := by exact word_add_left _ _ (by omega) (by omega)
      grind [is_as]
    · let h : Int := r - 4
      have h9 : word tile (8 * r + k) = word lower (8 * h + k) := by exact word_add_right _ _ (by omega) (by omega) (by omega)
      have h10 : (fun (j : Int) => a (first + r) j) = (fun (j : Int) => a (first + 4 + h) j) := by grind [is_as]
      rw [h9, h10]; exact h4 h k (by omega)
  assumption

theorem lemma_rows_ends (n : Nat) (a : Int → Int → Int) (st e out : Seq u8)
    (h1 : 16 * n ≤ Seq.len out) :
    rows_below n a st e out 0 ∧
    (rows_below n a st e out (n : Int) → adds_as n a st e (Seq.take out (16 * (n : Int)))) := by
  let front : Seq u8 := Seq.take out (16 * (n : Int))
  by_cases h2 : rows_below n a st e out (n : Int)
  · have h4 : ∀ (i k : Int), 0 ≤ i ∧ i < (n : Int) ∧ 0 ≤ k ∧ k < 8 → word front (8 * i + k) = (word e (8 * i + k) + dot n (fun (j : Int) => a i j) (fun (j : Int) => word st (k * (n : Int) + j))) % 65536 := by
      intro i k h3
      have h5 : word front (8 * i + k) = word out (8 * i + k) := by exact word_take _ (by omega) (by omega) (by omega)
      grind [rows_below, adds_as]
    refine ⟨?_, ?_⟩
    · grind [rows_below, adds_as]
    · grind [rows_below, adds_as]
  · refine ⟨?_, ?_⟩
    · grind [rows_below, adds_as]
    · grind [rows_below, adds_as]

theorem lemma_rows_same (n : Nat) (a : Int → Int → Int) (st e before after : Seq u8) (first : Int)
    (h1 : 0 ≤ 16 * first ∧ 16 * first ≤ (Seq.len before : Int))
    (h2 : Seq.len after = Seq.len before)
    (h3 : Seq.take after (16 * first) = Seq.take before (16 * first))
    (h4 : rows_below n a st e before first) :
    rows_below n a st e after first := by
  let x : Seq u8 := Seq.take after (16 * first)
  let y : Seq u8 := Seq.take before (16 * first)
  have h6 : ∀ (i k : Int), 0 ≤ i ∧ i < first ∧ 0 ≤ k ∧ k < 8 → word after (8 * i + k) = word before (8 * i + k) := by
    intro i k h5
    have h7 : word after (8 * i + k) = word x (8 * i + k) := by exact (word_take _ (by omega) (by omega) (by omega)).symm
    have h8 : word before (8 * i + k) = word y (8 * i + k) := by exact (word_take _ (by omega) (by omega) (by omega)).symm
    grind [rows_below]
  grind [rows_below]

theorem lemma_noise_rows (n : Nat) (cdf raw : Seq u8) (first : Int) (sampled : Seq u8)
    (h1 : 0 ≤ first)
    (h2 : first + 8 ≤ (n : Int))
    (h3 : 16 * n ≤ Seq.len raw)
    (h4 : samples cdf (Seq.subrange raw (16 * first) (16 * first + 128)) sampled) :
    (∀ (i : Int), 0 ≤ i ∧ i < 64 → word sampled i = word (samples_of cdf (Seq.take raw (16 * (n : Int)))) (8 * first + i)) := by
  let front : Seq u8 := Seq.take raw (16 * (n : Int))
  let part : Seq u8 := Seq.subrange raw (16 * first) (16 * first + 128)
  have h5 := lemma_samples_of cdf front
  have h7 : ∀ (i : Int), 0 ≤ i ∧ i < 64 → word sampled i = word (samples_of cdf front) (8 * first + i) := by
    intro i h6
    have h8 : word part i = word front (8 * first + i) := by 
      rw [word_take raw (by omega) (by omega) (by omega)]
      exact word_sub _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have hp := Seq.len_subrange raw (16 * first) (16 * first + 128) (by omega) (by omega) (by omega)
    have hf := Seq.len_subrange raw 0 (16 * n) (by omega) (by omega) (by omega)
    rw [h4.2 i (by omega), h5.1.2 _ (by simp only [front, Seq.take]; omega), ← h8]
  assumption

theorem lemma_rows_next (n : Nat) (a : Int → Int → Int) (st e before after : Seq u8) (first : Int) (tile rows : Seq u8)
    (h1 : 0 ≤ first)
    (h2 : Seq.len rows = 128)
    (h3 : 16 * first + 128 ≤ (Seq.len before : Int))
    (h4 : after = Seq.add (Seq.add (Seq.take before (16 * first)) rows) (Seq.skip before (16 * first + 128)))
    (h5 : rows_below n a st e before first)
    (h6 : is_as n a first 8 st tile)
    (h7 : ∀ (i : Int), 0 ≤ i ∧ i < 64 → word rows i = (word e (8 * first + i) + word tile i) % 65536) :
    rows_below n a st e after (first + 8) := by
  have h9 : ∀ (i k : Int), 0 ≤ i ∧ i < first + 8 ∧ 0 ≤ k ∧ k < 8 → word after (8 * i + k) = (word e (8 * i + k) + dot n (fun (j : Int) => a i j) (fun (j : Int) => word st (k * (n : Int) + j))) % 65536 := by
    intro i k h8
    have h10 := lemma_spliced_word before after (8 * first) rows (8 * i + k) (by omega) (by omega) (by assumption) (by omega) (by grind [rows_below, is_as])
    by_cases h11 : i ≥ first
    · let r : Int := i - first
      have h12 : word after (8 * i + k) = word rows (8 * r + k) := by rw [h10.2 (by omega)]; congr 1; omega
      have h13 : (fun (j : Int) => a i j) = (fun (j : Int) => a (first + r) j) := by grind [rows_below, is_as]
      let d : Int := dot n (fun (j : Int) => a i j) (fun (j : Int) => word st (k * (n : Int) + j))
      have h14 : word tile (8 * r + k) = d % 65536 := by simp only [d, h13]; exact h6 r k (by omega)
      have h15 := Div.add_mod_mod (word e (8 * i + k)) d 65536 (by omega)
      rw [h12, h7 _ (by omega), h14, show 8 * first + (8 * r + k) = 8 * i + k by omega]; omega
    · rw [h10.1 (by omega)]; exact h5 i k (by omega)
  assumption

theorem lemma_bit_window (o : Seq u8) (at_ len t : Int)
    (h1 : 0 ≤ at_)
    (h2 : at_ + len ≤ (Seq.len o : Int))
    (h3 : 0 ≤ t ∧ t < 8 * len) :
    packed_bit o (8 * at_ + t) = packed_bit (Seq.subrange o at_ (at_ + len)) t := by
  have h4 : (8 * at_ + t) / 8 = at_ + t / 8 ∧ (8 * at_ + t) % 8 = t % 8 := by omega
  grind [vd]

theorem tiles_lemma_field_window (d : Nat) (o : Seq u8) (at_ len m e : Int)
    (h1 : 0 ≤ at_)
    (h2 : 0 ≤ len)
    (h3 : at_ + len ≤ (Seq.len o : Int))
    (h4 : 8 * at_ = m * (d : Int))
    (h5 : 0 ≤ e)
    (h6 : (e + 1) * (d : Int) ≤ 8 * len) :
    field d o (m + e) = field d (Seq.subrange o at_ (at_ + len)) e := by
  let w : Seq u8 := Seq.subrange o at_ (at_ + len)
  let f : Int → Int := fun (k : Int) => packed_bit o ((m + e) * (d : Int) + k) * (pow2 (asNat ((d : Int) - 1 - k)) : Int)
  let g : Int → Int := fun (k : Int) => packed_bit w (e * (d : Int) + k) * (pow2 (asNat ((d : Int) - 1 - k)) : Int)
  have h7 : ((m + e) * (d : Int) = 8 * at_ + e * (d : Int) ∧ (e + 1) * (d : Int) = e * (d : Int) + (d : Int) ∧ 0 ≤ e * (d : Int)) := by
    have h8 : 8 * at_ = m * (d : Int) := by assumption
    have h9 : 0 ≤ e := by assumption
    (refine ⟨?_, ?_, ?_⟩ <;> nlinarith)
  have h11 : ∀ (k : Int), 0 ≤ k ∧ k < (d : Int) → f k = g k := by
    intro k h10
    have h12 := lemma_bit_window o at_ len (e * (d : Int) + k) (by assumption) (by assumption) (by omega)
    have h13 : packed_bit o ((m + e) * (d : Int) + k) = packed_bit w (e * (d : Int) + k) := by grind [field]
    grind [field]
  have h14 := lemma_sum_ext d f g (by assumption)
  assumption

theorem lemma_packed_ends (p : Params) (words pk : Seq u8)
    (h1 : 16 * p.n ≤ Seq.len words)
    (h2 : Seq.len pk ≥ 16)
    (h3 : 8 * ((Seq.len pk : Int) - 16) = ((p.log_q * (p.n * 8) : Nat) : Int)) :
    packed_below p words pk 0 ∧
    (packed_below p words pk (p.n : Int) → Seq.skip pk 16 = pack p (mat p (Seq.take words (16 * (p.n : Int))) p.n 8) p.n 8) := by
  by_cases h4 : packed_below p words pk (p.n : Int)
  · let front : Seq u8 := Seq.take words (16 * (p.n : Int))
    have h6 : ∀ (e : Int), 0 ≤ e ∧ e < ((p.n * 8 : Nat) : Int) → mod (word front e) (q p) = field p.log_q (Seq.skip pk 16) e := by
      intro e h5
      have h7 : word front e = word words e := by grind [vd, packed_below]
      grind [vd, packed_below]
    have h8 := lemma_holds_fields p front (Seq.skip pk 16) p.n 8 (by grind [packed_below]) (by assumption)
    refine ⟨?_, ?_⟩
    · grind [vd, packed_below]
    · grind [packed_below]
  · refine ⟨?_, ?_⟩
    · grind [vd, packed_below]
    · grind [packed_below]

theorem lemma_packed_same (p : Params) (before after pk : Seq u8) (first : Int)
    (h1 : 0 ≤ 16 * first ∧ 16 * first ≤ (Seq.len before : Int))
    (h2 : Seq.len after = Seq.len before)
    (h3 : Seq.take after (16 * first) = Seq.take before (16 * first))
    (h4 : packed_below p before pk first) :
    packed_below p after pk first := by
  let x : Seq u8 := Seq.take after (16 * first)
  let y : Seq u8 := Seq.take before (16 * first)
  have h6 : ∀ (e : Int), 0 ≤ e ∧ e < 8 * first → mod (word after e) (q p) = field p.log_q (Seq.skip pk 16) e := by
    intro e h5
    have h7 : word after e = word x e := by grind [vd, packed_below]
    have h8 : word before e = word y e := by grind [vd, packed_below]
    grind [vd, packed_below]
  assumption

theorem lemma_packed_next (p : Params) (words words_after pk pk_after : Seq u8) (first filled : Int) (out : Seq u8)
    (h1 : p.log_q = 15 ∨ p.log_q = 16)
    (h2 : 0 ≤ first)
    (h3 : filled = 16 + (if p.log_q = 15 then 15 * first else 16 * first : Int))
    (h4 : Seq.len out = 8 * p.log_q)
    (h5 : filled + (Seq.len out : Int) ≤ (Seq.len pk : Int))
    (h6 : pk_after = Seq.add (Seq.add (Seq.take pk filled) out) (Seq.skip pk (filled + (Seq.len out : Int))))
    (h7 : 16 * first + 128 ≤ (Seq.len words : Int))
    (h8 : Seq.len words_after = Seq.len words)
    (h9 : Seq.take words_after (16 * first) = Seq.take words (16 * first))
    (h10 : packed_below p words pk first)
    (h11 : holds_fields p (Seq.subrange words_after (16 * first) (16 * first + 128)) out 64) :
    packed_below p words_after pk_after (first + 8) := by
  let d : Nat := p.log_q
  let x : Seq u8 := Seq.skip pk 16
  let y : Seq u8 := Seq.skip pk_after 16
  let at_ : Int := filled - 16
  let rows : Seq u8 := Seq.subrange words_after (16 * first) (16 * first + 128)
  let u : Seq u8 := Seq.take words_after (16 * first)
  let v : Seq u8 := Seq.take words (16 * first)
  have h12 : Seq.subrange y 0 at_ = Seq.subrange x 0 at_ := by 
    have := front_splice pk out (Seq.skip pk (filled + Seq.len out)) (o := 16) (a := at_) (by omega) (by omega) (by omega)
    rwa [show 16 + at_ = filled by omega, ← h6] at this
  have h13 : Seq.subrange y at_ (at_ + (Seq.len out : Int)) = out := by 
    have := inner_splice pk out (Seq.skip pk (filled + Seq.len out)) (o := 16) (a := at_) (by omega) (by omega) (by omega)
    rwa [show 16 + at_ = filled by omega, ← h6] at this
  have h15 : ∀ (e : Int), 0 ≤ e ∧ e < 8 * (first + 8) → mod (word words_after e) (q p) = field d y e := by
    intro e h14
    by_cases h16 : e < 8 * first
    · have h17 : ((e + 1) * (d : Int) ≤ 8 * at_ ∧ 0 * d = 0) := by
        have h18 : e + 1 ≤ 8 * first := by assumption
        have h19 : d = 15 ∧ at_ = 15 * first ∨ d = 16 ∧ at_ = 16 * first := by omega
        grind
      have h20 := tiles_lemma_field_window d x 0 at_ 0 e (by omega) (by omega) (by grind [packed_below]) (by omega) (by omega) (by omega)
      have h21 := tiles_lemma_field_window d y 0 at_ 0 e (by omega) (by omega) (by grind [packed_below]) (by omega) (by omega) (by omega)
      have h22 : word words_after e = word u e := by grind [vd, packed_below]
      have h23 : word words e = word v e := by grind [vd, packed_below]
      grind [vd, packed_below]
    · let h : Int := e - 8 * first
      have h24 : ((h + 1) * (d : Int) ≤ ((8 * (8 * d) : Nat) : Int) ∧ 8 * at_ = 8 * first * (d : Int)) := by
        have h25 : h + 1 ≤ 64 := by omega
        have h26 : d = 15 ∧ at_ = 15 * first ∨ d = 16 ∧ at_ = 16 * first := by omega
        grind
      have h27 := tiles_lemma_field_window d y at_ (Seq.len out : Int) (8 * first) h (by omega) (by omega) (by grind [packed_below]) (by omega) (by omega) (by omega)
      have h28 : word words_after e = word rows h := by grind [vd, packed_below]
      grind [vd, packed_below]
  assumption

end FrodoAsm.Verus.Kem
