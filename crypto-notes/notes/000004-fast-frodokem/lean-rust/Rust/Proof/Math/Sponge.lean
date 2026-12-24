import Rust.Proof.Math.Bytes64
import Rust.Proof.Math.Sha3
import Rust.Proof.Math.Division

/-! The lemmas of the Verus module frodo::math::sponge. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_shake (set : ParamSet) (x : Seq u8) (y : Nat) :
    shake (params set) x y = sponge x (rate set) SHAKE_PAD (y / 8) ∧
    Seq.len (shake (params set) x y) = y / 8 := by
  have h1 := lemma_squeeze_is_stream (finalized x (rate set) SHAKE_PAD) (rate set) (y / 8) (by grind [vd, shake])
  refine ⟨?_, ?_⟩
  · grind [vd, shake]
  · grind [vd, shake]

theorem lemma_prefix (x : Seq u8) (r short long : Nat)
    (h1 : r > 0)
    (h2 : short ≤ long) :
    Seq.take (sponge x r SHAKE_PAD long) (short : Int) = sponge x r SHAKE_PAD short := by
  let s : Seq u64 := finalized x r SHAKE_PAD
  have h3 := lemma_squeeze_is_stream s r short (by assumption)
  have h4 := lemma_squeeze_is_stream s r long (by assumption)
  have h5 : Seq.take (stream s r long) (short : Int) = stream s r short := by (apply Seq.ext <;> grind [vd])
  grind [vd]

theorem lemma_pad_len (tail : Seq u8) (r : Nat)
    (h1 : Seq.len tail < r) :
    mod (Seq.len tail : Int) (r : Int) = (Seq.len tail : Int) ∧
    Seq.len (pad tail r SHAKE_PAD) = r := by
  have h2 := Div.mod_eq_of_lt ((Seq.len tail : Nat) : Int) (r : Int) (by omega) (by exact_mod_cast (by assumption : (Seq.len tail) < r))
  refine ⟨?_, ?_⟩
  · assumption
  · grind [vd]

theorem lemma_last_block (front tail : Seq u8) (r : Nat)
    (h1 : Seq.len tail < r)
    (h2 : mod (Seq.len front : Int) (r : Int) = 0) :
    finalized (Seq.add front tail) r SHAKE_PAD = keccak_p (xor_block (absorb_blocks zero_lanes front r) (pad tail r SHAKE_PAD)) := by
  have h3 := lemma_pad_len tail r (by assumption)
  let blocks : Int := div (Seq.len front : Int) (r : Int)
  have h4 := Div.mul_div_add_mod (Seq.len front : Int) (r : Int) (by omega)
  have h5 : (Seq.len front : Int) = blocks * (r : Int) := by
    have h6 : (Seq.len front : Int) = (r : Int) * blocks := by grind
    grind
  have h7 := Div.div_mod_unique ((Seq.len front + Seq.len tail : Nat) : Int) (r : Int) blocks (Seq.len tail : Int) (by grind) (by omega) (by omega)
  have h8 : pad (Seq.add front tail) r SHAKE_PAD = Seq.add front (pad tail r SHAKE_PAD) := by
    simp only [pad, Seq.len_add, h7.2, h3.1]
    simp only [Seq.add, List.append_assoc]
  have h9 := lemma_absorb_blocks_append zero_lanes front (pad tail r SHAKE_PAD) r (by omega) (by assumption)
  have h10 := lemma_absorb_one_block (absorb_blocks zero_lanes front r) (pad tail r SHAKE_PAD) r (by omega) (by omega)
  grind [vd]

theorem lemma_squeezed (s : Seq u64) (r len : Nat)
    (h1 : r > 0) :
    squeezed s r len = squeeze (keccak_p s) r len := by
  have h2 := lemma_squeeze_is_stream (keccak_p s) r len (by assumption)
  have h4 : ∀ (t : Int), 0 ≤ t ∧ t < (len : Int) → Seq.index (squeezed s r len) t = Seq.index (stream (keccak_p s) r len) t := by
    intro t h3
    have h5 := Div.div_nonneg t (r : Int) (by omega) (by omega)
    have h6 := lemma_iter_p_step s (asNat (div t (r : Int)))
    grind [vd, squeezed]
  have h7 : squeezed s r len = stream (keccak_p s) r len := by (apply Seq.ext <;> grind [vd, squeezed])
  grind [squeezed]

theorem lemma_block_index (k j r len : Int)
    (h1 : 0 ≤ k)
    (h2 : 0 ≤ j ∧ j < r)
    (h3 : 0 ≤ len)
    (h4 : mod len r = 0) :
    div (k * r + j) r = k ∧
    mod (k * r + j) r = j ∧
    (k + 1) * r = k * r + r ∧
    (k * r < len → k * r + r ≤ len) ∧
    (k * r = len → div len r = k) := by
  have h5 := Div.div_mod_unique (k * r + j) r k j (by grind) (by omega) (by omega)
  have h6 := Div.div_mod_unique (k * r) r k 0 (by grind) (by omega) (by omega)
  have h7 := Div.mul_div_add_mod len r (by omega)
  let m : Int := div len r
  have h8 := Int.add_mul k 1 r
  have h9 := Int.mul_comm r m
  by_cases h10 : m ≤ k
  · have h11 := Int.mul_le_mul_of_nonneg_right (a := m) (b := k) (c := r) (by assumption) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · grind
    · grind
  · have h12 := Int.mul_le_mul_of_nonneg_right (a := (k + 1)) (b := m) (c := r) (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · grind
    · grind

theorem lemma_whole_difference (x y r : Int)
    (h1 : r = 136 ∨ r = 168)
    (h2 : mod x r = 0)
    (h3 : mod y r = 0) :
    mod (x - y) r = 0 := by
  have h4 := Div.sub_mod x y r (by omega)
  have h5 := Div.mod_eq_of_lt (0 : Int) ((asNat r : Nat) : Int) (by omega) (by exact_mod_cast (by grind : 0 < (asNat r)))
  grind

theorem lemma_whole_before (x len r : Int)
    (h1 : r = 136 ∨ r = 168)
    (h2 : 0 ≤ x ∧ x ≤ len)
    (h3 : mod x r = 0) :
    x ≤ len - mod len r := by
  let whole : Int := len - mod len r
  have h4 := lemma_mod_range len r (by omega) (by omega)
  have h5 := lemma_whole_difference x whole r (by assumption) (by assumption) (by grind)
  by_cases h6 : whole < x
  · have h7 := Div.mod_eq_of_lt ((asNat (x - whole) : Nat) : Int) ((asNat r : Nat) : Int) (by omega) (by exact_mod_cast (by grind : (asNat (x - whole)) < (asNat r)))
    grind
  · omega

theorem lemma_split_blocks (len all blocks r : Int)
    (h1 : r = 136 ∨ r = 168)
    (h2 : all * r = len)
    (h3 : 0 ≤ blocks ∧ blocks ≤ all) :
    (0 ≤ (all - blocks) * r ∧ (all - blocks) * r ≤ len) ∧
    len - (all - blocks) * r = blocks * r ∧
    mod ((all - blocks) * r) r = 0 ∧
    mod (blocks * r) r = 0 := by
  have h4 : (0 ≤ (all - blocks) * r ∧ (all - blocks) * r ≤ len ∧ len - (all - blocks) * r = blocks * r) := by
    have h5 : 0 < r := by omega
    have h6 : all * r = len := by assumption
    have h7 : 0 ≤ blocks ∧ blocks ≤ all := by assumption
    grind
  have h8 := lemma_block_index (all - blocks) 0 r 0 (by omega) (by omega) (by omega) (by grind)
  have h9 := lemma_block_index blocks 0 r 0 (by omega) (by omega) (by omega) (by grind)
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · grind
  · grind

theorem lemma_lanes_of_bytes (s : Seq u64) (b : Seq u8)
    (h1 : Seq.len s = 25)
    (h2 : 200 ≤ Seq.len b)
    (h3 : Seq.take b 200 = state_bytes s 200) :
    lanes b = s := by
  have h5 : ∀ (l : Int), 0 ≤ l ∧ l < 25 → Seq.index (lanes b) l = Seq.index s l := by
    intro l h4
    let v : u64 := Seq.index s l
    have h7 : ∀ (k : Int), 0 ≤ k ∧ k < 8 → Seq.index b (8 * l + k) = asU 8 ((v >>> (asU 64 (8 * k)).toNat &&& 0xff#64).toNat : Int) := by
      intro k h6
      have h8 : Seq.index b (8 * l + k) = Seq.index (Seq.take b 200) (8 * l + k) := by grind
      have h9 := lemma_lane_bytes s (8 * l) k (by omega) (by omega) (by assumption) (by omega)
      grind [vd]
    let b0 : u8 := Seq.index b (8 * l + 0)
    let b1 : u8 := Seq.index b (8 * l + 1)
    let b2 : u8 := Seq.index b (8 * l + 2)
    let b3 : u8 := Seq.index b (8 * l + 3)
    let b4 : u8 := Seq.index b (8 * l + 4)
    let b5 : u8 := Seq.index b (8 * l + 5)
    let b6 : u8 := Seq.index b (8 * l + 6)
    let b7 : u8 := Seq.index b (8 * l + 7)
    have h10 : v = asU 64 (b0.toNat : Int) ||| asU 64 (b1.toNat : Int) <<< 8 ||| asU 64 (b2.toNat : Int) <<< 16 ||| asU 64 (b3.toNat : Int) <<< 24 ||| asU 64 (b4.toNat : Int) <<< 32 ||| asU 64 (b5.toNat : Int) <<< 40 ||| asU 64 (b6.toNat : Int) <<< 48 ||| asU 64 (b7.toNat : Int) <<< 56 := by
      have h11 : b0 = asU 8 ((v >>> 0 &&& 0xff#64).toNat : Int) := by
        have := h7 0 (by omega)
        rwa [show (8 : Int) * 0 = (0 : Nat) from rfl, asU64_lit _ (by decide)] at this
      have h12 : b1 = asU 8 ((v >>> 8 &&& 0xff#64).toNat : Int) := by
        have := h7 1 (by omega)
        rwa [show (8 : Int) * 1 = (8 : Nat) from rfl, asU64_lit _ (by decide)] at this
      have h13 : b2 = asU 8 ((v >>> 16 &&& 0xff#64).toNat : Int) := by
        have := h7 2 (by omega)
        rwa [show (8 : Int) * 2 = (16 : Nat) from rfl, asU64_lit _ (by decide)] at this
      have h14 : b3 = asU 8 ((v >>> 24 &&& 0xff#64).toNat : Int) := by
        have := h7 3 (by omega)
        rwa [show (8 : Int) * 3 = (24 : Nat) from rfl, asU64_lit _ (by decide)] at this
      have h15 : b4 = asU 8 ((v >>> 32 &&& 0xff#64).toNat : Int) := by
        have := h7 4 (by omega)
        rwa [show (8 : Int) * 4 = (32 : Nat) from rfl, asU64_lit _ (by decide)] at this
      have h16 : b5 = asU 8 ((v >>> 40 &&& 0xff#64).toNat : Int) := by
        have := h7 5 (by omega)
        rwa [show (8 : Int) * 5 = (40 : Nat) from rfl, asU64_lit _ (by decide)] at this
      have h17 : b6 = asU 8 ((v >>> 48 &&& 0xff#64).toNat : Int) := by
        have := h7 6 (by omega)
        rwa [show (8 : Int) * 6 = (48 : Nat) from rfl, asU64_lit _ (by decide)] at this
      have h18 : b7 = asU 8 ((v >>> 56 &&& 0xff#64).toNat : Int) := by
        have := h7 7 (by omega)
        rwa [show (8 : Int) * 7 = (56 : Nat) from rfl, asU64_lit _ (by decide)] at this
      rw [h11, h12, h13, h14, h15, h16, h17, h18]
      simp only [asU8_and, asU64_u8, BitVec.ushiftRight_zero]
      exact join_le v
    grind [vd]
  have h19 : lanes b = s := by (apply Seq.ext <;> grind [vd])
  assumption

theorem lemma_squeezed_len (s : Seq u64) (r len : Nat) :
    Seq.len (squeezed s r len) = len := by
  grind [squeezed]

theorem lemma_squeezed_byte (s : Seq u64) (r len : Nat) (k j : Int)
    (h1 : 0 ≤ k)
    (h2 : 0 ≤ j ∧ j < (r : Int))
    (h3 : k * (r : Int) + j < (len : Int)) :
    Seq.index (squeezed s r len) (k * (r : Int) + j) = state_byte (iter_p s (asNat (k + 1))) j := by
  have h4 := lemma_block_index k j (r : Int) 0 (by assumption) (by assumption) (by omega) (by rw [mod_ne (by omega)]; simp)
  have h5 : 0 ≤ k * (r : Int) := by
    have h6 : 0 ≤ k := by assumption
    nlinarith
  grind [squeezed]

theorem lemma_iter_p_add (s : Seq u64) (a b : Nat) :
    iter_p (iter_p s a) b = iter_p s (a + b) := by
  by_cases h1 : b > 0
  · have h2 := lemma_iter_p_add s a (asNat ((b : Int) - 1))
    grind [vd, vr]
  · grind [vd, vr]
termination_by b
decreasing_by all_goals vdec

theorem lemma_after_whole (x t r : Int)
    (h1 : r = 136 ∨ r = 168)
    (h2 : 0 ≤ x)
    (h3 : 0 ≤ t)
    (h4 : mod x r = 0) :
    div (x + t) r = div x r + div t r ∧
    mod (x + t) r = mod t r ∧
    0 ≤ div x r ∧
    0 ≤ div t r := by
  have h5 := Div.mul_div_add_mod x r (by omega)
  have h6 := Div.mul_div_add_mod t r (by omega)
  have h7 := Div.mod_range t r (by omega)
  have h8 := Div.div_nonneg x r (by assumption) (by omega)
  have h9 := Div.div_nonneg t r (by assumption) (by omega)
  have h10 := Int.mul_add r (div x r) (div t r)
  have h11 := Int.mul_comm r (div x r + div t r)
  have h12 := Div.div_mod_unique (x + t) r (div x r + div t r) (mod t r) (by grind) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · assumption
  · assumption

theorem lemma_squeezed_append (s : Seq u64) (r x y : Nat)
    (h1 : r = 136 ∨ r = 168)
    (h2 : mod (x : Int) (r : Int) = 0)
    (h3 : mod (y : Int) (r : Int) = 0) :
    Seq.add (squeezed s r x) (squeezed (iter_p s (asNat (div (x : Int) (r : Int)))) r y) = squeezed s r (x + y) ∧
    iter_p (iter_p s (asNat (div (x : Int) (r : Int)))) (asNat (div (y : Int) (r : Int))) = iter_p s (asNat (div ((x + y : Nat) : Int) (r : Int))) := by
  let a : Nat := asNat (div (x : Int) (r : Int))
  let left_ : Seq u8 := squeezed s r x
  let right_ : Seq u8 := squeezed (iter_p s a) r y
  let all : Seq u8 := squeezed s r (x + y)
  have h4 := lemma_after_whole (x : Int) (y : Int) (r : Int) (by omega) (by omega) (by omega) (by assumption)
  have h5 := lemma_iter_p_add s a (asNat (div (y : Int) (r : Int)))
  have h7 : ∀ (t : Int), 0 ≤ t ∧ t < ((x + y : Nat) : Int) → Seq.index (Seq.add left_ right_) t = Seq.index all t := by
    intro t h6
    by_cases h8 : t ≥ (x : Int)
    · have h9 := lemma_after_whole (x : Int) (t - (x : Int)) (r : Int) (by omega) (by omega) (by omega) (by assumption)
      have h10 := lemma_iter_p_add s a (asNat (div (t - (x : Int)) (r : Int) + 1))
      grind [squeezed]
    · grind [squeezed]
  have h11 : Seq.add left_ right_ = all := by (apply Seq.ext <;> grind [vd, squeezed])
  refine ⟨?_, ?_⟩
  · assumption
  · rw [h5]; congr 1; grind

theorem lemma_resumed (start paused : Seq u64) (r : Nat) (begun : Seq u8) (lead at_ : Nat)
    (h1 : r = 136 ∨ r = 168)
    (h2 : at_ ≤ lead ∧ lead ≤ Seq.len begun)
    (h3 : mod (lead : Int) (r : Int) = 0)
    (h4 : mod (Seq.len begun : Int) (r : Int) = 0)
    (h5 : Seq.take begun (lead : Int) = squeezed start r lead)
    (h6 : paused = iter_p start (asNat (div (lead : Int) (r : Int)))) :
    mod ((Seq.len begun : Int) - (lead : Int)) (r : Int) = 0 ∧
    Seq.take begun (at_ : Int) = Seq.take (squeezed start r (Seq.len begun)) (at_ : Int) ∧
    Seq.add (Seq.take (Seq.skip begun (at_ : Int)) ((lead : Int) - (at_ : Int))) (squeezed paused r (asNat ((Seq.len begun : Int) - (lead : Int)))) = Seq.skip (squeezed start r (Seq.len begun)) (at_ : Int) := by
  let left_ : Nat := asNat ((Seq.len begun : Int) - (lead : Int))
  have h7 := lemma_whole_difference (Seq.len begun : Int) (lead : Int) (r : Int) (by omega) (by assumption) (by assumption)
  have h8 := lemma_squeezed_append start r lead left_ (by assumption) (by assumption) (by grind)
  have h9 := lemma_squeezed_len start r lead
  have h10 := lemma_squeezed_len paused r left_
  let front : Seq u8 := Seq.take begun (lead : Int)
  let back : Seq u8 := squeezed paused r left_
  let all : Seq u8 := squeezed start r (Seq.len begun)
  have h11 : all = Seq.add front back := by grind
  have h12 : Seq.take begun (at_ : Int) = Seq.take all (at_ : Int) := by (apply Seq.ext <;> grind [vd])
  have h13 : Seq.add (Seq.take (Seq.skip begun (at_ : Int)) ((lead : Int) - (at_ : Int))) back = Seq.skip all (at_ : Int) := by (apply Seq.ext <;> grind [vd])
  refine ⟨?_, ?_, ?_⟩
  · assumption
  · assumption
  · assumption

end FrodoAsm.Verus.Kem
