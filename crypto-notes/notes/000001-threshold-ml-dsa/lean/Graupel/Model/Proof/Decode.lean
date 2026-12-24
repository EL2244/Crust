import Graupel.Model.Statement
/-! # Graupel: the decoder returns each signer's string

At a place of signer `j`, only `j`'s encoding is nonzero, since signers' ranks differ. There the sum is a digit times
`2 ^ (11 - b)`, and an error below `2 ^ (10 - b)` rounds away. The digits in base `2 ^ b` rebuild the 256-bit number of the
string, since `b` times the places of a signer is at least 256, and its bytes give the string. All places lie within the lock,
since there are at most 128 signers. -/
noncomputable section
namespace Graupel.Model
open Finset

theorem sum_mod_pow (N B : ℕ) : ∀ n, ∑ t ∈ range n, N / B ^ t % B * B ^ t = N % B ^ n
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by rw [sum_range_succ, sum_mod_pow N B n, pow_succ, Nat.mod_mul]; ring

/-- Digits in base 256: a sum of digits below 256 is below `256 ^ n`, and digit `k` reads back. -/
theorem bytes_sum : ∀ {n : ℕ} (f : Fin n → ℕ), (∀ i, f i < 256) →
    (∑ i, f i * 256 ^ i.val) < 256 ^ n ∧ ∀ k : Fin n, (∑ i, f i * 256 ^ i.val) / 256 ^ k.val % 256 = f k
  | 0, f, _ => ⟨by simp, fun k => k.elim0⟩
  | n + 1, f, hf => by
    obtain ⟨lt, dig⟩ := bytes_sum (fun i : Fin n => f i.castSucc) fun i => hf _
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at lt dig ⊢
    set s := ∑ i : Fin n, f i.castSucc * 256 ^ i.val
    have hl := hf (Fin.last n)
    refine ⟨by rw [pow_succ]; nlinarith, fun k => ?_⟩
    cases k using Fin.lastCases with
    | last =>
      simp only [Fin.val_last]
      rw [Nat.add_mul_div_right _ _ (pow_pos (by norm_num) n), Nat.div_eq_of_lt lt, zero_add, Nat.mod_eq_of_lt hl]
    | cast k =>
      simp only [Fin.val_castSucc]
      have p : (256 : ℕ) ^ n = 256 ^ (n - k.val - 1) * 256 * 256 ^ k.val := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      rw [p, ← mul_assoc, Nat.add_mul_div_right _ _ (pow_pos (by norm_num) _), ← mul_assoc, Nat.add_mul_mod_self_right, dig]

theorem encode_eq (S : Finset Party) (j : Party) (uk : Key) (π : LockPlace) : encodeString S j uk π =
    if π.val / lockOwn #S = #{i ∈ S | i < j} then
      (∑ b, (uk b).val * 256 ^ b.val) / 2 ^ (lockBits #S * (π.val % lockOwn #S)) % 2 ^ lockBits #S * 2 ^ (11 - lockBits #S)
    else 0 := rfl

theorem decode_eq (S : Finset Party) (j : Party) (y : LockPlace → ZMod (2 ^ 11)) (i : Fin 32) : decodeString S j y i =
    .ofNat 256 ((∑ t ∈ range (lockOwn #S), (if h : lockOwn #S * #{k ∈ S | k < j} + t < 64 * 256 then
      (y ⟨_, h⟩ + ((2 ^ (10 - lockBits #S) : ℕ) : ZMod (2 ^ 11))).val / 2 ^ (11 - lockBits #S) else 0) *
        2 ^ (lockBits #S * t)) / 256 ^ i.val % 256) := rfl

/-- The sizes of the lock for up to 128 signers: 4, 3 or 2 bits on 64, 86 or 128 places a signer, all within the lock. -/
theorem shape (T : ℕ) (hT : T ≤ 128) : (lockBits T = 4 ∧ lockOwn T = 64 ∨ lockBits T = 3 ∧ lockOwn T = 86 ∨
    lockBits T = 2 ∧ lockOwn T = 128) ∧ lockOwn T * T ≤ 64 * 256 := by
  unfold lockOwn lockBits; split_ifs <;> omega

theorem rank_lt_rank {S : Finset Party} {i j : Party} (hi : i ∈ S) (h : i < j) :
    #{k ∈ S | k < i} < #{k ∈ S | k < j} := by
  have sub : {k ∈ S | k < i} ⊆ {k ∈ S | k < j} := fun k hk => by
    simp only [mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.trans h⟩
  exact card_lt_card ((ssubset_iff_of_subset sub).2 ⟨i, mem_filter.2 ⟨hi, h⟩, by simp⟩)

theorem rank_lt_card {S : Finset Party} {j : Party} (hj : j ∈ S) : #{k ∈ S | k < j} < #S :=
  card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2 ⟨j, hj, by simp⟩)

theorem rank_inj {S : Finset Party} {i j : Party} (hi : i ∈ S) (hj : j ∈ S)
    (h : #{k ∈ S | k < i} = #{k ∈ S | k < j}) : i = j := by
  rcases lt_trichotomy i j with l | e | g
  · exact absurd h (rank_lt_rank hi l).ne
  · exact e
  · exact absurd h (rank_lt_rank hj g).ne'

/-- At a place of signer `j`, only `j`'s encoding is nonzero. -/
theorem sum_encode {S : Finset Party} {j : Party} (hj : j ∈ S) (uk : Party → Key) (π : LockPlace)
    (hπ : π.val / lockOwn #S = #{k ∈ S | k < j}) :
    ∑ i ∈ S, encodeString S i (uk i) π = encodeString S j (uk j) π := by
  refine sum_eq_single j (fun i hi ne => ?_) (fun h => absurd hj h)
  rw [encode_eq, if_neg]
  exact fun e => ne (rank_inj hi hj (e.symm.trans hπ))

/-- A digit times `2 ^ (11 - b)`, plus an error below `2 ^ (10 - b)`, rounds back to the digit. -/
theorem round_digit (b : ℕ) (hb : b = 2 ∨ b = 3 ∨ b = 4) (d : ℕ) (hd : d < 2 ^ b) (e : ℤ) (he : |e| < 2 ^ (10 - b)) :
    (((((d * 2 ^ (11 - b) : ℕ) : ℤ) + e : ℤ) : ZMod (2 ^ 11)) + ((2 ^ (10 - b) : ℕ) : ZMod (2 ^ 11))).val /
      2 ^ (11 - b) = d := by
  have key : ∀ z : ℤ, 0 ≤ z → z < 2048 → ((z : ZMod (2 ^ 11))).val = z.toNat := by
    intro z h0 h1
    have := ZMod.val_intCast (n := 2 ^ 11) z
    push_cast at this
    rw [Int.emod_eq_of_lt h0 h1] at this
    omega
  rw [show ((((d * 2 ^ (11 - b) : ℕ) : ℤ) + e : ℤ) : ZMod (2 ^ 11)) + ((2 ^ (10 - b) : ℕ) : ZMod (2 ^ 11)) =
    ((((d * 2 ^ (11 - b) : ℕ) : ℤ) + e + ((2 ^ (10 - b) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ 11)) by push_cast; ring]
  rw [abs_lt] at he
  have h0 : 0 ≤ ((d * 2 ^ (11 - b) : ℕ) : ℤ) + e + ((2 ^ (10 - b) : ℕ) : ℤ) := by
    rcases hb with rfl | rfl | rfl <;> norm_num at he ⊢ <;> omega
  have h1 : ((d * 2 ^ (11 - b) : ℕ) : ℤ) + e + ((2 ^ (10 - b) : ℕ) : ℤ) < 2048 := by
    rcases hb with rfl | rfl | rfl <;> norm_num at hd he ⊢ <;> omega
  rw [key _ h0 h1]
  rcases hb with rfl | rfl | rfl <;> norm_num at hd he ⊢ <;> omega

/-- Each signer's string is decoded from the sum of all signers' encodings plus an error below half a step. -/
theorem decodes : Decodes := by
  intro S uk e j hj he
  funext i
  have hS : #S ≤ 128 := (card_le_univ S).trans (by simp)
  obtain ⟨hshape, hfit⟩ := shape #S hS
  have hr := rank_lt_card hj
  obtain ⟨hNlt, hNdig⟩ := bytes_sum (fun c => (uk j c).val) (fun c => (uk j c).2)
  set b := lockBits #S with hbdef
  set own := lockOwn #S with hodef
  set r := #{k ∈ S | k < j} with hrdef
  set N := ∑ c : Fin 32, (uk j c).val * 256 ^ c.val with hN
  have hb : b = 2 ∨ b = 3 ∨ b = 4 := by rcases hshape with h | h | h <;> omega
  have hown : 0 < own := by rcases hshape with h | h | h <;> omega
  have hbig : (256 : ℕ) ^ 32 ≤ (2 ^ b) ^ own := by
    rcases hshape with h | h | h <;> rw [h.1, h.2] <;> norm_num
  have term : ∀ t ∈ range own, (if h : own * r + t < 64 * 256 then
      ((fun π : LockPlace => ((((∑ i ∈ S, encodeString S i (uk i) π : ℕ) : ℤ) + e π : ℤ) : ZMod (2 ^ 11)))
        ⟨_, h⟩ + ((2 ^ (10 - b) : ℕ) : ZMod (2 ^ 11))).val / 2 ^ (11 - b) else 0) * 2 ^ (b * t) =
      N / (2 ^ b) ^ t % 2 ^ b * (2 ^ b) ^ t := by
    intro t ht
    have ht' : t < own := mem_range.1 ht
    have hp : own * r + t < 64 * 256 := by nlinarith
    rw [dif_pos hp, ← pow_mul]
    have hdiv : (own * r + t) / own = r := by rw [Nat.mul_add_div hown, Nat.div_eq_of_lt ht', add_zero]
    have hmod : (own * r + t) % own = t := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht']
    simp only
    rw [sum_encode hj uk ⟨_, hp⟩ hdiv, encode_eq, if_pos hdiv]
    rw [round_digit (lockBits #S) hb _ (Nat.mod_lt _ (by positivity)) _ (he _), ← hbdef, ← hodef, hmod]
  rw [decode_eq, sum_congr rfl term, sum_mod_pow, Nat.mod_eq_of_lt (hNlt.trans_le hbig), hNdig i]
  exact Fin.ext (Nat.mod_eq_of_lt (uk j i).2)
/-- Control: with one signer whose string is 0, an error of exactly half a step at each place turns every digit 0 into 1,
and the first byte decodes to 17. So the bound in `Decodes` cannot be relaxed to half a step. -/
theorem decodes_control : DecodeEdge := by unfold DecodeEdge; decide +kernel
end Graupel.Model
