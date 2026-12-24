import Rust.Proof.Math.Defs

/-! The lemmas of the Verus module aes::portable. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_first_word (key : Seq u8) (r : Int) (before after : Seq u8) (rc : u8)
    (h1 : 1 ≤ r ∧ r ≤ 10)
    (h2 : Seq.len before = 176)
    (h3 : Seq.len after = 176)
    (h4 : rc = x_pow (asNat (r - 1)))
    (h5 : ∀ (j : Int), 0 ≤ j ∧ j < 16 * r → Seq.index before j = word_byte key j)
    (h6 : ∀ (j : Int), 0 ≤ j ∧ j < 16 * r → Seq.index after j = Seq.index before j)
    (h7 : Seq.index after (16 * r) = Seq.index before (16 * r - 16) ^^^ (sbox (Seq.index before (16 * r - 3)) ^^^ rc))
    (h8 : Seq.index after (16 * r + 1) = Seq.index before (16 * r - 15) ^^^ sbox (Seq.index before (16 * r - 2)))
    (h9 : Seq.index after (16 * r + 2) = Seq.index before (16 * r - 14) ^^^ sbox (Seq.index before (16 * r - 1)))
    (h10 : Seq.index after (16 * r + 3) = Seq.index before (16 * r - 13) ^^^ sbox (Seq.index before (16 * r - 4))) :
    (∀ (j : Int), 0 ≤ j ∧ j < 16 * r + 4 → Seq.index after j = word_byte key j) := by
  let at_ : Int := 16 * r
  let i : Int := 4 * r
  let prev : Seq u8 := key_word key (asNat (i - 1))
  let back : Seq u8 := key_word key (asNat (i - 4))
  let temp : Seq u8 := xor_word (sub_word (rot_word prev)) (rcon (asNat r))
  have h11 : i % 4 = 0 := by omega
  have h12 : i / 4 = r := by omega
  have h13 : key_word key (asNat i) = xor_word back temp := by
    have e : (asNat i : Int) = i := asNat_cast i (by omega)
    have e4 : asNat i / 4 = asNat r := by have := asNat_cast r (by omega); omega
    rw [key_word, if_neg (by omega)]
    simp only [e, e4, if_pos (show asNat i % 4 = 0 by omega)]; rfl
  have h14 : Seq.index prev 0 = Seq.index before (at_ - 4) ∧ Seq.index prev 1 = Seq.index before (at_ - 3) ∧ Seq.index prev 2 = Seq.index before (at_ - 2) ∧ Seq.index prev 3 = Seq.index before (at_ - 1) := by
    have h15 : Seq.index before (at_ - 4) = word_byte key (at_ - 4) := by grind [word_byte]
    have h16 : Seq.index before (at_ - 3) = word_byte key (at_ - 3) := by grind [word_byte]
    have h17 : Seq.index before (at_ - 2) = word_byte key (at_ - 2) := by grind [word_byte]
    have h18 : Seq.index before (at_ - 1) = word_byte key (at_ - 1) := by grind [word_byte]
    have e (k : Int) (h0 : 0 ≤ k) (h : k < 4) : word_byte key (at_ - 4 + k) = Seq.index prev k := by
      rw [word_byte, show (at_ - 4 + k) / 4 = i - 1 by omega, show (at_ - 4 + k) % 4 = k by omega]
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
    grind
  have h19 : Seq.index back 0 = Seq.index before (at_ - 16) ∧ Seq.index back 1 = Seq.index before (at_ - 15) ∧ Seq.index back 2 = Seq.index before (at_ - 14) ∧ Seq.index back 3 = Seq.index before (at_ - 13) := by
    have h20 : Seq.index before (at_ - 16) = word_byte key (at_ - 16) := by grind [word_byte]
    have h21 : Seq.index before (at_ - 15) = word_byte key (at_ - 15) := by grind [word_byte]
    have h22 : Seq.index before (at_ - 14) = word_byte key (at_ - 14) := by grind [word_byte]
    have h23 : Seq.index before (at_ - 13) = word_byte key (at_ - 13) := by grind [word_byte]
    have e (k : Int) (h0 : 0 ≤ k) (h : k < 4) : word_byte key (at_ - 16 + k) = Seq.index back k := by
      rw [word_byte, show (at_ - 16 + k) / 4 = i - 4 by omega, show (at_ - 16 + k) % 4 = k by omega]
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
    grind
  let s1 : u8 := sbox (Seq.index prev 2)
  let s2 : u8 := sbox (Seq.index prev 3)
  let s3 : u8 := sbox (Seq.index prev 0)
  have h24 : (s1 ^^^ 0#8 = s1 ∧ s2 ^^^ 0#8 = s2 ∧ s3 ^^^ 0#8 = s3) := by
    grind
  have h25 : Seq.index temp 0 = sbox (Seq.index prev 1) ^^^ rc := by grind [vd, word_byte]
  have h26 : Seq.index temp 1 = s1 := by grind [vd, word_byte]
  have h27 : Seq.index temp 2 = s2 := by grind [vd, word_byte]
  have h28 : Seq.index temp 3 = s3 := by grind [vd, word_byte]
  have h30 : ∀ (j : Int), 0 ≤ j ∧ j < 16 * r + 4 → Seq.index after j = word_byte key j := by
    intro j h29
    by_cases h31 : at_ ≤ j
    · have h32 : j / 4 = i := by omega
      have h33 : j % 4 = j - at_ := by omega
      have h34 : Seq.index after j = Seq.index back (j - at_) ^^^ Seq.index temp (j - at_) := by
        have : j = at_ ∨ j = at_ + 1 ∨ j = at_ + 2 ∨ j = at_ + 3 := by omega
        rcases this with h | h | h | h <;> subst h <;> grind
      grind [vd, word_byte]
    · have h35 : Seq.index after j = Seq.index before j := by grind [word_byte]
      grind [word_byte]
  assumption

theorem lemma_key_byte (key : Seq u8) (j : Int)
    (h1 : Seq.len key = 16)
    (h2 : 0 ≤ j ∧ j < 16) :
    word_byte key j = Seq.index key j := by
  have h3 : Seq.index (Seq.subrange key (4 * (j / 4)) (4 * (j / 4) + 4)) (j % 4) = Seq.index key j := by grind [word_byte]
  grind [vd, vr, word_byte]

theorem lemma_schedule (key schedule : Seq u8)
    (h1 : Seq.len schedule = 176)
    (h2 : ∀ (j : Int), 0 ≤ j ∧ j < 176 → Seq.index schedule j = word_byte key j) :
    schedule = schedule_128 key := by
  have h3 : schedule = schedule_128 key := by (apply Seq.ext <;> grind [vd, word_byte])
  assumption

theorem lemma_next_byte (key : Seq u8) (j : Int)
    (h1 : 16 ≤ j ∧ j < 176)
    (h2 : j / 4 % 4 ≠ 0) :
    word_byte key j = word_byte key (j - 16) ^^^ word_byte key (j - 4) := by
  let i : Int := j / 4
  have h3 : (j - 4) / 4 = i - 1 ∧ (j - 4) % 4 = j % 4 := by omega
  have h4 : (j - 16) / 4 = i - 4 ∧ (j - 16) % 4 = j % 4 := by omega
  have h5 : key_word key (asNat i) = xor_word (key_word key (asNat (i - 4))) (key_word key (asNat (i - 1))) := by grind [vd, vr, word_byte]
  grind [vd, word_byte]

end FrodoAsm.Verus.Kem
