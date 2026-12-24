import Sylvanite.Proof.Math.Tokens.Bytes
/-! Base64 is injective, and the loose decoder of b64.rs inverts it. -/
namespace Sylvanite.Tok

/-- The value of a character, 0 outside the alphabet. -/
def b64Value (c : Byte) : ℕ :=
  let x := c.toNat
  if 65 ≤ x ∧ x ≤ 90 then x - 65 else if 97 ≤ x ∧ x ≤ 122 then x - 71 else if 48 ≤ x ∧ x ≤ 57 then x + 4
  else if x = 45 then 62 else if x = 95 then 63 else 0

def looseGroup (a b c d : Byte) : Bytes :=
  let x := b64Value a * 2 ^ 18 + b64Value b * 2 ^ 12 + b64Value c * 2 ^ 6 + b64Value d
  [BitVec.ofNat 8 (x / 2 ^ 16), BitVec.ofNat 8 (x / 2 ^ 8), BitVec.ofNat 8 x]

def loose : Bytes → Bytes
  | a :: b :: c :: d :: r => looseGroup a b c d ++ loose r
  | _ => []

def pads (s : Bytes) : ℕ :=
  if s.length < 4 then 0 else if s[s.length - 2]! = 61 then 2 else if s[s.length - 1]! = 61 then 1 else 0

theorem value_lt : ∀ c, b64Value c < 64 := by decide +kernel

theorem value_digit' : ∀ x < 64, b64Value (b64Digit x) = x ∧ b64Digit x ≠ 61 := by decide +kernel

theorem digit_mod (x : ℕ) : b64Digit (x % 64) = b64Digit x := by simp [b64Digit]

theorem value_digit (x : ℕ) : b64Value (b64Digit x) = x % 64 := by
  rw [← digit_mod]; exact (value_digit' _ (Nat.mod_lt _ (by decide))).1

theorem digit_ne (x : ℕ) : ¬ b64Digit x = 61#8 := by
  rw [← digit_mod]; exact (value_digit' _ (Nat.mod_lt _ (by decide))).2

theorem value_pad : b64Value 61 = 0 := by decide

theorem length_b64 (b : Bytes) : (b64 b).length = 4 * ((b.length + 2) / 3) := by
  fun_induction b64 b <;> simp_all [b64Group]
  omega

theorem length_loose (s : Bytes) : (loose s).length = 3 * (s.length / 4) := by
  fun_induction loose s with
  | case1 a b c d r ih => simp [looseGroup, ih]; omega
  | case2 s h =>
    match s, h with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simp
    | a :: b :: c :: d :: r, h => exact absurd rfl (h a b c d r)

private theorem byte_eq {n : ℕ} {a : Byte} (h : n % 256 = a.toNat) : BitVec.ofNat 8 n = a :=
  BitVec.eq_of_toNat_eq (by simpa using h)

/-- The loose decoder returns the bytes, then zeros for the padding. -/
theorem loose_b64 (b : Bytes) : loose (b64 b) = b ++ List.replicate ((3 - b.length % 3) % 3) 0 := by
  fun_induction b64 b with
  | case1 a b c r ih =>
    have := a.isLt; have := b.isLt; have := c.isLt
    simp only [b64Group, List.cons_append, List.nil_append, loose, looseGroup, value_digit, ih, List.length_cons,
      List.cons.injEq]
    refine ⟨byte_eq (by omega), byte_eq (by omega), byte_eq (by omega), ?_⟩
    congr 3; omega
  | case2 a b =>
    have := a.isLt; have := b.isLt
    simp only [b64Group, List.take, List.cons_append, List.nil_append, loose, looseGroup, value_digit, value_pad,
      List.length_cons, List.length_nil, List.replicate, List.cons.injEq, List.append_nil]
    exact ⟨byte_eq (by simp; omega), byte_eq (by simp; omega), byte_eq (by simp; omega), trivial⟩
  | case3 a =>
    have := a.isLt
    simp only [b64Group, List.take, List.cons_append, List.nil_append, loose, looseGroup, value_digit, value_pad,
      List.length_cons, List.length_nil, List.replicate, List.cons.injEq, List.append_nil]
    exact ⟨byte_eq (by simp; omega), byte_eq (by simp; omega), byte_eq (by simp; omega), trivial⟩
  | case4 => rfl

theorem pads_b64 (b : Bytes) : pads (b64 b) = (3 - b.length % 3) % 3 := by
  fun_induction b64 b with
  | case1 a b c r ih =>
    rw [show (a :: b :: c :: r).length % 3 = r.length % 3 by simp; omega, ← ih]
    have hl := length_b64 r
    by_cases h : r = []
    · subst h; simp [pads, b64, b64Group, digit_ne]
    · have : 0 < r.length := List.length_pos_iff.2 h
      obtain ⟨k, hk⟩ : ∃ k, (b64 r).length = k + 4 := ⟨(b64 r).length - 4, by omega⟩
      simp [pads, b64Group, hk]
  | case2 a b => simp [pads, b64Group, digit_ne]
  | case3 a => simp [pads, b64Group]
  | case4 => rfl

/-- What the decoder computes before it compares. -/
def guess (s : Bytes) : Bytes := (loose s).take ((loose s).length - pads s)

theorem guess_b64 (b : Bytes) : guess (b64 b) = b := by
  simp [guess, loose_b64, pads_b64]

theorem b64_injective : Function.Injective b64 := fun a b h => by rw [← guess_b64 a, h, guess_b64]

end Sylvanite.Tok
