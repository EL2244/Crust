import Sylvanite.Proof.Math.Tokens.Base64
import Sylvanite.Proof.Math.Tokens.Bytes
/-! The characters of base64url and decimal text. -/
namespace Sylvanite.Tok

/-- Printable ASCII other than space, comma, quote and backslash. -/
def Safe (c : Byte) : Prop := 32 < c.toNat ∧ c.toNat < 127 ∧ c ≠ 44#8 ∧ c ≠ 34#8 ∧ c ≠ 92#8

instance (c : Byte) : Decidable (Safe c) := by unfold Safe; infer_instance

theorem safe_b64Digit (x : ℕ) : Safe (b64Digit x) := by
  have : ∀ y < 64, Safe (ascii "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_")[y]! := by
    decide +kernel
  exact this _ (Nat.mod_lt _ (by decide))

theorem safe_b64Group (a b c : Byte) : ∀ x ∈ b64Group a b c, Safe x := by
  simp [b64Group, safe_b64Digit]

theorem safe_b64 : ∀ (b : Bytes), ∀ c ∈ b64 b, Safe c
  | a :: b :: c :: r => fun x hx => (List.mem_append.1 hx).elim (safe_b64Group _ _ _ x) (safe_b64 r x)
  | [a, b] => fun x hx => (List.mem_append.1 hx).elim (fun h => safe_b64Group _ _ _ x (List.mem_of_mem_take h))
      fun h => by rw [List.mem_singleton.1 h]; decide
  | [a] => fun x hx => (List.mem_append.1 hx).elim (fun h => safe_b64Group _ _ _ x (List.mem_of_mem_take h))
      fun h => (by decide : ∀ x ∈ [61, 61], Safe x) x h
  | [] => nofun

theorem digit_toNat {d : ℕ} (h : d < 10) : (BitVec.ofNat 8 (48 + d)).toNat = 48 + d := by
  rw [BitVec.toNat_ofNat]; omega

theorem digit_decimal (x : ℕ) : ∀ c ∈ decimal x, 48 ≤ c.toNat ∧ c.toNat ≤ 57 := (decimal_spec x).2.1

theorem safe_decimal (x : ℕ) : ∀ c ∈ decimal x, Safe c := fun c hc => by
  have := digit_decimal x c hc
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> (rintro rfl; simp at this)

/-- The text is "0" or has no leading zero. -/
theorem decimal_head (x : ℕ) : decimal x = [48] ∨ ∃ c r, decimal x = c :: r ∧ c.toNat ≠ 48 := by
  unfold decimal
  split_ifs with h
  · exact .inl rfl
  · have hn : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 h
    have hl := Nat.getLast_digit_ne_zero 10 h
    have hb := Nat.digits_lt_base (b := 10) (by decide) (List.getLast_mem hn)
    refine .inr ⟨_, _, by rw [← List.dropLast_append_getLast hn, List.reverse_append]; rfl, ?_⟩
    rw [digit_toNat hb]; omega

end Sylvanite.Tok
