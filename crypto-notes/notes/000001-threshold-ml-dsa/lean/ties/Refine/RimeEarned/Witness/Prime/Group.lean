import Refine.RimeEarned.Witness.Prime.Desk
import Refine.RimeEarned.Witness.Session.Group
/-! # The group at row 13 and thirteen of its nineteen parties -/
noncomputable section
namespace Refine.RimeEarned.Prime
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Plain Witness
set_option maxRecDepth 100000

def grp : Group := ⟨thirteen, Z 64, Z 64, .replicate _ (zero _), Z 2592, Z 64, 0, []⟩
/-- The rest is zero, and the share for a set S is s S at each place. -/
def party (own : Bytes) (pair : ℕ → Bytes) (s : ℕ → ℤ) (i : ℕ) : Signer := ⟨grp, i, own, pair, fun S => some ⟨0, fun _ => s S⟩⟩
theorem toy_sized : Sized toy := ⟨Witness.toy_sized.1, Witness.toy_sized.2, Witness.toy_sized.3, Witness.toy_sized.4, Witness.toy_sized.5⟩
theorem thirteen_mem : thirteen ∈ rows := List.getElem_mem _
theorem members_eq : ∀ l < 13, (grp.ρ.members 8191)[l]! = l ∧ l ∈ grp.ρ.members 8191 := by decide +kernel
theorem quorum : grp.ρ.Quorum 8191 := ⟨by decide +kernel, by decide +kernel⟩
variable [rime_earned.Ext]

/-! ## On the specification -/
theorem bare : Bare grp where
  toFair := fair
  gid := rfl
  A := rfl
  pk := rfl
  lenA := encA_length thirteen_mem (List.length_replicate ..)
  decA := decA_encA thirteen_mem ⟨List.length_replicate .., fun p _ => by
    have := ((rows_sizes _ thirteen_mem).grid (p % grp.ρ.nP)).1
    rw [at_zeros]; exact lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul_left 16 this)⟩
  lenB := encB_length thirteen_mem (List.length_replicate ..)
  decB := decB_encB thirteen_mem ⟨List.length_replicate .., fun e h => by rw [List.eq_of_mem_replicate h]; decide⟩
theorem party_ok {own pair s} (hs : s 8191 = 25) {l : ℕ} (hl : l < 13) : Party (party own pair s l) :=
  ⟨bare, quorum, (members_eq l hl).2, by simp only [party, hs]; rfl⟩
theorem ask_short (k : ℕ) (hk : 3 ≤ k) : (ask grp k).length < 2 ^ 31 := by
  have l : grp.ρ.lenB ≤ 256 := (rows_sizes _ thirteen_mem).len.2
  have t : grp.ρ.T = 13 := rfl
  rw [ask_length]
  unfold body
  split <;> simp only [List.length_append, Z_length, sixteen_length, bare.lenB, List.length_cons, List.length_nil] <;> omega
theorem reply_short (k : ℕ) : (reply grp k).length ≤ 2 ^ 32 - 1 := by
  have l : grp.ρ.lenA ≤ 2432 ∧ grp.ρ.lenB ≤ 256 := (rows_sizes _ thirteen_mem).len
  have t : grp.ρ.T = 13 := rfl
  have := answer_length
  unfold reply rest
  split <;> simp only [List.length_append, Z_length, sixteen_length, bare.lenA, bare.lenB, List.length_cons, List.length_nil] <;> omega

/-! ## In the code's types -/
theorem group_exists : ∃ x, IsGroup x grp := zero_group 13#u8 (m := 0) rfl (by decide +kernel) rfl
end Refine.RimeEarned.Prime
