import Refine.MoulinUnaided.Proof.WireCode
/-! # The calls of Hash, G and PRF -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
variable [X : Ext]
/-- The code's Hash, G and PRF answer as O. -/
structure Answers (O : Calls) : Prop where
  hash : ∀ s ps, moulin_core.hash.hash s ps ⦃ d => bytes d.val = List.ofFn (O.hash (bytes s.val) (parts ps.val)) ⦄
  owned : ∀ s ps, moulin_core.hash.hash_owned s ps ⦃ d => bytes d.val = List.ofFn (O.hash (bytes s.val) (owned ps.val)) ⦄
  g : ∀ s ps, moulin_core.hash.g s ps ⦃ r => Yields r (O.g (bytes s.val) (parts ps.val)) ⦄
  prf : ∀ k s ps, moulin_core.hash.prf k s ps ⦃ r => Yields r (O.prf (bytes k.val) (bytes s.val) (parts ps.val)) ⦄
  under : ∀ k s ps, moulin_core.hash.g_under k s ps ⦃ r => Yields r (O.g (bytes s.val) (bytes k.val :: parts ps.val)) ⦄
  g_eq : ∀ s ps, moulin_core.hash.g s ps = ok (moulin_core.hash.opened 136#usize (O.g (bytes s.val) (parts ps.val)))
  prf_eq : ∀ k s ps, moulin_core.hash.prf k s ps =
    ok (moulin_core.hash.opened 136#usize (O.prf (bytes k.val) (bytes s.val) (parts ps.val)))
omit X in
theorem encode_eq (ps : List Bytes) : encode ps = moulin_core.encoded ps := by
  refine List.flatMap_congr fun p _ => ?_
  have : ∀ x, max 1 (Nat.clog 256 (x + 1)) = x.log2 / 8 + 1 := fun x => by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    have a := Nat.lt_log2_self (n := x)
    have b := Nat.log2_self_le (n := x) hx.ne'
    have e k : 256 ^ k = 2 ^ (8 * k) := by rw [pow_mul]; rfl
    have c : Nat.clog 256 (x + 1) = x.log2 / 8 + 1 := le_antisymm
      ((Nat.clog_le_iff_le_pow (by norm_num)).2 (by rw [e]; exact a.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))))
      ((Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by
        rw [e]; exact Nat.lt_succ_of_le ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans b)))
    omega
  simp only [leftEncode, this, le_eq, List.cons_append, Fips204.Keccak.encodeString_log2]; rfl
omit X in
theorem yields_opened (f) : Yields (moulin_core.hash.opened 136#usize f) f :=
  ⟨by simp [moulin_core.hash.opened], by simp [moulin_core.hash.opened], by funext i; simp [moulin_core.hash.opened]⟩
omit X in
theorem label_eq (s : Str) : moulin_core.hash.labelled s = ascii "moulin-" ++ bytes s.val := rfl
omit X in
theorem bytes_arr (f : Fin 64 → Fin 256) : bytes (arr 64#usize f).val = List.ofFn f := by
  simp only [arr, Array.from_val, bytes_unbytes]; rfl
theorem answers : Answers calls where
  hash s ps := (spec_ok _).2 (by simp only [calls, encode_eq, ← label_eq]; exact bytes_arr _)
  owned s ps := (spec_ok _).2 (by simp only [calls, encode_eq, ← label_eq]; exact bytes_arr _)
  g s ps := (spec_ok _).2 (by simp only [calls, encode_eq, ← label_eq]; exact yields_opened _)
  prf k s ps := (spec_ok _).2 (by simp only [calls, encode_eq, ← label_eq]; exact yields_opened _)
  under k s ps := (spec_ok _).2 (by simp only [calls, encode_eq, ← label_eq]; exact yields_opened _)
  g_eq s ps := by simp only [calls, encode_eq, ← label_eq]; rfl
  prf_eq k s ps := by simp only [calls, encode_eq, ← label_eq]; rfl
end Refine.MoulinUnaided.Wire
