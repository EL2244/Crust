import Rust.Proof.Math.Division

/-! The parameters as numbers. -/

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem facts (set : ParamSet) (p : Params) (h : p = params set) :
    p.n_hat = 8 ∧ p.len_a = 128 ∧ ct_len p = packed_len p + c2_len p + p.len_salt / 8 ∧
    pk_len p = 16 + packed_len p ∧ sk_len p = p.len_sec / 8 + pk_len p + 16 * p.n + p.len_sec / 8 ∧
    seed_len p = p.len_sec / 8 + p.len_se / 8 + 16 ∧
    (set.level = .N640 ∧ p.n = 640 ∧ p.log_q = 15 ∧ p.b = 2 ∧ q p = 32768 ∧ p.len_sec = 128 ∧ packed_len p = 9600 ∧ c2_len p = 120 ∨
     set.level = .N976 ∧ p.n = 976 ∧ p.log_q = 16 ∧ p.b = 3 ∧ q p = 65536 ∧ p.len_sec = 192 ∧ packed_len p = 15616 ∧ c2_len p = 128 ∨
     set.level = .N1344 ∧ p.n = 1344 ∧ p.log_q = 16 ∧ p.b = 4 ∧ q p = 65536 ∧ p.len_sec = 256 ∧ packed_len p = 21504 ∧ c2_len p = 128) := by
  subst h
  obtain ⟨l, g, e⟩ := set
  simp only [q, pow2_eq, ct_len, pk_len, sk_len, seed_len, packed_len, c2_len]
  cases l <;> simp only [params, column] <;> simp <;> omega

theorem q_of_set (set : ParamSet) : q (params set) = 32768 ∨ q (params set) = 65536 := by
  have := facts set _ rfl; omega

theorem n_hat_is_8 (set : ParamSet) : (params set).n_hat = 8 := (facts set _ rfl).1

theorem cut_of_add {α : Type} (a b : Seq α) {n : Nat} (h : Seq.len a = n) : cut (Seq.add a b) n = (a, b) := by
  subst h
  simp [cut, Seq.take, Seq.skip, Seq.subrange, Seq.add, Seq.len]
  rw [List.take_of_length_le (by simp; omega)]; simp

omit [Unspecified] in
theorem add_assoc' {α : Type} (a b c : Seq α) : Seq.add (Seq.add a b) c = Seq.add a (Seq.add b c) :=
  List.append_assoc ..

theorem len_cut {α : Type} (a : Seq α) {n : Nat} (h : n ≤ Seq.len a) : Seq.len (cut a n).1 = n := by
  have := Seq.len_subrange a 0 n (by omega) (by omega) (by omega)
  simp only [cut, Seq.take]; omega

theorem bit_of_nat (x : Int) (k : Nat) : bit x k = x / 2 ^ k % 2 := by
  rw [bit, asNat_natCast, pow2_eq, div_ne (by positivity)]; push_cast; rfl

theorem bit_le_one (x k : Int) : 0 ≤ bit x k ∧ bit x k ≤ 1 := by unfold bit; omega

set_option hygiene false in
/-- Splits on the level, with `hf : facts set p _` in the context, and ends by arithmetic. -/
macro "by_level" : tactic => `(tactic|
  (rcases hf.2.2.2.2.2.2 with ⟨hl, hf'⟩ | ⟨hl, hf'⟩ | ⟨hl, hf'⟩ <;>
    simp +zetaDelta only [times_b, column, hl] at * <;> omega))

end FrodoAsm.Verus.Kem
