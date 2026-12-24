import Refine.SeedEngineFirm.Statement.Fields
import Fips204.Witness.Keccak
/-! # The coins of a digest of zeros give one weight in F and one in the ring over p -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Audits
open Rust Refine.SeedEngine Refine.SeedEngine.Batch Fips204.Keccak Fips204.Twin
open Common (Bytes)
set_option maxRecDepth 100000

theorem many_q (t : Tape) : ∀ n i, (∀ j < n, triple t (i + 3 * j) < q) → (manyBelowQ t n i).isSome
  | 0, _, _ => rfl
  | n + 1, i, h => by
    have e : ∃ k, triple t (i + 3 * k) < q := ⟨0, h 0 (by omega)⟩
    have z : Nat.find e = 0 := (Nat.find_eq_zero e).2 (h 0 (by omega))
    simpa [manyBelowQ, belowQ, e, z] using many_q t n (i + 3) fun j hj => by simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm] using h (j + 1) (by omega)
theorem many_p (t : Tape) : ∀ n i, (∀ j < n, double t (i + 2 * j) < 1021) → (manyBelowP t n i).isSome
  | 0, _, _ => rfl
  | n + 1, i, h => by
    have e : ∃ k, double t (i + 2 * k) < 1021 := ⟨0, h 0 (by omega)⟩
    have z : Nat.find e = 0 := (Nat.find_eq_zero e).2 (h 0 (by omega))
    simpa [manyBelowP, belowP, e, z] using many_p t n (i + 2) fun j hj => by simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm] using h (j + 1) (by omega)
def nought : Bytes := List.replicate 64 0
/-- The first block of the coins of class c, as a number. -/
def block (c : ℕ) : ℕ :=
  stream 136 4 (bytepad (encodeString [] ++ encodeString (text "seed-engine/firm-coins")) 136 ++ (nought ++ le 2 0 ++ le 1 c)) 1
theorem coin_val (ring : Ring) {i : ℕ} (h : i < 136) : (coinsOf nought 0 ring i).val = block (classOf ring) / 256 ^ i % 256 := by
  rw [coinsOf, oracle, cshake256, cshake256N, if_neg fun e => absurd e.2 (by decide +kernel)]
  exact sponge_eq 136 (by omega) 4 (by decide) _ 1 i (by omega)
theorem good_q : now (block 1) (fun S => decide (∀ j < 11,
    (S / 256 ^ (3 * j) % 256 + 256 * (S / 256 ^ (3 * j + 1) % 256 + 256 * (S / 256 ^ (3 * j + 2) % 256))) % 2 ^ 23 < 8380417)) = true := by
  rewrite [block, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel
theorem good_p : now (block 2) (fun S => decide (∀ j < 26, (S / 256 ^ (2 * j) % 256 + 256 * (S / 256 ^ (2 * j + 1) % 256)) % 2 ^ 10 < 1021)) = true := by
  rewrite [block, bytepad_fun, encodeString_fun, leftEncode_fun]; decide +kernel
theorem draws_f : (manyBelowQ (coinsOf nought 0 .F) 11 0).isSome := by
  have h := good_q
  rw [now_eq, decide_eq_true_eq] at h
  refine many_q _ _ _ fun j hj => ?_
  have := h j hj
  simp only [triple, Mldsa.read, List.ofFn_succ, List.ofFn_zero, number_cons]
  rw [coin_val _ (by simp; omega), coin_val _ (by simp; omega), coin_val _ (by simp; omega)]
  simpa [number, classOf, q] using this
theorem draws_p : (manyBelowP (coinsOf nought 0 .P26) 26 0).isSome := by
  have h := good_p
  rw [now_eq, decide_eq_true_eq] at h
  refine many_p _ _ _ fun j hj => ?_
  have := h j hj
  simp only [double, Mldsa.read, List.ofFn_succ, List.ofFn_zero, number_cons]
  rw [coin_val _ (by simp; omega), coin_val _ (by simp; omega)]
  simpa [number, classOf] using this

end Refine.SeedEngineFirm.Met.Audits
