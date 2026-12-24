import Refine.SeedEngineFirm.Statement.Account
import Refine.SeedEngine.Proof.Images
import Refine.SeedEngine.Proof.K.Basic
import Fips204.Witness.Keccak
/-! # The weight of a star from the coins of one statement -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Sheets
open Rust Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Fips204.Keccak Fips204.Twin
open Common (Bytes)
set_option maxRecDepth 100000

/-- The first block of a hash, as a number. -/
def hashed (label : String) (x : Bytes) : ℕ := stream 136 4 (bytepad (encodeString [] ++ encodeString (text label)) 136 ++ x) 1
theorem oracle_val {label : String} (h : text label ≠ []) (x) {i : ℕ} (hi : i < 136) : (oracle label x i).val = hashed label x / 256 ^ i % 256 := by
  rw [oracle, cshake256, cshake256N, if_neg fun e => h e.2]
  exact sponge_eq 136 (by omega) 4 (by decide) _ 1 i (by omega)
theorem digest_eq {label : String} (h : text label ≠ []) (x) : digest label x = le 64 (hashed label x) := by
  have l : (digest label x).length = 64 := List.length_ofFn
  refine List.ext_getElem (by simp [l]) fun i hi _ => Fin.ext ?_
  simp only [digest, Mldsa.read, le, List.getElem_ofFn, List.getElem_map, List.getElem_range, Nat.zero_add, oracle_val h x (by omega : i < 136), Fin.val_ofNat]
/-- The statement on prover 0 under this kid, with no names and these values, and the first block of the coins after an empty part. -/
def values : Bytes := le 32 1 ++ pack 17 [1, 0, 0, 0]
def kid : Bytes := le 64 3
def firstCoins : ℕ := now (hashed "seed-engine/firm-rows" []) fun a =>
  now (hashed "seed-engine/firm-statement" (kid ++ le 1 0 ++ le 64 a ++ le 4 0 ++ values)) fun b =>
    now (hashed "seed-engine/firm-account" (le 64 b)) fun c => hashed "seed-engine/firm-account-coins" (le 64 c)
theorem even : firstCoins / 256 ^ 32 % 256 % 2 = 0 := by
  rewrite [firstCoins, show hashed = fun label x => stream 136 4 (bytepad (encodeString [] ++ encodeString (text label)) 136 ++ x) 1 from rfl,
    bytepad_fun, encodeString_fun, leftEncode_fun]
  decide +kernel
/-- An element whose first coefficient is even is not one modulo 2. -/
theorem unit_of_even {t : Tape} (h : (t 32).val % 2 = 0) : IsUnit (1 + (SeedEngineFirm.drawn 17 t 1 32).getD 0 0 ^ 256) := by
  have p : 1 ≤ 17 := by norm_num
  rw [unit_L p, map_add, map_one, map_pow, show ∀ y : K, 1 + y ^ 256 = (1 + y) ^ 2 ^ 8 from fun y => by rw [add_pow_char_pow, one_pow]; rfl]
  refine ((unit_K.2 fun e => ?_).pow _).ne_zero
  rw [CharTwo.add_eq_zero, show (SeedEngineFirm.drawn 17 t 1 32).getD 0 0 = along (genL 17) 256 _ from rfl, redL_along, ← digits_one gen] at e
  have := congrArg (·.testBit 0) (digits_gen_inj (by norm_num) (Nat.ofBits_lt_two_pow _) e)
  simp only [Nat.testBit_ofBits_lt _ _ (by norm_num : 0 < 256)] at this
  rw [show Mldsa.read t (32 + 704 * 0) 704 = t 32 :: _ from List.ofFn_succ, number_cons] at this
  generalize number _ = n at this
  rw [show (split 22 256 ((t 32).val + 256 * n))[0]! = ((t 32).val + 256 * n) / 2 ^ (22 * 0) % 2 ^ 22 from rfl] at this
  simp at this
  omega
theorem good_weight {p : Page} (j : p.j = 0) (n : p.named = []) (v : constantBytes p.book = values) :
    IsUnit (1 + (SeedEngineFirm.drawn 17 (coinsAfter (nextDigest (statementOf kid [] p) [])) 1 32).getD 0 0 ^ 256) := by
  refine unit_of_even ?_
  have := even
  simp only [firstCoins, now_eq] at this
  rw [coinsAfter, oracle_val (by decide +kernel) _ (by norm_num), nextDigest, statementOf, rowsName, digest_eq (by decide +kernel), digest_eq (by decide +kernel),
    digest_eq (by decide +kernel), j, n, v]
  simpa only [List.append_nil, List.length_nil] using this

end Refine.SeedEngineFirm.Met.Sheets
