import Fips204.Witness.Keccak
import Refine.MoulinCore.Proof.Sponge.Base
import Refine.MoulinCore.Statement.Met
import Shared.Ntt.Product
open Common.ExpandA Shared.Games
/-! # Values of the standard functions, as the kernel computes them -/
namespace Refine.MoulinCore
open Fips204 Fips204.Keccak Fips204.Twin Refine.Moulin Refine.Moulin.Fips Refine.MoulinCore.Keccak
open moulin_core (Xof)

theorem first_eq (r : ℕ) (hr : 8 ≤ r ∧ r ≤ 200) (d : Fin 256) (hd : d.val < 128) (x : Bytes) :
    Xof.first (sponge r d x) 8 = now (Twin.stream r d x 1) fun S => (List.range 8).map fun i => .ofNat 256 (S / 256 ^ i) := by
  rw [now_eq]
  refine List.map_congr_left fun i hi => Fin.ext ?_
  have := List.mem_range.1 hi
  exact sponge_eq r (by omega) d hd x 1 i (by omega)
theorem answers : Answers := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (List.ofFn (standard.hash [])).take 8 = Xof.first (sponge 72 6 []) 8 by
      rw [Keccak.sponged.met.1 []]; simp [sha3, Xof.first, List.range_succ], first_eq _ (by decide) _ (by decide)]
    decide +kernel
  · exact (congrArg (fun f : Bytes → ℕ → Fin 256 => Xof.first (f []) 8) shake128_form).trans ((first_eq 168 (by decide) _ (by decide) _).trans (by decide +kernel))
  · exact (congrArg (fun f : Bytes → ℕ → Fin 256 => Xof.first (f []) 8) shake256_form).trans ((first_eq 136 (by decide) _ (by decide) _).trans (by decide +kernel))
  · rw [show standard.g = cshake256 from rfl, cshake256, cshake256N, if_neg (by decide), first_eq _ (by decide) _ (by decide),
      Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun, Fips204.Keccak.leftEncode_fun]
    decide +kernel
  · rw [show standard.prf = fun k s y => kmacXof256 k y s from rfl]
    beta_reduce
    rw [kmacXof256, cshake256N, if_neg (by decide), first_eq _ (by decide) _ (by decide), Fips204.Keccak.bytepad_fun, Fips204.Keccak.encodeString_fun,
      Fips204.Keccak.leftEncode_fun, Fips204.Keccak.rightEncode_fun]; decide +kernel

/-- The first 280 triples of bytes of SHAKE128 hold 256 values under q. -/
noncomputable def long (M : Bytes) : Bool := now (gN M 5) fun S => Nat.ble 256 ((List.range 280).countP fun j =>
  Nat.blt (S / 256 ^ (3 * j) % 256 + 2 ^ 8 * (S / 256 ^ (3 * j + 1) % 256) + 2 ^ 16 * (S / 256 ^ (3 * j + 2) % 256 % 128)) 8380417)
theorem of_long {M : Bytes} (h : long M = true) : 256 ≤ (Common.ExpandA.taken fun i => shake128 M i).length := by
  rw [long, now_eq, Nat.ble_eq] at h
  refine h.trans ?_
  have e : List.finRange 448 = (List.range 448).map (Fin.ofNat 448) := by decide +kernel
  rw [Common.ExpandA.taken, ← List.countP_eq_length_filter, e, List.countP_map, show List.range 448 = List.range (280 + 168) from rfl,
    List.range_add, List.countP_append]
  refine (List.countP_congr fun j hj => ?_).le.trans (Nat.le_add_right ..)
  have hj := List.mem_range.1 hj
  have b (e : ℕ) (he : e < 3) := sponge_eq 168 (by decide) 0x1F (by decide) M 5 (3 * j + e) (by omega)
  rw [gN, ← b 1 (by decide), ← b 2 (by decide), ← Nat.add_zero (3 * j), ← b 0 (by decide)]
  simp only [Function.comp, triple, byte, shake128, Fin.val_ofNat, Nat.mod_eq_of_lt (show j < 448 by omega),
    Nat.blt_eq, decide_eq_true_eq]
  rfl
theorem long_zero : ∀ r s, long (entryInput 0 r s) = true := by decide +kernel
theorem expands_met : ExpandsMet :=
  ⟨fun r s => Rust.Ntt.intt (rej fun i => shake128 (entryInput 0 r s) i), fun r s =>
    ⟨_, fun _ => rfl, of_long (long_zero r s), (Rust.Ntt.ntt_intt _).symm⟩⟩
end Refine.MoulinCore
