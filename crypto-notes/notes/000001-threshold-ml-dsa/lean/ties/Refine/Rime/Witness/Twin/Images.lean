import Refine.Rime.Witness.Twin.Base
import Refine.Mldsa.Abs
import Fips204.Witness.Twin
import Fips204.Statement.Model
/-! # The matrix, images, hashes and phases on natural numbers -/
namespace RimeTwin
open Common Finset Fips204.Twin ShortLived.Packed
open Fips204 (ml65 real toMat integerToBytes)
open Fips204.Pack (number)
open Rime.Encoding (wide)
variable {m n : ℕ}

/-- Element r of the vector mod m that N holds at w bits a value, each plus o. -/
noncomputable def load (m w o N r : ℕ) : ℕ :=
  now (dig (256 * w) N r) fun x => now ((m - 1) * o) fun c => poly m fun k => Nat.add (dig w x k) c
theorem dig_dig (w N r : ℕ) {k : ℕ} (h : k < 256) : dig w (dig (256 * w) N r) k = dig w N (256 * r + k) := by
  rw [dig_eq, dig_eq, dig_eq]
  refine Nat.eq_of_testBit_eq fun z => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c : z < w
  · rw [decide_eq_true (show z + w * k < 256 * w by nlinarith), Bool.true_and]; congr 2; ring
  · simp [c]
theorem is_ints (hm : 0 < m ∧ m ≤ 2 ^ 23) (w o N b : ℕ) :
    Is m n (fun r => load m w o N (b + r)) fun i => (ints n w o N (256 * b) i : ℤ) := fun r => by
  beta_reduce
  rw [load, now_eq, now_eq]
  refine has_poly hm fun k => ?_
  rw [dig_dig _ _ _ k.isLt, ShortLived.Packed.row, ints, finProdFinEquiv_apply_val, Nat.add_eq, show 256 * b + (k.val + 256 * r.val) = 256 * (b + r) + k by ring]
  push_cast
  rw [ShortLived.Packed.minus hm.1]; ring
theorem is_rests (hm : 0 < m ∧ m ≤ 2 ^ 23) (w N : ℕ) : Is m n (load m w 0 N) (rests m n w N) := by
  have := is_ints (n := n) hm w 0 N 0
  simp only [Nat.zero_add] at this
  convert this using 1
  funext i; simp [ints, rests]
/-- The two lists of numbers agree below n. -/
noncomputable def same (n : ℕ) (f g : ℕ → ℕ) : Bool := allN n fun r => Nat.beq (f r) (g r)
theorem same_spec [NeZero m] {f g} {u v : Vec n (ZMod m)} (hu : Is m n f u) (hv : Is m n g v) (h : same n f g = true) : u = v :=
  funext (all_places fun r k => ZMod.val_injective m (by
    have := (hu r).dig k
    rw [Nat.eq_of_beq_eq_true ((allN_iff _).1 h r r.isLt), (hv r).dig k] at this
    exact this.symm))

/-- Passes the matrix on, by its coefficients. -/
noncomputable def matrixT (rho : Bytes) (k : (ℕ → ℕ) → Bool) : Bool := now zetasN fun Z => matrix ml65 rho fun A =>
  tab 30 (fun i => now (inttN Z (A i)) fun a => poly q (dig 24 a)) k
theorem matrixT_spec {rho k} (h : matrixT rho k = true) :
    ∃ B f, Fips204.expandA ml65 real Refine.Mldsa.used rho = some B ∧ IsM f (toMat B) ∧ k f = true := by
  rw [matrixT, now_eq] at h
  obtain ⟨B, hB, h⟩ := matrix_spec h
  rw [tab_eq] at h
  refine ⟨_, _, Fips204.expandA_keeps _ bnd Refine.Mldsa.used (by unfold Fips204.Bound.Le; decide) _ hB, fun r c => ?_, h⟩
  rw [cut_eq _ (by omega), now_eq]
  refine has_poly hq fun j => ?_
  rw [toMat, ← P_getElem _ _ j.isLt, P_intt]
  simp only [M, Fin.getElem_fin, Vector.getElem_ofFn, V_get]
/-- Passes on the image of the pair that N holds. -/
noncomputable def imageT (A : ℕ → ℕ) (w o N : ℕ) (k : (ℕ → ℕ) → Bool) : Bool :=
  tab 5 (fun r => load q w o N (0 + r)) fun x => tab 6 (fun r => add q (app A x r) (load q w o N (5 + r))) k
theorem imageT_eq {fA A} (hA : IsM fA A) (w o N k) : ∃ f, Is q 6 f (image A (pairOf w o N)) ∧ imageT fA w o N k = k f := by
  rw [imageT, tab_eq, tab_eq]
  exact ⟨_, is_cut fun r => (hA.app (is_ints hq w o N 0).cut r).add hq (is_ints hq w o N 5 r), rfl⟩

/-! ## High parts, hashes and bytes of images -/
def t1N (x : ℕ) : ℕ := Nat.div (Nat.add x 4095) 8192
theorem high_eq (t : Vec 6 Fq) (i) : (high t i).val = t1N (t i).val := by
  have l : (t i).val < 8380417 := ZMod.val_lt _
  show _ = ((t i).val + 4095) / 8192
  simp only [high_form, modpm, Fin.val_ofNat]; split_ifs <;> omega
/-- Passes on the first n bytes of SHAKE256 on the l bytes that S holds. -/
noncomputable def hashN (S l n : ℕ) (k : Bytes → Bool) : Bool := now S fun S =>
  now (soakN 136 (l / 136 + 1) (S + 256 ^ l * (31 + 128 * 256 ^ (136 - l % 136 - 1))) 0) fun a =>
    now (out 136 ((n + 135) / 136 - 1) a) fun N => forceB (integerToBytes N n) k
theorem hashN_eq {S l} (x : Bytes) (hS : number x = S) (hl : x.length = l) (n k) : hashN S l n k = k (real.h x n) := by
  rw [← Fips204.Twin.hash_eq x k, Fips204.Twin.hash, hN, stream, ← hS, ← hl]
  simp only [hashN, now_eq, num_eq, len_eq]; rfl
theorem number_bytes (x n : ℕ) : number (integerToBytes x n) = x % 256 ^ n := Fips204.number_digits x n
theorem wide_eq {f t} (h : Is q 6 f t) : wide (.of t) = integerToBytes (packed 23 6 id f) 4416 := by
  rw [← h.packed 23 id, wide]
  exact congrArg (bitPack 23) (funext fun i => Nat.mod_eq_of_lt ((ZMod.val_lt _).trans (by decide)))

/-! ## Cells and phases -/
def cellN (x : ℕ) : ℕ := Nat.mod (Nat.div (Nat.add x (Nat.div x 1024)) 8192) 1024
def phaseN (x : ℕ) : ℕ := Nat.div (Nat.add (Nat.mul x 65536) 4190208) 8380417
/-- N holds the phases of the vector f. -/
noncomputable def phased (f : ℕ → ℕ) (N : ℕ) : Bool := same 6 (fun r => one 65536 phaseN (f r)) (load 65536 16 0 N)
theorem phased_spec {f w N} (hw : Is q 6 f w) (h : phased f N = true) : Rime.phase w = rests (2 ^ 16) 6 16 N :=
  same_spec (m := 65536) (hw.map (by decide) fun _ => rfl) (is_rests (m := 65536) (by decide) _ _) h
theorem is_column {f A} (h : IsM f A) (c : Fin 5) : Is q 6 (fun r => f (5 * r + c)) fun p => A p.divNat c p.modNat := fun r => by
  have e : ShortLived.Packed.row (n := 6) (fun p => A p.divNat c p.modNat) r = A r c :=
    funext fun k => by simp only [ShortLived.Packed.row, (parts r k).1, (parts r k).2]
  rw [e]; exact h r c
end RimeTwin
