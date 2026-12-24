import Refine.Rime.Witness.Twin.Images
import Refine.Ogive.Witness.Worked.Values
/-! # The key and the opened sum on natural numbers -/
namespace Refine.Ogive.Witness.Worked
open Common RimeTwin Fips204.Twin ShortLived.Packed
open Fips204 (real integerToBytes)
open Rime (cellOf openSum phases Wrap)
open Fips204.Pack (number_append)

/-- The images of the pieces sum to the key, and μ is the hash of the context and the message under the public key. -/
noncomputable def keys (A : ℕ → ℕ) (v : Dealt) (ctx msg : Bytes) : Bool :=
  imageT A 4 4 v.piece1 fun t₁ => imageT A 4 4 v.piece2 fun t₂ => tab 6 (fun r => add q (t₁ r) (t₂ r)) fun t =>
  same 6 t (load q 23 0 v.sum) && Nat.beq (len v.rho) 32 &&
  hashN (num v.rho + 256 ^ 32 * (packed 10 6 t1N t % 256 ^ 1920)) 1952 64 fun tr =>
    hash (tr ++ Rime.format ctx msg) 64 fun x => decide (x = v.mu)
/-- What keys shows. -/
def Keyed (A : Mat) (v : Dealt) (ctx msg : Bytes) : Prop :=
  let t₁ := image A (pieceOf v.piece1); let t₂ := image A (pieceOf v.piece2)
  let pk := v.rho ++ bitPack 10 fun i => (high (t₁ + t₂) i).val
  t₁ + t₂ = rests q 6 23 v.sum ∧ real.h (real.h pk 64 ++ Rime.format ctx msg) 64 = v.mu
theorem keys_spec {fA A v ctx msg} (hA : IsM fA A) (h : keys fA v ctx msg = true) : Keyed A v ctx msg := by
  obtain ⟨f₁, h₁, e⟩ := imageT_eq hA 4 4 v.piece1 _; rw [keys, e] at h; clear e
  obtain ⟨f₂, h₂, e⟩ := imageT_eq hA 4 4 v.piece2 _; rw [e, tab_eq] at h; clear e
  have ht := (h₁.add hq h₂).cut
  simp only [Bool.and_eq_true, Nat.beq_eq, len_eq, num_eq] at h
  obtain ⟨⟨a, l₂⟩, c⟩ := h
  have l (x n) : (integerToBytes x n).length = n := by simp [integerToBytes]
  simp only [Keyed, pieceOf, high_eq]
  rw [ht.packed 10 t1N]
  generalize packed 10 6 t1N _ = x at *
  rw [hashN_eq (v.rho ++ integerToBytes x 1920) (by rw [number_append, number_bytes, l₂]) (by rw [List.length_append, l, l₂])] at c
  simp only [Fips204.Twin.hash_eq, decide_eq_true_eq] at c
  exact ⟨same_spec ht (is_rests hq _ _) a, c⟩

/-- The opened sum at one place, from the values x and y of the two images. -/
def openN (x y : ℕ) : ℕ := Nat.div (Nat.mul (Nat.add (Nat.mul 2 (Nat.mod (Nat.add (cellN x) (cellN y)) 1024)) 2) 8380417) 2048
/-- The cells of the two nonces open to the phases that the attempt names. -/
noncomputable def opens (A : ℕ → ℕ) (v : Dealt) (y : Try) : Bool :=
  imageT A 20 524288 y.nonce1 fun w₁ => imageT A 20 524288 y.nonce2 fun w₂ => phased (fun r => two q openN (w₁ r) (w₂ r)) y.opened &&
    phased (fun r => A (5 * r + 0)) v.column0 && phased (fun r => A (5 * r + 1)) v.column1
/-- What opens shows. -/
def Opens (A : Mat) (v : Dealt) (y : Try) : Prop :=
  phases A (openSum 2 ((cellOf (image A (nonceOf y.nonce1))).wrap + (cellOf (image A (nonceOf y.nonce2))).wrap : Wrap 1)) =
    phasesOf y.opened v.column0 v.column1
theorem opens_spec {fA A v y} (hA : IsM fA A) (h : opens fA v y = true) : Opens A v y := by
  obtain ⟨f₁, h₁, e⟩ := imageT_eq hA 20 524288 y.nonce1 _; rw [opens, e] at h; clear e
  obtain ⟨f₂, h₂, e⟩ := imageT_eq hA 20 524288 y.nonce2 _; rw [e, Bool.and_eq_true, Bool.and_eq_true] at h; clear e
  have b : 2 ^ Rime.bits 1 = 1024 := by decide +kernel
  have v (x y : ℕ) : ((x : ZMod (2 ^ Rime.bits 1)) + y).val = (x + y) % 1024 := by rw [← Nat.cast_add, ZMod.val_natCast, b]
  rw [Opens, phases, phasesOf, phased_spec (is_column hA 0) h.1.2, phased_spec (is_column hA 1) h.2,
    phased_spec (h₁.zip hq h₂ fun i => ?_) h.1.1]
  simp only [openSum, Pi.add_apply, Rime.High.wrap, v]
  rfl
end Refine.Ogive.Witness.Worked
