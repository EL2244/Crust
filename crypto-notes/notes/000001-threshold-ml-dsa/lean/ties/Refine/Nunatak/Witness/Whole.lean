import Refine.Nunatak.Proof.ValuesHash
import Fips204.Witness.Check
/-! # One key and message under the real hashes

On the seed ρ = 0, ExpandA ends within its bound. With the key s = 0, the empty context and message, and w₁ = 0, the challenge
that SHAKE256 gives has its 49 coefficients. The kernel runs the twins of Fips204.Witness. -/
noncomputable section
namespace Refine.Nunatak.Witness
open Common _root_.Nunatak _root_.Nunatak.Protocol Fips204.Twin
set_option maxRecDepth 100000

theorem matrix_check : matrix Fips204.ml65 (List.replicate 32 0) (fun _ => true) = true := by decide +kernel
theorem ball_check : (hash (List.replicate 1952 0) 64 fun tr => hash (tr ++ [0, 0]) 64 fun mu =>
    hash (mu ++ List.replicate 768 0) 48 fun ct => ball Fips204.ml65 zetasN ct fun _ => true) = true := by decide +kernel
theorem bnd_used : bnd.Le Mldsa.used := by simp [Fips204.Bound.Le, bnd, Mldsa.used]
theorem seed_zero : (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (.ofFn (0 : Rho))).isSome := by
  obtain ⟨A, e, -⟩ := matrix_spec matrix_check
  rw [show List.ofFn (0 : Rho) = List.replicate 32 0 from List.ofFn_const 32 0,
    show Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used _ = _ from Fips204.expandA_keeps _ _ _ bnd_used _ e]
  rfl
theorem bitPack_zero {n : ℕ} (b : ℕ) : bitPack (n := n) b (fun _ => 0) = List.replicate (n * b / 8) 0 := by
  simp [bitPack, List.ofFn_const]
theorem whole_zero (A : Mat) : Whole (cOf H (muOf (0, A) 0 [0, 0]) 0) := by
  have e := ball_check
  rw [hash_eq, hash_eq, hash_eq] at e
  obtain ⟨c, -, e, -⟩ := ball_spec e
  replace e := Fips204.sampleInBall_keeps _ _ _ bnd_used _ e
  have pk : (PK.of (0, A) 0).encode = List.replicate 1952 0 := by
    have h : (fun i => ((PK.of (0, A) 0).t1 i).val) = fun _ => 0 := by
      funext i; simp [PK.of, high_form, modpm]
    rw [PK.encode_form, h, bitPack_zero, show List.ofFn (PK.of (0, A) 0).rho = List.replicate 32 0 from List.ofFn_const 32 0,
      List.replicate_append_replicate]
  have w : w1Encode 0 = List.replicate 768 0 := by
    rw [w1Encode_form, show (fun i => ((0 : Vec 6 (ZMod 16)) i).val) = fun _ => 0 from funext fun _ => rfl, bitPack_zero]
  beta_reduce at e
  rw [real_h _ (by norm_num), real_h _ (by norm_num), real_h _ (by norm_num), ball_whole] at e
  unfold Whole cOf ctOf muOf
  rw [pk, w]
  by_contra x
  rw [if_neg x] at e
  cases e

end Refine.Nunatak.Witness
