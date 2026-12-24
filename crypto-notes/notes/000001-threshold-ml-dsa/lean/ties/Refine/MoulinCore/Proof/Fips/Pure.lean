import Refine.MoulinCore.Proof.Fips.BallMath
import Refine.MoulinCore.Proof.Stream.Xof
open Common
/-! # Steps of ML-DSA as plain functions of H -/
noncomputable section
namespace Refine.Moulin
open Rust moulin_core
open Classical Shared.Games

namespace Fips
/-- The 256 bytes give all 49 coefficients of a challenge. -/
@[irreducible] def Full (o : Out) : Prop := ((List.ofFn o).drop 8 |>.foldl (fun i j => if i < 256 ∧ j.val ≤ i then i + 1 else i) 207) = 256
variable (H : Bytes → Out)

variable {M : Type → Type 1} [Monad M] [LawfulMonad M]
theorem digest_pure (pk : PK) (m : Bytes) : digest (M := M) (fun y => pure (H y)) pk m = pure (muOf H pk m) := by
  simp only [digest, pure_bind, muOf]
theorem verify_pure (pk : PK) (m : Bytes) (s : Sig) :
    verify (M := M) (fun y => pure (H y)) pk m s = pure (Accepts H pk (muOf H pk m) s) := by
  simp only [verify, recompute, digest_pure, pure_bind, Accepts, nearOf]

theorem shake_H (X : moulin_core.Ext) (y : Bytes) : (fun i : Fin 256 => X.shake256 y i) = X.H y := rfl
theorem first_take (X : moulin_core.Ext) (y : Bytes) {m : ℕ} (h : m ≤ 256) : Xof.first (X.shake256 y) m = take m (X.H y) :=
  List.ext_getElem (by simp only [Xof.first, take, List.length_take, List.length_ofFn, List.length_map, List.length_range]; omega)
    fun i _ _ => by simp only [Xof.first, take, List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_range, ← shake_H]
theorem take_length (m : ℕ) (h : m ≤ 256) (o : Out) : (take m o).length = m := by
  rw [take, List.length_take, List.length_ofFn]; omega
theorem full_weight {o : Out} (h : Full o) : ∑ k, sampleInBall o k ^ 2 = 49 := ball_weight o (by unfold Full at h; exact h)
theorem sigOf_ct {y : Bytes} {s : Sig} (h : s ∈ sigOf y) : s.ct = y.take 48 ∧ y.length = 3309 := by
  rw [sigOf, Shared.GamesMoulin.Strong.sigDecode_form, Option.mem_def] at h
  split_ifs at h with l
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, l⟩
end Fips
end Refine.Moulin
