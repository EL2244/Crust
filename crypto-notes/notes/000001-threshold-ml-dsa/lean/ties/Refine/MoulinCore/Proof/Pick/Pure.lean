import Refine.MoulinCore.Proof.Stream.Xof
import Refine.MoulinCore.Statement.Readings.Signing
import Moulin.Proof.Chain.WitSpec
open Common Shared.Gauss Moulin.Proof
/-! # The choice of the offset as a plain function of H -/
noncomputable section
namespace Refine.Moulin.Steer
open Rust moulin_core
open Classical Shared.Games

variable (r : Row) (H : Bytes → Out) (A : Mat) (mu : Bytes) (wt : Digits)

theorem each_pure {M : Type → Type 1} [Monad M] [LawfulMonad M] {β : Type} :
    ∀ (n : ℕ) (f : Fin n → β), each n (fun j => (pure (f j) : M β)) = pure f
  | 0, f => by rw [each]; congr 1; funext j; exact j.elim0
  | n + 1, f => by rw [each, each_pure n fun j => f j.succ, pure_bind, pure_bind]; exact congrArg pure (Fin.cons_self_tail f)
theorem steer_pure {M : Type → Type 1} [Monad M] [LawfulMonad M] :
    pickOffset (M := M) r (fun y => pure (H y)) A mu wt = pure (steerOf r H A mu wt) := by
  simp only [pickOffset, map_pure, each_pure, pure_bind]
  rfl
theorem of_steerOf {y : Pick} (h : y ∈ steerOf r H A mu wt) :
    ∃ j, y.k = least r A wt j ∧ y.ct = take 48 (H (points r A mu wt j)) ∧ y.c = sampleInBall (H y.ct) := by
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨j, rfl, by rw [tildeAt], by rw [chalAt]⟩

theorem first_some {c : Fin 16 → Chal} {j : Fin 16} (h : Moulin.Proof.Filter (c j)) (hb : ∀ i < j, ¬ Moulin.Proof.Filter (c i)) :
    first c = some j := by
  rw [first, List.find?_eq_some_iff_getElem]
  refine ⟨by simpa using h, j, by simp, by simp, fun i hi => ?_⟩
  simpa using hb ⟨i, hi.trans j.isLt⟩ hi
theorem first_none {c : Fin 16 → Chal} (h : ∀ i, ¬ Moulin.Proof.Filter (c i)) : first c = none := by
  rw [first, List.find?_eq_none]; intro i _; simpa using h i

theorem modq_shiftInt (k : Fin 8192) : modq (shiftInt k) = Chain.shiftOf k := funext fun p => by
  have := k.isLt
  have := p.isLt
  have a : p.divNat.val = p.val / 256 := rfl
  have b : p.modNat.val = p.val % 256 := rfl
  have c : (0 : Fin 5).val = 0 := rfl
  have d : (1 : Fin 5).val = 1 := rfl
  rw [modq, shiftInt, Chain.shiftOf]
  dsimp only
  split_ifs <;> simp only [Fin.ext_iff] at * <;> first | omega | exact Int.cast_one | exact Int.cast_zero | exact Int.cast_negSucc 0
end Refine.Moulin.Steer
