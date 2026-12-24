import Sylvanite.Proof.Math.Leak.QPrfReal
/-!
Lemmas for pseudorandomness of slim quantum adversaries when KeyGen leaks: the numeric bound `small_closedK`, the
cost, denotation, ideal and bare bounds of `single`, and the query bounds of `afterK`.
-/
open ENNReal
namespace Sylvanite
open Quantum Suite

theorem small_closedK (x : ℝ≥0∞) {T : ℕ} (h : 1 ≤ T) :
    rt (x + (T ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24) + T / 2 ^ num(digestBits - 18) + 1 / 2 ^ 207) + 256 * ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) + 1 / 2 ^ 256) +
      T / 2 ^ num(digestBits / 2 - 11) ≤ rt x + (1 / 2 ^ 103 + T / 2 ^ num(digestBits / 2 - 12) + T ^ 2 / 2 ^ num(fpBits / 2 - 12)) := by
  have h1 : (1 : ℝ≥0∞) ≤ T := by exact_mod_cast h
  have a : rt ((T : ℝ≥0∞) ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24)) ≤ T ^ 2 * (2 ^ num(fpBits / 2 - 12))⁻¹ :=
    rt_le_pow _ 1 num(fpBits / 2 * 2 - 24) num(fpBits / 2 - 12) 0 (by
      rw [one_mul, div_eq_mul_inv, ← pow_mul]; gcongr; norm_num) (by norm_num) rfl
  have b : rt ((T : ℝ≥0∞) / 2 ^ num(digestBits - 18)) ≤ T * (2 ^ num(digestBits / 2 - 9))⁻¹ :=
    rt_le_pow _ 1 num(digestBits - 18) num(digestBits / 2 - 9) 0 (by
      rw [one_mul, div_eq_mul_inv]; gcongr; exact le_self_pow₀ h1 two_ne_zero) (by norm_num) rfl
  have c : rt (1 / 2 ^ 207 + (256 * ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) + 1 / 2 ^ 256)) ≤ 1 * (2 ^ 103)⁻¹ :=
    rt_le_pow _ 2 207 103 1 (by
      rw [one_pow, one_mul, one_div, two_mul, ← mul_assoc, div_eq_mul_inv, ← add_mul]; gcongr
      exact two_pow_inv_le _ 49 (by norm_num) rfl) (by norm_num) rfl
  have d : ((2 : ℝ≥0∞) ^ num(digestBits / 2 - 9))⁻¹ + (2 ^ num(digestBits / 2 - 11))⁻¹ ≤ (2 ^ num(digestBits / 2 - 12))⁻¹ := by
    refine le_trans (add_le_add (b := (2 ^ num(digestBits / 2 - 11))⁻¹) (ENNReal.inv_le_inv.2 (by gcongr <;> norm_num)) le_rfl) ?_
    rw [← two_mul]; exact two_pow_inv_le _ 1 (by norm_num) rfl
  calc _ = rt (x + ((T : ℝ≥0∞) ^ 3 / 2 ^ num(fpBits / 2 * 2 - 24) + (T / 2 ^ num(digestBits - 18) +
        (1 / 2 ^ 207 + (256 * ((2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) + 1 / 2 ^ 256))))) + T / 2 ^ num(digestBits / 2 - 11) := by congr 2; ring
    _ ≤ rt x + (T ^ 2 * (2 ^ num(fpBits / 2 - 12))⁻¹ + (T * (2 ^ num(digestBits / 2 - 9))⁻¹ + 1 * (2 ^ 103)⁻¹)) + T / 2 ^ num(digestBits / 2 - 11) := by
        grw [rt_add_le x, rt_add_le (_ / 2 ^ num(fpBits / 2 * 2 - 24)), rt_add_le (_ / 2 ^ num(digestBits - 18)), a, b, c]
    _ = rt x + (1 / 2 ^ 103 + T * ((2 ^ num(digestBits / 2 - 9))⁻¹ + (2 ^ num(digestBits / 2 - 11))⁻¹) + T ^ 2 / 2 ^ num(fpBits / 2 - 12)) := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ _ := by rw [div_eq_mul_inv (T : ℝ≥0∞)]; gcongr

namespace Final.QPrf
open Sylvanite.Comp hiding pure
open Quantum hiding hon
open Suite Suite.QPrf QPrfL Model Scheme Privacy Leak
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {kept : Kept C N} {d : (C.suite N).ServerKey} {u : ℕ}

section Single
variable {M : Reg (Q₂ C N)} {F : Family C N (u + 1) M} {z q n : ℕ} {b : ℝ≥0∞}

theorem single_cost {a} {w : Q₂ C N → ℕ} {v} (h₁ : (mkK L T).Cost w z) (h₂ : ∀ k, (ownK L kept k).Cost w z)
    (h : ∀ ks i, (F ks i).Cost (weight a (Sum.elim w v)) q) (ks i) :
    (single L T kept d F ks i).Cost (weight a (Sum.elim w v)) ((u + 1) * z + q) := by
  unfold single
  cases key? ks 0
  · exact .pure ..
  · exact ((h₂ _).liftL.liftR.bind fun _ => among_cost h₁ h _).mono (le_of_eq (by ring))

theorem den_single (k : Made C N) (c : Comp (Q₂ C N) (R₂ C N) ℕ) (g) :
    den ask (Exp.with (liftR (liftL c) >>= fun l => among (mkK L T) F (l, k.2)) g) =
      c >>= fun l => den ask ((among (mkK L T) F (l, k.2)).with g) := by
  have e : (liftR (liftL c) : Quantum.Prog (R₂ C N) M (Q₂ C N ⊕ (C.suite N).SymQ) (SumR (R₂ C N) fun _ => P.F) ℕ).subst
      (underS (ansY g)) = liftR c := by
    simp only [liftR, liftL, subst_subst, subst_ask]; rfl
  rw [← den_liftR_bind, ← e]
  exact congrArg _ (subst_bind ..)

theorem single_ideal (h : ∀ ks n H, Pr ((PMF.uniformOfFintype ((C.suite N).SymQ → P.Mu)).bind fun G =>
      evalAt ((F ks n).with fun q => (G q : P.F)) H) (· = true) ≤ b) (ks n H) :
    Pr ((PMF.uniformOfFintype ((C.suite N).SymQ → P.Mu)).bind fun G =>
      evalAt ((single L T kept d F ks n).with fun q => (G q : P.F)) H) (· = true) ≤ b := by
  unfold single
  cases key? ks 0 with
  | none => exact (pr_eq_zero (by simp [← eval_den, Exp.with, den])).trans_le zero_le
  | some k =>
    simp only [Option.elim, ← eval_den, den_single, eval_bind]
    simp only [eval_den, evalAt_among]
    rw [PMF.bind_comm, pr_bind_ex]
    refine ex_le_of_le _ fun l _ => ?_
    rw [PMF.bind_comm, pr_bind_ex]
    refine ex_le_of_le _ fun n _ => ?_
    rw [PMF.bind_comm, pr_bind_ex]
    exact ex_le_of_le _ fun ks _ => h _ _ _

theorem single_bare (h₁ : (mkK L T).Cost wUse₂ 0) (h₂ : ∀ k, (ownK L kept k).Cost wUse₂ 0)
    (h : ∀ ks n t, Bare t → Ex (UF (C.suite N)) (fun G => (F ks n).pr (coe' G) t) ≤ b) (ks n t)
    (ht : Bare t) : Ex (UF (C.suite N)) (fun G => (single L T kept d F ks n).pr (coe' G) t) ≤ b := by
  unfold single
  cases key? ks 0 with
  | none => exact ex_le_of_le _ fun F _ => (pr_false _ _).trans_le zero_le
  | some k =>
    have e : ∀ g, Exp.pr (liftR (liftL (ownK L kept k.1.1.pub)) >>= fun l =>
        among (mkK L T) F (l, (blank T d k.1.1.pub).2)) g t =
        Ex ((ownK L kept k.1.1.pub).run (ro (unif _)) t) fun o =>
          (among (mkK L T) F (o.1, (blank T d k.1.1.pub).2)).pr g o.2 := fun g => by
      rw [Exp.pr, den_single, out_bind, pr_bind_ex]; rfl
    refine (ex_congr _ fun G _ => (e _).trans (ex_congr _ fun o _ => pr_among ..)).trans_le ?_
    rw [Hidden.ex_comm]
    refine ex_le_of_le _ fun l hl => ?_
    rw [Hidden.ex_comm]
    refine ex_le_of_le _ fun n _ => ?_
    rw [Hidden.ex_comm]
    exact ex_le_of_le _ fun o ho => h _ _ _
      (Bare.run (by simpa using iter_cost h₁ u) (Bare.run (h₂ _) ht l hl) o ho)

variable {φ} (hz : KeyStep L T kept z φ)
  (h : ∀ ks i, (F ks i).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) q)
  (hs : ∀ ks i, (F ks i).Cost (weight 0 (Sum.elim (fun _ => 0) fun _ => 1)) n)
include hz h hs

theorem afterK_bounded : (afterK L T kept d F).Bounded ((u + 1) * z + q) n := by
  have := after_bounded (T := T) (d := d) (single_cost (d := d) hz.1 hz.2.1 h)
    (single_cost (z := 0) (L := L) (T := T) (kept := kept) (d := d) (Cost.zero _) (fun _ => Cost.zero _) hs)
  simpa only [afterT, zero_mul, zero_add, mul_zero] using this

end Single

end Final.QPrf
end Sylvanite
