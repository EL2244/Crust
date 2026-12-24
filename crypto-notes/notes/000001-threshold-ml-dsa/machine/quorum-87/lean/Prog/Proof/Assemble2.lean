import Prog.Proof.Arith
import Prog.Code.Parts
/-! The offset that Assemble adds. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf
open Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
open Classical
open Sig.Assemble (offset)
variable (O : Oracle)

theorem coef_offset {k l j : Nat} (hk : k < 8192) (hj : j < 256) : coef (offset k l) j =
    if l = 0 ∧ j = k % 256 then (if k / 256 % 2 = 0 then 1 else 8380416) else if l = 1 ∧ j = k / 512 then 1 else 0 := by
  unfold offset
  by_cases h0 : l = 0
  · rw [if_pos h0, Sig.Assemble.coef_X_pow]; repeat' split
    all_goals omega
  · rw [if_neg h0]
    by_cases h1 : l = 1
    · rw [if_pos h1, Sig.Assemble.coef_X_pow]; repeat' split
      all_goals omega
    · rw [if_neg h1, Sig.Assemble.coef_zero, if_neg (by omega), if_neg (by omega)]
theorem and_256 (k : Nat) : k &&& 256 = 0 ↔ k / 256 % 2 = 0 := by
  have e : k &&& 256 = (k % 2 ^ 9) &&& 256 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]; rfl
  have a : (List.range 512).all (fun x => (x &&& 256) == x / 256 * 256) = true := by decide +kernel
  have b := List.all_eq_true.1 a (k % 2 ^ 9) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
  rw [e, beq_iff_eq.1 b]; omega
theorem coefs_offset {z a : Vec} {k : Nat} {p : Nat → Rq} (hz : Coefs z 7 p) (hk : k < 8192) (sa : a.size = 1792)
    (h : ∀ n, n < 1792 → rd a n = (rd z n + if n = k % 256 then (if k / 256 % 2 = 0 then 1 else 8380416)
      else if n = 256 + k / 512 then 1 else 0) % 8380417) : Coefs a 7 fun l => p l + offset k l := by
  refine ⟨sa, fun n hn => ?_⟩
  have e : rd z n = (coef (p (n / 256)) (n % 256)).toNat := hz.2 n hn
  have c := Sig.Assemble.coef_range (p (n / 256)) (n % 256)
  show _ = (coef (p (n / 256) + offset k (n / 256)) (n % 256)).toNat
  rw [Sig.Assemble.coef_add, coef_offset hk (Nat.mod_lt n (by decide)), h n hn, e]
  generalize coef (p (n / 256)) (n % 256) = v at *
  by_cases c1 : n = k % 256
  · rw [if_pos c1, if_pos (show n / 256 = 0 ∧ n % 256 = k % 256 by omega)]; split <;> omega
  · rw [if_neg c1, if_neg (show ¬(n / 256 = 0 ∧ n % 256 = k % 256) by omega)]
    by_cases c2 : n = 256 + k / 512
    · rw [if_pos c2, if_pos (show n / 256 = 1 ∧ n % 256 = k / 512 by omega)]; omega
    · rw [if_neg c2, if_neg (show ¬(n / 256 = 1 ∧ n % 256 = k / 512) by omega)]; omega
theorem shift.spec (z : Vec) (k : Nat) (p : Nat → Rq) (hz : Coefs z 7 p) (hk : k < 8192) :
    shift.Does O [k] [z] fun _ out => Coefs (out 0) 7 fun l => p l + offset k l := by
  have sz : z.size = 1792 := hz.size
  have bz := hz.bnd
  vc_start
  vc
  vc_split
  all_goals
    vc
    rw [and_256] at hc
    refine coefs_offset hz hk (by simp [sz]) fun n hn => ?_
    have := bz n
    rw [rd_wr, rd_wr, size_wr, sz]
    by_cases c1 : n = i
    · subst c1; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; split <;> omega
    · by_cases c2 : n = j
      · subst c2; rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]; omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

theorem times_8192 (a : Rq) (j : Nat) : coef (a * 8192) j = coef a j * 8192 % 8380417 := by
  have e : (a * 8192).coeff j = a.coeff j * 8192 := by
    rw [Sig.NP.coeff, Lean.Grind.CommSemiring.mul_comm _ (8192 : Rq), Sig.NP.ofNat_eq, Sig.NP.C_mul_f,
      Lean.Grind.CommSemiring.mul_comm (8192 : Sig.Fq)]; rfl
  have c : (8192 : Sig.Fq).val = 8192 := by decide +kernel
  rw [coef, e, Sig.ZP.val_mul, c, coef]; omega
/-- The test of size and the packed value, at one coefficient x < q. -/
theorem short_iff (x : Int) (h : 0 ≤ x ∧ x < 8380417) :
    (MLDSA.norm (Sig.cmod x 8380417) < 524288 - 120 ↔
      121 ≤ (524288 + 8380417 - x.toNat) % 8380417 ∧ (524288 + 8380417 - x.toNat) % 8380417 < 1048456) ∧
    ((524288 + 8380417 - x.toNat) % 8380417 < 1048456 → 121 ≤ (524288 + 8380417 - x.toNat) % 8380417 →
      (524288 + 8380417 - x.toNat) % 8380417 = (524288 - Sig.cmod x 8380417).toNat) := by
  rw [Sig.Assemble.norm_centred _ ⟨(Sig.cmod_q _).1, (Sig.cmod_q _).2.1⟩]
  unfold Sig.cmod; split <;> omega
end Threshold.Code
