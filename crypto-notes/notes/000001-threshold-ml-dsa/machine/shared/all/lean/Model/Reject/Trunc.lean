import Model.Reject.Trunc2
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

namespace TruncAux

theorem cf_zero : cf 0 = 1 := mean_en.const 1
theorem series_ct (M : Nat) (f : Nat → ℝ) (h0 : f 0 = 1) :
    sumTo (M + 1) (fun d => cf d * f d / (fact d : ℝ)) = 1 + sumTo (M + 1) (fun d => ct M d * f d / (fact d : ℝ)) := by
  rw [sumTo_succ', sumTo_succ', cf_zero, h0, show fact 0 = 1 from rfl, Noise.cast_one, ct, if_neg (by omega),
    sumTo_congr (g := fun d => cf (d + 1) * f (d + 1) / (fact (d + 1) : ℝ)) (f := fun d => ct M (d + 1) * f (d + 1) / (fact (d + 1) : ℝ))
      (fun d hd => by rw [ct, if_pos (by omega)])]
  grind
theorem en_series (M : Nat) (f : Nat → ℝ) :
    enR (fun e => sumTo (M + 1) (fun d => He r2 d (xi e) * f d / (fact d : ℝ)))
      = sumTo (M + 1) (fun d => cf d * f d / (fact d : ℝ)) := by
  rw [mean_en.sumTo]
  refine sumTo_congr (fun d _ => ?_)
  rw [show (fun e => He r2 d (xi e) * f d / (fact d : ℝ)) = fun e => He r2 d (xi e) * (f d / (fact d : ℝ)) by
    funext e; rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv, Semiring.mul_assoc], lin_mul_right mean_en.toLinExp,
    Field.div_eq_mul_inv, Field.div_eq_mul_inv, Semiring.mul_assoc, cf]

theorem mean_PP (n M : Nat) (V : Nat → ℝ) :
    vecE enR 0 n (fun e => PP 1 (hk M (fun j => xi (e j))) M n V) = prodTo n (fun j => 1 + qf (ct M) M (V j)) := by
  have e : (fun e : Nat → Int => PP 1 (hk M (fun j => xi (e j))) M n V)
      = fun e => prodTo n (fun j => sumTo (M + 1) (fun d => He r2 d (xi (e j)) * He 1 d (V j) / (fact d : ℝ))) := by
    funext e
    exact prodTo_congr (fun j _ => sumTo_congr (fun d hd => by rw [hk, if_pos (by omega)]))
  rw [e, vecE_prod mean_en.toLinExp 0 n (fun j a => sumTo (M + 1) (fun d => He r2 d (xi a) * He 1 d (V j) / (fact d : ℝ)))]
  exact prodTo_congr (fun j _ => by rw [en_series, series_ct M (fun d => He 1 d (V j)) rfl, qf])

def san (o : Nat → Int) (i : Nat) : Int := if o i = 1 then 1 else -1
theorem san_sign (o : Nat → Int) (i : Nat) : IsSign (san o i) := by
  unfold san IsSign; split <;> simp
theorem san_eq {o : Nat → Int} {i : Nat} (h : IsSign (o i)) : san o i = o i := by
  unfold san; rcases h with h | h <;> rw [h] <;> simp

noncomputable def XX (h : ℝ) (K M : Nat) (e o : Nat → Int) (y : Nat → ℝ) : ℝ :=
  prodTo 𝐧 (fun i => ker h K (y i) (xh (xBlock (san o) e) i)) - PP 1 (hk M (fun j => xi (e j))) M 𝐧 (VV 𝐧 UH (san o) y)
noncomputable def EE (F : (Nat → Int) × (Nat → Int) → ℝ) : ℝ := vecE enR 0 𝐧 (fun e => sgnE 𝐧 (fun o => F (e, o)))
theorem mean_EE : Mean EE := (mean_vecE mean_en 0 𝐧).bind (mean_sgnE 𝐧) Prod.mk

theorem VV_san {n : Nat} {o : Nat → Int} (ho : ∀ i, i < n → IsSign (o i)) (U : Nat → Nat → ℝ) (y : Nat → ℝ) :
    VV n U (san o) y = VV n U o y := by
  funext j
  exact sumTo_congr (fun i hi => by
    show ((san o i : Int) : ℝ) * U i j * y i = ((o i : Int) : ℝ) * U i j * y i
    rw [san_eq (ho i hi)])

theorem diff_eq (h : ℝ) (K M : Nat) (y : Nat → ℝ) :
    LL h K y - LM 𝐧 UH (ct M) M y = EE (fun p => XX h K M p.1 p.2 y) := by
  have e1 : LL h K y = EE (fun p => prodTo 𝐧 (fun i => ker h K (y i) (xh (xBlock (san p.2) p.1) i))) := by
    rw [LL, blockR_eq, EE]; congr 1; funext e
    exact sgnE_congr (fun o ho => prodTo_congr (fun i hi => by
      show _ = ker h K (y i) (xh (xBlock (san o) e) i)
      unfold xh xBlock; rw [san_eq (ho i hi)]))
  have e2 : LM 𝐧 UH (ct M) M y = EE (fun p => PP 1 (hk M (fun j => xi (p.1 j))) M 𝐧 (VV 𝐧 UH (san p.2) y)) := by
    rw [EE, comm_en.vec 0 𝐧 _ (sgnE 𝐧) (mean_sgnE 𝐧).toLinExp
      (fun e o => PP 1 (hk M (fun j => xi (e j))) M 𝐧 (VV 𝐧 UH (san o) y)), LM]
    exact sgnE_congr (fun o ho => by rw [mean_PP, VV_san ho])
  rw [e1, e2, ← mean_EE.sub]; rfl

theorem xi_le {e : Int} (h : e.natAbs ≤ 33843) : xi e * xi e ≤ 28 := by
  have a : e * e ≤ 33843 * 33843 := sq_le_of_abs_le (by omega)
  have b : (0 : ℝ) ≤ ((1145348649 - e * e : Int) : ℝ) := OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  rw [Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_ofNat] at b
  rw [xi_sq]; grind

end TruncAux
open TruncAux

variable (g : GSeq)
theorem trunc {ε : ℝ} (hε : 0 < ε) : ∃ M0, ∀ M, M0 ≤ M →
    NormEv g 𝐧 1 (fun N y => LL (g.h N) (g.K N) y - LM 𝐧 UH (ct M) M y) ε := by
  obtain ⟨M0, hM0⟩ := dist_small 𝐧 (X := 28) (mul_pos' hε hε)
  refine ⟨M0, fun M hM a' ha' => ?_⟩
  have lim := mean_EE.lim
    (fun N p => g.E 𝐧 N (fun y => XX (g.h N) (g.K N) M p.1 p.2 y * XX (g.h N) (g.K N) M p.1 p.2 y))
    (fun p => prodTo 𝐧 (fun j => kk (xi (p.1 j)) (xi (p.1 j))) - prodTo 𝐧 (fun j => mehS r2 (xi (p.1 j)) M))
    (fun p => lim_dist g (orth_sign hada_UH (fun i _ => san_sign p.2 i)) M
      (fun j hj => VV_block (fun i _ => san_sign p.2 i) p.1 hj) (norm_block (fun i _ => san_sign p.2 i) p.1))
  have bound : EE (fun p => prodTo 𝐧 (fun j => kk (xi (p.1 j)) (xi (p.1 j))) - prodTo 𝐧 (fun j => mehS r2 (xi (p.1 j)) M))
      ≤ ε * ε := by
    rw [← (mean_vecE mean_en 0 𝐧).const (ε * ε)]
    refine vecE_mono_supp (fun e : Int => e.natAbs ≤ 33843) (fun F G h => enR_mono h) 0 𝐧 (fun e he _ => ?_)
    show sgnE 𝐧 (fun _ => prodTo 𝐧 (fun j => kk (xi (e j)) (xi (e j))) - prodTo 𝐧 (fun j => mehS r2 (xi (e j)) M)) ≤ _
    rw [(mean_sgnE 𝐧).const]
    exact hM0 M hM _ (fun j hj => xi_le (he j hj))
  have lt : ε * ε < a' ^ (2 * 1) := by
    have := mul_pos' (show 0 < a' - ε by grind) (show 0 < a' + ε by grind)
    rw [show 2 * 1 = 2 from rfl, Semiring.pow_two]; grind
  refine (lim_ev_le lim (Std.lt_of_le_of_lt bound lt)).mono (fun N hN => Std.le_trans ?_ hN)
  rw [← g.comm_E 𝐧 N _ EE mean_EE.toLinExp
    (fun y p => XX (g.h N) (g.K N) M p.1 p.2 y * XX (g.h N) (g.K N) M p.1 p.2 y)]
  refine (g.mean_E 𝐧 N).mono _ _ (fun y => ?_)
  show (LL (g.h N) (g.K N) y - LM 𝐧 UH (ct M) M y) ^ (2 * 1) ≤ _
  rw [show 2 * 1 = 2 from rfl, Semiring.pow_two, diff_eq]
  exact jensen_sq mean_EE _

theorem TruncAux.prodTo_one' (f : Nat → ℝ) : prodTo 1 f = f 0 := by
  rw [prodTo_succ, prodTo_zero, Semiring.one_mul]

theorem bessel (M : Nat) : 1 + chi (ct M) M ≤ enR (fun e => enR (fun e' => kk (xi e) (xi e'))) := by
  have g := GSeq.std
  have cut : ∀ j d, M < d → (fun (_ d : Nat) => if d ≤ M then cf d else 0) j d = 0 := fun _ d hd => if_neg (by omega)
  have sy := sym_tn (fun (_ d : Nat) => if d ≤ M then cf d else 0) 1
  generalize hψ : tn (fun (_ d : Nat) => if d ≤ M then cf d else 0) 1 = ψ at sy
  have S : sumTo (M + 1) (fun d => cf d * cf d / (fact d : ℝ)) = 1 + chi (ct M) M := by
    rw [series_ct M cf cf_zero, chi]; congr 1
    refine sumTo_congr (fun d hd => ?_)
    rw [e2]
    by_cases h : 1 ≤ d
    · rw [ct, if_pos (by omega)]
    · rw [ct, if_neg (by omega), Semiring.zero_mul, Semiring.zero_mul]
  have a3 := lim_sq g 1 (1 * M + 1) sy
  have v3 : sumTo (1 * M + 1) (fun m => (fact m : ℝ) * nsq 1 m ψ) = 1 + chi (ct M) M := by
    rw [← hψ, nsq_tn cut, prodTo_one', ← S]
    exact sumTo_congr (fun d hd => by rw [if_pos (by omega)])
  rw [v3] at a3
  have a2 := mean_en.lim _ _ (fun e => lim_ker_sum g 1 (1 * M + 1) ψ (fun _ => xi e))
  have v2 : enR (fun e => sumTo (1 * M + 1) (fun m => poly r2 1 m ψ (fun _ => xi e))) = 1 + chi (ct M) M := by
    rw [← S, ← en_series M cf]; congr 1; funext e
    rw [← hψ, ← PP_eq r2 cut, PP, prodTo_one']
    exact sumTo_congr (fun d hd => by rw [if_pos (by omega), CommSemiring.mul_comm (cf d)])
  rw [v2] at a2
  have a1 := mean_en.lim _ _ (fun e => mean_en.lim _ _ (fun e' => lim_KK g 1 (fun _ => xi e) (fun _ => xi e')))
  simp only [prodTo_one'] at a1 a2
  have a := Sm.IsLim.add (lim_sub a1 (Sm.IsLim.smul 2 a2)) a3
  have pos := lim_ge_of_ev a (c := 0) (ev_of_forall (fun N => by
    have L := (g.mean_E 1 N).toLinExp
    have Le := mean_en.toLinExp
    have n := (Pos.of_mean (g.mean_E 1 N)).nonneg (F := fun y =>
      (enR (fun e => ker (g.h N) (g.K N) (y 0) (xi e)) - sumTo (1 * M + 1) (fun m => poly 1 1 m ψ y))
        * (enR (fun e => ker (g.h N) (g.K N) (y 0) (xi e)) - sumTo (1 * M + 1) (fun m => poly 1 1 m ψ y))) (fun y => sq_nn _)
    rw [sq_expand L] at n
    have b1 : g.E 1 N (fun y => enR (fun e => ker (g.h N) (g.K N) (y 0) (xi e)) * enR (fun e => ker (g.h N) (g.K N) (y 0) (xi e)))
        = enR (fun e => enR (fun e' => g.E 1 N (fun y => ker (g.h N) (g.K N) (y 0) (xi e) * ker (g.h N) (g.K N) (y 0) (xi e')))) := by
      rw [show (fun y : Nat → ℝ => enR (fun e => ker (g.h N) (g.K N) (y 0) (xi e)) * enR (fun e => ker (g.h N) (g.K N) (y 0) (xi e)))
        = fun y => enR (fun e => enR (fun e' => ker (g.h N) (g.K N) (y 0) (xi e) * ker (g.h N) (g.K N) (y 0) (xi e'))) by
          funext y; rw [← lin_mul_right Le]; congr 1; funext e; rw [Le.smul]]
      rw [g.comm_E 1 N _ enR Le]; congr 1; funext e
      rw [g.comm_E 1 N _ enR Le]
    have b2 : g.E 1 N (fun y => enR (fun e => ker (g.h N) (g.K N) (y 0) (xi e)) * sumTo (1 * M + 1) (fun m => poly 1 1 m ψ y))
        = enR (fun e => g.E 1 N (fun y => ker (g.h N) (g.K N) (y 0) (xi e) * sumTo (1 * M + 1) (fun m => poly 1 1 m ψ y))) := by
      rw [show (fun y : Nat → ℝ => enR (fun e => ker (g.h N) (g.K N) (y 0) (xi e)) * sumTo (1 * M + 1) (fun m => poly 1 1 m ψ y))
        = fun y => enR (fun e => ker (g.h N) (g.K N) (y 0) (xi e) * sumTo (1 * M + 1) (fun m => poly 1 1 m ψ y)) by
          funext y; rw [← lin_mul_right Le]]
      rw [g.comm_E 1 N _ enR Le]
    rw [b1, b2] at n
    exact n))
  grind

end Rej
