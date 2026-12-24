import Faest.Proof.IdealTreeSized
import Faest.Proof.IdealTreeHidden
import Faest.Proof.IdealTreeLink
import Faest.Proof.IdealSwap
import Faest.Proof.IdealMult
import Faest.Proof.IdealBad
import Faest.Proof.CSConv
/-! A2* for an ideal cipher. -/
namespace Faest.Ideal.Tree
open Prog hiding pure bind
open Ctx SimBad
variable {C : Ctx}

theorem two_le {K : Nat} (hK : 2 ≤ K) (b : Nat) : 2 * (b : Rat) / 2 ^ 128 ≤ K * b / 2 ^ 128 :=
  div_le_div_right' (by decide +kernel)
    (Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hK) Rat.natCast_nonneg)

theorem gamma_nonneg {b n qs : Nat} (hn : qs * b * n < 2 ^ 128) : 0 ≤ gammaHidden b n qs := by
  have h : ((qs * b * n : Nat) : Rat) ≤ (2 ^ 128 : Nat) := Rat.natCast_le_natCast.2 (Nat.le_of_lt hn)
  have := div_le_div_right' (c := 2 ^ 128) (by decide +kernel) h
  rw [show ((2 ^ 128 : Nat) : Rat) / 2 ^ 128 = 1 by decide +kernel] at this
  unfold gammaHidden
  have := div_le_div_right' (a := 0) (b := 1) (c := 1 - ((qs * b * n : Nat) : Rat) / 2 ^ 128) (by grind) (by decide)
  rwa [Rat.div_def 0, Rat.zero_mul] at this

theorem exists_thin (hP : ParamsOK C.P) {K : Nat} (hK : 2 ≤ K) : ∃ H : HFun C, ¬FatK K H := by
  refine ⟨fun x => x.1.setWidth _, fun ⟨_, v, h⟩ => ?_⟩
  have hn : (Enum.elems : List (BitVec 128)).Nodup := Enum.nodup
  generalize (Enum.elems : List (BitVec 128)) = l at h hn
  have e : ∀ p : BitVec 128, (p.setWidth C.P.M).setWidth 128 = p := fun p => by
    rw [BitVec.setWidth_setWidth_of_le _ (le_M hP), BitVec.setWidth_eq]
  simp only [e] at h
  have := List.nodup_iff_count.1 hn v
  rw [List.count_eq_countP'] at this
  have e2 : l.countP (fun p => decide (p = v)) = l.countP (fun p => p == v) :=
    List.countP_congr fun p _ => by rw [decide_eq_true_eq, beq_iff_eq]
  omega

/-- The bound, given a bound `X` on the pairs of a key and a challenge that the adversary chose. -/
theorem tree_core (hP : ParamsOK C.P) {B : C.Adv C.TreeSig Bool} {p qs K : Nat} (hp : B.Calls p) (hq : B.Asks C.isTree qs)
    (hw : B.Asks C.isWideTree 0) (hK : 2 ≤ K) (hn : qs * C.bStar * C.muBlocks < 2 ^ 128) {X : Rat}
    (hX : ∀ H, ¬FatK K H → eWorld (treeH C H) drawUnif B [] (fun _ t cs => chosen t cs) ≤ X) :
    C.icmProb B C.treeRealE ≤ gammaHidden C.bStar C.muBlocks qs * (C.icmProb B (fun _ => C.treeIdeal) +
      (X + p * (qs * (K * C.bStar / 2 ^ 128) + 2 * C.nu * qs / 2 ^ 128)
        + qs * C.bStar * (qs * (K * C.bStar / 2 ^ 128))) / 2 ^ C.P.lam) + C.deltaK K := by
  have hγ := gamma_nonneg hn
  have hε (H) (hH : ¬FatK K H) : eWorld (treeH C H) drawUnif B [] (fun _ t cs => ind (Bad t cs)) ≤
      (X + p * (qs * (K * C.bStar / 2 ^ 128) + 2 * C.nu * qs / 2 ^ 128)
        + qs * C.bStar * (qs * (K * C.bStar / 2 ^ 128))) / 2 ^ C.P.lam := by
    refine Rat.le_trans (bad_bound drawUnif_ok (sized hP H) (spread hP hH _) (two_le hK _) (hidden hP H) hw hq hp
      (Link.inv_nil H)) (div_le_div_right' (Rat.pow_nonneg (by decide)) ?_)
    have := hX H hH; grind
  generalize (X + p * (qs * (K * C.bStar / 2 ^ 128) + 2 * C.nu * qs / 2 ^ 128)
        + qs * C.bStar * (qs * (K * C.bStar / 2 ^ 128))) / (2 : Rat) ^ C.P.lam = ε at hε ⊢
  obtain ⟨H0, h0⟩ := exists_thin hP hK
  have e0 : 0 ≤ ε := Rat.le_trans (expect_nonneg _ fun _ => ind_nonneg _) (hε H0 h0)
  rw [link_real hP, link_unif hP, ← avg_const (α := HFun C) ε, ← avg_add, ← avg_mul_left]
  refine Link.avg_split hP K (fun H => Link.pWith_le_one ..)
    (fun H => Rat.mul_nonneg hγ (Rat.add_nonneg (Link.pWith_nonneg ..) e0)) fun H hH => ?_
  refine Rat.le_trans (real_le (sized hP H) hw (Link.inv_nil H)) (Rat.le_trans
    (perm_le_unif (sized hP H) hw hq (Link.inv_nil H) hn fun _ _ _ => Rat.add_nonneg (ind_nonneg _) (ind_nonneg _))
    (Rat.mul_le_mul_of_nonneg_left ?_ hγ))
  have := hε H hH
  rw [plain_eq]
  unfold eWorld at *
  rw [expect_add]; grind

end Faest.Ideal.Tree

namespace Faest
open Ideal Tree
theorem idealTree : IdealTree := fun s T b B p qs K hp hq hw hK hn => by
  have hP : Ctx.ParamsOK (faest s T b).P := s.paramsOK
  refine Rat.le_trans (tree_core hP hp hq hw hK hn fun H hH => chosen_bound drawUnif_ok (sized hP H) (spread hP hH _)
    (two_le hK _) hw hq hp (Link.inv_nil H)) ?_
  have e (C : Ctx) : C.epsHidden K C.nu C.bStar qs p =
      (p * (1 + min (1 : Rat) (qs * C.bStar * (qs * (K * C.bStar / 2 ^ 128))) + qs * C.bStar * (qs * (K * C.bStar / 2 ^ 128)) ^ 2)
        + p * (qs * (K * C.bStar / 2 ^ 128) + 2 * C.nu * qs / 2 ^ 128)
        + qs * C.bStar * (qs * (K * C.bStar / 2 ^ 128))) / 2 ^ C.P.lam := by
    have : (K * qs * C.bStar / 2 ^ 128 : Rat) = qs * (K * C.bStar / 2 ^ 128) := by simp only [Rat.div_def]; grind
    simp only [Ctx.epsHidden, this]
    congr 1; grind
  rw [e]; exact Rat.le_refl
end Faest
