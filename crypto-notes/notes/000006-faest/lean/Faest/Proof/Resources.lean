import Faest.Spec.Statement
import Faest.Proof.CappedSuf
import Faest.Proof.SufEff
import Faest.Proof.TreeMu
import Faest.Proof.Euf
import Faest.Proof.Efficiency
import Faest.Proof.TreeAnc
/-! Remaining resource facts, and strong unforgeability from A2. -/
namespace Faest
open Prog hiding pure bind

theorem Prog.All.always {S : Sig} {α : Type} {P : α → Prop} {p : Prog S α} (h : All P p) : p.Always P := by
  induction p with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i)
  | query q k ih => exact fun r => ih r (h r)

namespace Ctx
variable {C : Ctx}

theorem simRun_narrow (hP : ParamsOK C.P) (h0 : C.admissible 0 = true) (k pk) (A : C.Forger) :
    AtMost (S := C.TreeSig) C.isWideTree (C.simRun (fun x => ask (S := C.TreeSig) (.ro x)) pk
      (fun mu δ ch1 ch2 st => (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
        C.run (fun x => ask (S := C.TreeSig) (.ro x)) (C.treeBody k pk mu δ ch1 ch2 o) st) A) 0 := by
  have hro : ∀ x : Query, AtMost (S := C.TreeSig) C.isWideTree (ask (S := C.TreeSig) (.ro x))
      (if (fun _ : Query => false) x then 1 else 0) :=
    fun x => atMost_ask (S := C.TreeSig) (p := C.isWideTree) (.ro x)
  have hrun {α : Type} (p : Prog C.O α) (st) : AtMost (S := C.TreeSig) C.isWideTree
      (C.run (fun x => ask (S := C.TreeSig) (.ro x)) p st) 0 :=
    atMost_run (P := fun _ => false) hro (atMost_false p 0) st
  unfold simRun
  simp only [bind_eq, pure_eq]
  refine AtMost.bind0 ?_ fun r => (hrun _ _).map _
  refine atMost_simulate₂ (S := C.AdvSig) (c₁ := 0) (c₂ := 0) (n₁ := 0) (n₂ := 0) (p₁ := fun _ => false)
    (p₂ := fun _ => false) (fun q s => ?_) (atMost_false _ 0) (atMost_false _ 0) _
  cases q with
  | ro q => exact atMost_logged (P := fun _ => false) hro q s
  | sign m rho =>
    refine AtMost.mono (n := 0) ?_ (Nat.zero_le _)
    unfold simOracles simSign
    simp only [bind_eq, pure_eq]
    refine AtMost.bind0 (hrun _ _) fun r => ?_
    split
    · trivial
    · refine AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
        AtMost.bind0 (atMost_sampleUntil _) fun a3 => AtMost.map (AtMost.bind0 ?_ fun _ => hrun _ _) _
      refine (atMost_ask (S := C.TreeSig) (p := C.isWideTree) _).mono ?_
      rw [ite_eq_right]; · exact Nat.le_refl _
      simp only [isWideTree, decide_eq_true_eq, Nat.not_lt]
      split
      · next h => exact ((admissible_iff hP _).1 h).2
      · simpa using ((admissible_iff hP _).1 h0).2

theorem treeAdv_narrow (hP : ParamsOK C.P) (h0 : C.admissible 0 = true) (A : C.Forger) :
    AtMost (S := C.TreeSig) C.isWideTree (C.treeAdv A) 0 := by
  unfold treeAdv
  simp only [bind_eq, pure_eq]
  exact AtMost.bind0 (atMost_keyGen _ 0) fun kp => (simRun_narrow hP h0 kp.1 kp.2 A).map _

theorem sufTreeAdv_narrow (hP : ParamsOK C.P) (h0 : C.admissible 0 = true) (A : C.Forger) :
    AtMost (S := C.TreeSig) C.isWideTree (C.sufTreeAdv A) 0 := by
  unfold sufTreeAdv
  simp only [bind_eq, pure_eq]
  exact AtMost.bind0 (atMost_keyGen _ 0) fun kp => (simRun_narrow hP h0 kp.1 kp.2 _).map _

theorem sufTestedCapped_ro {A : C.Forger} {q qs} (hA : C.Bounded A q qs) (pk t) :
    AtMost (S := C.SprSig) (sprTag t) (C.sufTestedCapped A pk) (C.qhatS q qs t) := by
  unfold sufTestedCapped
  simp only [bind_eq, pure_eq]
  exact (atMost_sufRun_tag hA pk t).map _

theorem hybrids_of (hP : ParamsOK C.P) {B : Prog C.TreeSig Bool} {qs} {h : Tag → Nat}
    (h1 : B.AtMost C.isTree qs) (h2 : ∀ t, AtMost (S := C.TreeSig) (isTreeRO t) B (h t)) (l : Nat) :
    C.MuBounded (C.muAdv B l) qs C.muBlocks ∧
      (∀ t, AtMost (S := C.MuSig) (isMuRO t) (C.muAdv B l) (h t + qs)) ∧
      ∀ J, (C.prpAdv (C.muAdv B l) J).AtMost (fun _ => true) C.muBlocks :=
  have hb := muAdv_bounded hP h1 l
  ⟨hb, fun t => muAdv_ro t (fun q e => by simp [isTreeRO, e]) (h2 t) h1 l, prpAdv_atMost hb.2⟩

theorem suf_from_mu_capped (hC : C.OK) {A : C.Forger} {q qs} (hA : C.Bounded A q qs) {η : Rat}
    (hη : 0 ≤ η) : C.advSUF A ≤ C.sufBoundMUCapped A q qs η := by
  refine Rat.le_trans (suf_real_le hC A) (Rat.le_trans (tree_le_mu hC.params _ hη) ?_)
  have h1 := suf_ideal_le hC hA
  have h2 := suf_ow_le_capped hC.params hA
  refine Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 ?_) (Rat.pow_nonneg (by grind))
  grind

end Ctx
end Faest
