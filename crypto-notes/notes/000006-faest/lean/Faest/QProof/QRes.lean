import Faest.Spec.QStatement
import Faest.QProof.QSanityNum
import Faest.QProof.QRes1
import Faest.QProof.TreeMuQCount
import Faest.Proof.CSMain
import Faest.Proof.SanityAdm
namespace Faest
open Ctx Prog

theorem cc_lift₂ {S S' : Sig} {m d : Nat} {α : Type} {P : S'.Q → Bool} {g : (q : S.Q) → Prog S' (S.R q)}
    {p₁ p₂ : S.Q → Bool} {p' : Query → Bool}
    (hg : ∀ q, (g q).AtMost P ((if p₁ q then 1 else 0) + (if p₂ q then 1 else 0))) {a : QProg S m d α} :
    ∀ {n₁ n₂}, a.AtMost p₁ p' n₁ → a.AtMost p₂ (fun _ => false) n₂ → (a.lift g).AtMost P p' (n₁ + n₂) := by
  induction a with
  | pure a => intros; trivial
  | unif j k ih => exact fun h₁ h₂ i => ih i (h₁ i) (h₂ i)
  | query q k ih =>
    intro n₁ n₂ h₁ h₂
    rw [QProg.atMost_query] at h₁ h₂
    refine ((QProg.atMost_ofProg (hg q)).bind fun r => ih r (h₁.2 r) (h₂.2 r)).mono ?_
    have a := h₁.1; have b := h₂.1
    cases e : p₁ q <;> cases e' : p₂ q <;> simp [e, e'] at a b ⊢ <;> omega
  | gate U h k ih => exact fun h₁ h₂ => ih h₁ h₂
  | measure b k ih => exact fun h₁ h₂ r => ih r (h₁ r) (h₂ r)
  | qquery x put hk k ih =>
    intro n₁ n₂ h₁ h₂
    rw [QProg.atMost_qquery] at h₁ h₂
    rw [QProg.touches_false] at h₂
    have := ih h₁.2 h₂.2
    show QProg.AtMost _ _ (QProg.qquery _ _ _ _) _
    rw [QProg.atMost_qquery]
    refine ⟨fun e => by have := h₁.1 e; omega, this.mono ?_⟩
    have a := h₁.1
    cases e : QProg.touches p' x <;> simp [e] at a ⊢ <;> omega

theorem cc_mu_ro {C : Ctx} {d : Nat} {B : QProg C.TreeSig C.P.M d Bool} (t : Tag) {n qs}
    (h₁ : B.AtMost (isTreeRO t) (·.tag = t) n) (h₂ : B.AtMost C.isTree (fun _ => false) qs) (h : Nat) :
    (C.qMuAdv B h).AtMost (isMuRO t) (·.tag = t) (n + qs) := by
  refine cc_lift₂ (fun q => ?_) h₁ h₂
  cases q with
  | ro q => exact (atMost_ask (S := C.MuSig) (p := isMuRO t) (.ro q)).mono (Nat.le_add_right _ _)
  | tree mu δ =>
    refine (muHandler_tree (isMuRO t) h mu δ (a := 0) (b := if t = .H4 then 1 else 0)
      (c := if t = .H0 then 1 else 0) (by simp [isMuRO]) (by simp +contextual [isMuRO, eq_comm])
      (by simp +contextual [isMuRO, eq_comm])).mono ?_
    cases t <;> simp [isTree, isTreeRO]

theorem cc_prp_ro {C : Ctx} {d : Nat} {B : QProg C.MuSig C.P.M d Bool} (t : Tag) {n qs}
    (h₁ : B.AtMost (isMuRO t) (·.tag = t) n) (h₂ : B.AtMost C.isNew (fun _ => false) qs) (J : Nat) :
    (C.qPrpAdv B J).AtMost (isPrpRO t) (·.tag = t) (n + qs) := by
  have := QProg.atMost_simulate (P := isPrpRO t) (h := C.qPrpHandler J) (ov := fun _ _ => none) (c := 1)
    (fun q s => ?_) h₁ h₂ 0
  · rw [Nat.one_mul] at this; exact this.map _
  cases q with
  | ro q => exact ((atMost_ask (S := C.QPrpSig) (p := isPrpRO t) (.ro q)).map _).mono (Nat.le_add_right _ _)
  | new mu sets =>
    rw [qPrpHandler_new]
    intro i
    refine atMost_query.2 ⟨fun _ => by simp [isNew], fun a => ?_⟩
    exact ((atMost_lift_zero (S := PrpSig) (p' := isPrpRO t) (g := C.inj)
      (fun x => atMost_ask (S := C.QPrpSig) (p := isPrpRO t) (.prp x)) _).map _).mono (Nat.zero_le _)

theorem famResources {C : Ctx} (hP : ParamsOK C.P) (h0 : C.admissible 0 = true) {d : Nat} {α : Type}
    {F : C.QFam d α} {fin : C.Final α} {q : Tag → Nat} {qs : Nat} (hA : ∀ sel pk, C.QBnd (F sel pk) q qs)
    (hf : ∀ t pk a v, AtMost (S := C.O) (hasTag t) (fin pk a v) (C.costVerify t + C.costChals t)) :
    FamResources C F fin q qs :=
  have le t := Nat.le_trans (Nat.le_add_right _ _) (qCostGame_le (C := C) q qs t)
  ⟨qTreeAdv_trees hA, qTreeAdv_narrow hP h0 hA,
    fun t => ⟨(qTreeAdv_ro hA t (hf t)).mono (le t), qTreeAdv_q hA t⟩,
    fun pk t => ⟨(qPrgAdv_ro hA t (hf t) pk).mono (le t), qPrgAdv_q hA t pk⟩,
    fun l => ⟨qMuAdv_bounded hP (qTreeAdv_trees hA) l, 
      fun t => ⟨cc_mu_ro t ((qTreeAdv_ro hA t (hf t)).mono (le t)) (qTreeAdv_trees hA) l,
        qMuAdv_quantum (qTreeAdv_q hA t) l⟩,
      fun J => ⟨qPrpAdv_atMost (qMuAdv_bounded hP (qTreeAdv_trees hA) l).2 J,
        fun t => ⟨(cc_prp_ro t (cc_mu_ro t ((qTreeAdv_ro hA t (hf t)).mono (le t)) (qTreeAdv_trees hA) l)
            (qMuAdv_bounded hP (qTreeAdv_trees hA) l).1 J).mono (by dsimp only; omega),
          qPrpAdv_quantum (qMuAdv_quantum (qTreeAdv_q hA t) l) J⟩⟩⟩⟩

theorem qResources : QResources := fun s T b hT A q qs hA _ _ _ _ _ _ _ _ _ => by
  have hP := (faest_OK s T b hT).params
  have h0 := admissible_zero s T b
  generalize faest s T b = C at *
  refine ⟨fun F hF => ?_, fun F hF => ?_⟩
  · have hB : ∀ sel pk, C.QBnd (F sel pk) q qs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl
      · exact qbnd_famRand hA
      · exact qbnd_famFixed hA
      · exact qbnd_famPunct hA
    exact ⟨famResources hP h0 hB fun _ => atMost_finEuf, fun t =>
      ⟨(qInjAdv_ro hB t atMost_finEuf).mono (by
        have := qCostGame_le (C := C) q qs t; simp only [qCostGame, qCostRun] at this ⊢; omega), qInjAdv_q hB t⟩⟩
  · have hB : ∀ sel pk, C.QBnd (F sel pk) q qs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · exact qbnd_famPick hA _
      · exact qbnd_famFind hA
    exact famResources hP h0 hB fun _ _ _ _ => trivial

theorem qHypotheses : QHypotheses := ⟨⟨rtUp, rtUp_root⟩, fun _ =>
  ⟨fun _ _ => expect_le _ fun b => by split <;> decide, fun _ _ _ h => qrepeats_of_bounded h⟩⟩

end Faest
