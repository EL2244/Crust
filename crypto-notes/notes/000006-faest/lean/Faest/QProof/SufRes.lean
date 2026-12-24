import Faest.QProof.QRes
import Faest.Spec.QSUF
/-! Resources of the reductions for strong unforgeability. -/
namespace Faest
open Ctx Prog
namespace Ctx
variable {C : Ctx} {t : Tag} {d : Nat} {F : C.QFam d (Bits × Bits)} {q : Tag → Nat} {qs : Nat}

theorem sr_finSuf (pk r v) :
    AtMost (S := C.O) (hasTag t) (C.finSuf pk r v) (C.costVerify t + C.costChals t) := by
  unfold finSuf
  simp only [bind_eq, pure_eq]
  exact (atMost_verifyBits ..).bind fun _ => ((atMost_hash ..).map _).mono (by unfold costChals; omega)

theorem sr_body (pk mu δ ch1 ch2 ivpre nodes) :
    AtMost (S := C.O) (hasTag t) (C.qSprBody pk mu δ ch1 ch2 ivpre nodes) (C.qCostBody t) := by
  unfold qSprBody
  simp only [bind_eq, pure_eq]
  refine AtMost.mono (n := tg .H4 t + (tg .H0 t + C.costRec t)) ?_ (by unfold qCostBody costBody; omega)
  refine AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
    AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ => ?_
  exact (atMost_hash ..).bind fun _ => (atMost_uhash _).bind fun _ => (atMost_reconstruct ..).map _

theorem sr_gen {p' : SprQ C → Bool} {P : Query → Bool} {n20 b0 b n4 n : Nat}
    (hp : ∀ x, p' (.ro x) = P x)
    (h20 : ∀ inp, AtMost (S := C.O) P (C.hash .H20 inp (2 * C.P.lam)) n20)
    (h4 : ∀ inp, AtMost (S := C.O) P (C.hash .H4 inp 128) n4)
    (hb0 : ∀ mu δ, (if p' (.new mu δ) then 1 else 0) ≤ b0)
    (hb : ∀ pk mu δ c1 c2 i l, AtMost (S := C.O) P (C.qSprBody pk mu δ c1 c2 i l) b)
    {p₁ : WQ → Bool} (hp₁ : ∀ q, p₁ (.ro q) = P q) (h₁ : ∀ sel pk, (F sel pk).AtMost p₁ P n)
    (h₂ : ∀ sel pk, (F sel pk).AtMost WQ.isSign (fun _ => false) qs) :
    (C.qSprAdv F).AtMost (S := C.SprSig) p' P (n + (n20 + (b0 + b)) * qs + (n20 + n4)) := by
  unfold qSprAdv
  refine QProg.AtMost.bind0 (QProg.atMost_ofProg (atMost_bits _ _)) fun x =>
    QProg.AtMost.bind0 (QProg.atMost_ofProg (atMost_bits _ _)) fun y => ?_
  refine atMost_qSimRun (S := C.SprSig) (G := fun _ => True) (b0 := b0) (b := b)
    (body := fun mu δ ch1 ch2 => (ask (S := C.SprSig) (.new mu δ)).bind fun o =>
      .pure (C.qSprBody ⟨x, y⟩ mu δ ch1 ch2 o.1 o.2)) (fun x => ?_) (fun _ => trivial) h20 (fun mu δ _ _ _ => ?_)
    (fun mu δ c1 c2 => fun o => hb _ mu δ c1 c2 o.1 o.2) (fun _ _ => ?_) hp₁ (h₁ _ _) (h₂ _ _)
  · rw [← hp]; exact atMost_ask (S := C.SprSig) (p := p') (.ro x)
  · exact ((atMost_ask (S := C.SprSig) (p := p') (.new mu δ)).map _).mono (hb0 mu δ)
  · simp only [bind_eq, pure_eq]
    exact (h20 _).bind fun _ => (h4 _).map _

end Ctx

theorem qSufResources : QSufResources := fun s T b hT A q qs hA _ _ _ _ _ _ _ _ _ => by
  have hP := (faest_OK s T b hT).params
  have h0 := admissible_zero s T b
  generalize faest s T b = C at *
  intro F hF
  have hB : ∀ sel pk, C.QBnd (F sel pk) q qs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl
    · exact qbnd_famRand hA
    · exact qbnd_famFixed hA
    · exact qbnd_famPunct hA
  refine ⟨famResources hP h0 hB fun _ => sr_finSuf, fun t =>
      ⟨(qInjAdv_ro hB t sr_finSuf).mono (by
        have := qCostGame_le (C := C) q qs t; simp only [qCostGame, qCostRun] at this ⊢; omega), qInjAdv_q hB t⟩,
    fun t => ⟨?_, ?_⟩, ?_⟩
  · refine (sr_gen (p' := sprTag t) (P := hasTag t) (b0 := 0) (fun _ => rfl) (fun inp => atMost_hash .H20 inp _)
      (fun inp => atMost_hash .H4 inp _) (fun _ _ => by simp [sprTag]) (fun _ _ _ _ _ _ _ => sr_body ..)
      (p₁ := WQ.isRO t) (fun _ => rfl) (fun sel pk => (hB sel pk).1 t) fun sel pk => (hB sel pk).2).mono ?_
    have := qCostGame_le (C := C) q qs t
    simp only [qCostGame, qCostRun, costReopen] at this ⊢; omega
  · unfold qSprAdv
    exact (QProg.cl0 _).bind0 fun _ => (QProg.cl0 _).bind0 fun _ => qSimRun_q (hB _ _) _ _ _ _ _ t
  · have := sr_gen (F := F) (p' := C.isSprNew) (P := fun _ => false) (n20 := 0) (b0 := 1) (b := 0) (n4 := 0) (n := 0)
      (fun _ => rfl) (fun _ => atMost_false _ _) (fun _ => atMost_false _ _) (fun _ _ => by split <;> omega)
      (fun _ _ _ _ _ _ _ => atMost_false _ _) (p₁ := fun _ => false) (fun _ => rfl)
      (fun _ _ => QProg.atMost_false _ _) fun sel pk => (hB sel pk).2
    simpa using this

end Faest
