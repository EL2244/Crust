import Faest.QProof.QBnd
import Faest.Proof.TreeAnc
/-! Resources of the three quantum reductions. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx} {d : Nat} {α : Type} {F : C.QFam d α} {fin : C.Final α} {q : Tag → Nat} {qs : Nat}

theorem qTree_gen {p' : TreeQ C → Bool} {P : Query → Bool} {G : C.Chal → Prop} {n20 b0 b nf n : Nat}
    (hp : ∀ x, p' (.ro x) = P x)
    (hG : ∀ ch : C.Key, G (if C.admissible ch then ch.setWidth _ else 0))
    (h20 : ∀ inp, AtMost (S := C.O) P (C.hash .H20 inp (2 * C.P.lam)) n20)
    (hb0 : ∀ mu δ, G δ → (if p' (.tree mu δ) then 1 else 0) ≤ b0)
    (hb : ∀ k pk mu δ c1 c2 o, AtMost (S := C.O) P (C.qTreeBody k pk mu δ c1 c2 o) b)
    (hf : ∀ pk a v, AtMost (S := C.O) P (fin pk a v) nf)
    {p₁ : WQ → Bool} (hp₁ : ∀ q, p₁ (.ro q) = P q) (h₁ : ∀ sel pk, (F sel pk).AtMost p₁ P n)
    (h₂ : ∀ sel pk, (F sel pk).AtMost WQ.isSign (fun _ => false) qs) :
    (C.qTreeAdv F fin).AtMost (S := C.TreeSig) p' P (n + (n20 + (b0 + b)) * qs + nf) := by
  unfold qTreeAdv
  refine QProg.AtMost.bind0 (QProg.atMost_ofProg (atMost_keyGen _ 0)) fun kp => ?_
  refine atMost_qSimRun (S := C.TreeSig) (G := G) (b0 := b0) (b := b)
    (body := fun mu δ ch1 ch2 => (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
      .pure (C.qTreeBody kp.1 kp.2 mu δ ch1 ch2 o)) (fun x => ?_) hG h20 (fun mu δ _ _ h => ?_)
    (fun mu δ c1 c2 => fun o => hb kp.1 kp.2 mu δ c1 c2 o) (hf _) hp₁ (h₁ _ _) (h₂ _ _)
  · rw [← hp]; exact atMost_ask (S := C.TreeSig) (p := p') (.ro x)
  · exact ((atMost_ask (S := C.TreeSig) (p := p') (.tree mu δ)).map _).mono (hb0 mu δ h)

theorem qTreeAdv_trees (hA : ∀ sel pk, C.QBnd (F sel pk) q qs) :
    (C.qTreeAdv F fin).AtMost C.isTree (fun _ => false) qs := by
  have := qTree_gen (F := F) (fin := fin) (p' := C.isTree) (P := fun _ => false) (G := fun _ => True) (n20 := 0) (b0 := 1)
    (b := 0) (nf := 0) (n := 0) (fun _ => rfl) (fun _ => trivial) (fun _ => atMost_false _ _)
    (fun _ _ _ => by split <;> omega) (fun _ _ _ _ _ _ _ => atMost_false _ _)
    (fun _ _ _ => atMost_false _ _) (p₁ := fun _ => false) (fun _ => rfl)
    (fun _ _ => QProg.atMost_false _ _) fun sel pk => (hA sel pk).2
  simpa using this

theorem qTreeAdv_narrow (hP : ParamsOK C.P) (h0 : C.admissible 0 = true) (hA : ∀ sel pk, C.QBnd (F sel pk) q qs) :
    (C.qTreeAdv F fin).AtMost C.isWideTree (fun _ => false) 0 := by
  have := qTree_gen (F := F) (fin := fin) (p' := C.isWideTree) (P := fun _ => false)
    (G := fun δ => (C.revealed δ).length ≤ C.P.Topen) (n20 := 0) (b0 := 0)
    (b := 0) (nf := 0) (n := 0) (fun _ => rfl) (fun ch => by
      split
      · next h => exact ((admissible_iff hP _).1 h).2
      · simpa using ((admissible_iff hP _).1 h0).2) (fun _ => atMost_false _ _)
    (fun _ _ h => by simp [isWideTree, h]) (fun _ _ _ _ _ _ _ => atMost_false _ _)
    (fun _ _ _ => atMost_false _ _) (p₁ := fun _ => false) (fun _ => rfl)
    (fun _ _ => QProg.atMost_false _ _) fun sel pk => (hA sel pk).2
  simpa using this

theorem qTreeAdv_ro (hA : ∀ sel pk, C.QBnd (F sel pk) q qs) (t : Tag) {nf}
    (hf : ∀ pk a v, AtMost (S := C.O) (hasTag t) (fin pk a v) nf) :
    (C.qTreeAdv F fin).AtMost (isTreeRO t) (hasTag t) (C.qCostRun q qs t nf) :=
  qTree_gen (F := F) (fin := fin) (p' := isTreeRO t) (P := hasTag t) (G := fun _ => True) (b0 := 0) (fun _ => rfl)
    (fun _ => trivial) (fun inp => atMost_hash .H20 inp _) (fun _ _ _ => by simp [isTreeRO])
    (fun k pk mu δ c1 c2 o => atMost_qTreeBody k pk mu δ c1 c2 o) hf
    (p₁ := WQ.isRO t) (fun _ => rfl) (fun sel pk => (hA sel pk).1 t) fun sel pk => (hA sel pk).2

theorem qPrgAdv_ro (hA : ∀ sel pk, C.QBnd (F sel pk) q qs) (t : Tag) {nf}
    (hf : ∀ pk a v, AtMost (S := C.O) (hasTag t) (fin pk a v) nf) (pk) :
    (C.qPrgAdv F fin pk).AtMost (S := C.O) (hasTag t) (hasTag t) (C.qCostRun q qs t nf) := fun _ =>
  QProg.AtMost.bind0 (QProg.atMost_ofProg (atMost_bits _ _)) fun _ =>
    QProg.AtMost.bind0 (QProg.atMost_ofProg (atMost_bits _ _)) fun _ => atMost_qSimGame (hA _ _) _ pk t (hf pk)

theorem qInjAdv_ro {F : C.QFam d (Bits × Bits)} {fin : C.Final (Bits × Bits)}
    (hA : ∀ sel pk, C.QBnd (F sel pk) q qs) (t : Tag) {nf}
    (hf : ∀ pk a v, AtMost (S := C.O) (hasTag t) (fin pk a v) nf) :
    (C.qInjAdv F fin).AtMost (S := C.O) (hasTag t) (hasTag t) (C.qCostRun q qs t (nf + costReopen t)) := by
  unfold qInjAdv
  refine QProg.AtMost.bind0 (QProg.atMost_ofProg (atMost_bits _ _)) fun x =>
    QProg.AtMost.bind0 (QProg.atMost_ofProg (atMost_bits _ _)) fun y =>
      atMost_qSimGame (hA _ _) _ _ t fun r v => ?_
  simp only [bind_eq, pure_eq]
  exact (hf ..).bind fun _ => (atMost_reopen ..).map _

end Ctx
end Faest
