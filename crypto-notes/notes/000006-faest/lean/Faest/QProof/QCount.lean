import Faest.QProof.QAtMost
import Faest.QProof.Games
/-! Query counts of the quantum reductions. -/
namespace Faest
open Prog
namespace Ctx
variable {C : Ctx} {t : Tag}

def qCostBody (C : Ctx) (t : Tag) : Nat := C.costBody t + C.P.nmult * tg .H5 t

theorem atMost_verifyBits (pk msg s) :
    AtMost (S := C.O) (hasTag t) (C.verifyBits pk msg s) (C.costVerify t) := by
  unfold verifyBits; split
  · trivial
  · exact atMost_verify ..

def costChals (C : Ctx) (t : Tag) : Nat := tg .H20 t + C.costBody t + tg .H21 t + tg .H22 t

theorem atMost_chals (pk msg σ) : AtMost (S := C.O) (hasTag t) (C.chals pk msg σ) (C.costChals t) := by
  unfold chals
  simp only [bind_eq, pure_eq]
  refine AtMost.mono (n := tg .H20 t + (tg .H4 t + (tg .H0 t + (C.costRec t + (tg .H21 t +
    tg .H22 t))))) ?_ (by unfold costChals costBody; omega)
  exact (atMost_hash ..).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_uhash _).bind fun _ =>
    (atMost_reconstruct ..).bind fun _ => (atMost_hash ..).bind fun _ => (atMost_hash ..).map _

theorem all_reconstruct_labels (iv uh δ coms nodes c cmult) :
    All (fun rc => rc.labels.length = C.P.nmult) (C.reconstruct iv uh δ coms nodes c cmult) := by
  unfold reconstruct
  simp only [bind_eq, pure_eq]
  exact all_bind.2 (all_of_forall (fun _ => all_bind.2 (all_of_forall (fun _ => length_labels' _) _)) _)

theorem atMost_qSimBody (pk mu δ ch1 ch2) :
    AtMost (S := C.O) (hasTag t) (C.qSimBody pk mu δ ch1 ch2) (C.qCostBody t) := by
  unfold qSimBody
  simp only [bind_eq, pure_eq]
  refine AtMost.mono (n := tg .H4 t + (tg .H0 t + (C.costRec t + C.P.nmult * tg .H5 t))) ?_
    (by unfold qCostBody costBody; omega)
  refine AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
    AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => ?_
  refine (atMost_hash ..).bind fun _ => (atMost_uhash _).bind fun _ =>
    (atMost_reconstruct ..).bind_on (all_reconstruct_labels ..) fun rc hrc => AtMost.map ?_ _
  refine AtMost.mono (atMost_mapList (n := tg .H5 t) fun _ _ => atMost_hash ..) ?_
  simp [hrc]

theorem atMost_qTreeBody (k pk mu δ ch1 ch2 o) :
    AtMost (S := C.O) (hasTag t) (C.qTreeBody k pk mu δ ch1 ch2 o) (C.qCostBody t) := by
  unfold qTreeBody
  simp only [bind_eq, pure_eq]
  refine AtMost.mono (n := tg .H4 t + (tg .H0 t + ((C.P.tau + 1) * tg .H1 t +
    C.P.nmult * (tg .H5 t + tg .H5 t)))) ?_ (by unfold qCostBody costBody costRec; rw [Nat.mul_add]; omega)
  refine (atMost_hash ..).bind fun iv => (atMost_uhash _).bind fun uh => AtMost.bind ?_ fun _ =>
    AtMost.map ?_ _
  · have := atMost_hashComs (t := t) (C.openedComs δ o.coms (C.leaves uh iv (C.openedKeys iv δ o.nodes)))
    rwa [length_openedComs', length_leaves'] at this
  · refine AtMost.mono (atMost_mapList (n := tg .H5 t + tg .H5 t) fun _ _ => ?_) ?_
    · exact ((atMost_hash ..).bind fun _ => (atMost_hash ..).map _)
    · simp [length_labels']

section generic
variable {S : Sig} {ro : Query → Prog S C.Ans} {ov : QSt C → Query → Option C.Ans} {p' : S.Q → Bool} {P : Query → Bool}

theorem atMost_qrun (hro : ∀ q, AtMost p' (ro q) (if P q then 1 else 0)) {α : Type} {p : Prog C.O α} {n}
    (hp : AtMost (S := C.O) P p n) (st) : AtMost p' (C.qrun ro ov st p) n := by
  unfold qrun
  refine AtMost.lift (S := C.O) (p := P) (fun q => ?_) hp
  split
  · trivial
  · exact hro q

theorem atMost_qSign (hro : ∀ q, AtMost p' (ro q) (if P q then 1 else 0)) {pk} {body : C.QBody S}
    {n20 b0 b : Nat} {G : C.Chal → Prop} (hG : ∀ ch : C.Key,
      G (if C.admissible ch then ch.setWidth _ else 0))
    (h20 : ∀ inp, AtMost (S := C.O) P (C.hash .H20 inp (2 * C.P.lam)) n20)
    (hb0 : ∀ mu δ c1 c2, G δ → AtMost p' (body mu δ c1 c2) b0)
    (hb : ∀ mu δ c1 c2, All (fun p => AtMost (S := C.O) P p b) (body mu δ c1 c2)) (msg st) :
    AtMost p' (C.qSign ro ov pk body msg st) (n20 + (b0 + b)) := by
  unfold qSign
  simp only [bind_eq, pure_eq]
  refine (atMost_qrun hro (h20 _) _).bind fun r => ?_
  exact AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
    AtMost.bind0 (atMost_sampleUntil _) fun _ => (hb0 _ _ _ _ (hG _)).bind_on (hb ..) fun p hp =>
      (atMost_qrun hro hp _).map _

theorem atMost_qSimRun (hro : ∀ q, AtMost p' (ro q) (if P q then 1 else 0)) {pk} {body : C.QBody S}
    {n20 b0 b nf n qs : Nat} {G : C.Chal → Prop} (hG : ∀ ch : C.Key,
      G (if C.admissible ch then ch.setWidth _ else 0))
    (h20 : ∀ inp, AtMost (S := C.O) P (C.hash .H20 inp (2 * C.P.lam)) n20)
    (hb0 : ∀ mu δ c1 c2, G δ → AtMost p' (body mu δ c1 c2) b0)
    (hb : ∀ mu δ c1 c2, All (fun p => AtMost (S := C.O) P p b) (body mu δ c1 c2))
    {d : Nat} {α β : Type} {fin : α → C.View → Prog C.O β}
    (hf : ∀ a v, AtMost (S := C.O) P (fin a v) nf)
    {B : QProg C.WSig C.P.M d α} {p₁ : WQ → Bool} (hp₁ : ∀ q, p₁ (.ro q) = P q)
    (h₁ : B.AtMost p₁ P n) (h₂ : B.AtMost WQ.isSign (fun _ => false) qs) :
    (C.qSimRun ro ov pk body B fin).AtMost p' P (n + (n20 + (b0 + b)) * qs + nf) := by
  unfold qSimRun
  refine QProg.AtMost.bind ?_ fun r => QProg.atMost_ofProg (atMost_qrun hro (hf ..) _)
  refine QProg.atMost_simulate (S := C.WSig) (fun q s => ?_) h₁ h₂ _
  cases q with
  | ro q =>
    have := (atMost_qrun (ov := ov) hro (atMost_ask (S := C.O) (p := P) q) s).map fun a => (a, s)
    simpa [qSimOracles, WQ.isSign, hp₁] using this
  | sign m => exact (atMost_qSign hro hG h20 hb0 hb m s).mono (by simp [WQ.isSign])
end generic

theorem atMost_finEuf (pk r v) :
    AtMost (S := C.O) (hasTag t) (C.finEuf pk r v) (C.costVerify t + C.costChals t) := by
  unfold finEuf
  simp only [bind_eq, pure_eq]
  exact (atMost_verifyBits ..).bind fun _ => (atMost_chals ..).map _

/-- Queries of the simulated game, with `nf` for the final test. -/
def qCostRun (C : Ctx) (q : Tag → Nat) (qs : Nat) (t : Tag) (nf : Nat) : Nat :=
  q t + (tg .H20 t + (0 + C.qCostBody t)) * qs + nf

def qCostGame (C : Ctx) (q : Tag → Nat) (qs : Nat) (t : Tag) : Nat :=
  C.qCostRun q qs t (C.costVerify t + C.costChals t)

theorem atMost_qSimGame {d : Nat} {α β : Type} {B : QProg C.WSig C.P.M d α} {q qs} (hB : C.QBnd B q qs)
    (ov pk) (t : Tag) {fin : α → C.View → Prog C.O β} {nf : Nat}
    (hf : ∀ a v, AtMost (S := C.O) (hasTag t) (fin a v) nf) :
    (C.qSimGame ov pk B fin).AtMost (S := C.O) (hasTag t) (hasTag t) (C.qCostRun q qs t nf) :=
  atMost_qSimRun (S := C.O) (ro := ask (S := C.O)) (p' := hasTag t) (P := hasTag t) (G := fun _ => True)
    (body := fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2)) (b0 := 0) (b := C.qCostBody t)
    atMost_ask_tag (fun _ => trivial) (fun inp => atMost_hash .H20 inp _) (fun _ _ _ _ _ => trivial)
    (fun mu δ c1 c2 => atMost_qSimBody pk mu δ c1 c2) hf
    (p₁ := WQ.isRO t) (fun _ => rfl) (hB.1 t) hB.2

theorem qCostGame_le (q qs t) :
    C.qCostGame q qs t + costReopen t ≤ q t + (2 * C.P.nmult + C.P.tau + 2) * (qs + 3) := by
  cases t <;> simp [qCostGame, qCostRun, costReopen, costVerify, costChals, qCostBody, costBody, costRec, tg,
    Nat.mul_add, Nat.add_mul, Nat.two_mul] <;> omega

end Ctx
end Faest
