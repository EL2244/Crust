import Faest.QProof.SufDefsQ
import Faest.QProof.RecGDefs
import Faest.QProof.HopFS
import Faest.Proof.G2SimLift
/-! The simulated game with the challenges drawn last, by flagged queries. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

structure SfC (C : Ctx) where
  ivpre : BitVec 128
  nodes : List C.Key
  coms : Vector C.Com C.P.tau
  c : Vector (BitVec C.P.ell) (C.P.tau - 1)
  cmult : Vector (BitVec C.P.nmult) 10
  d : BitVec C.P.ell
  a : Vector C.K 6
  ut : Vector C.K 4
  tail : Vector C.Ans C.P.nmult

def sfCoins (δ : C.Chal) : Prog C.O (SfC C) :=
  (bits 128).bind fun ivpre => (vec (bits C.P.lam) (C.revealed δ).length).bind fun nodes =>
  (vec (bits _) C.P.tau).bind fun coms => (vec (bits _) (C.P.tau - 1)).bind fun c =>
  (vec (bits _) 10).bind fun cmult => (bits C.P.ell).bind fun d =>
  (vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6).bind fun a =>
  (vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4).bind fun ut =>
  (vec (bits C.P.M) C.P.nmult).bind fun tail => .pure ⟨ivpre, nodes.toList, coms, c, cmult, d, a, ut, tail⟩

abbrev SfY := BitVec 128 × BitVec (3 * C.P.lam) × Recon C × List (BitVec 10)

def sfRest (mu : C.Mu) (δ : C.Chal) (ω : SfC C) : Prog C.O C.SfY :=
  (C.hash .H4 (C.zH4 ω.ivpre mu) 128).bind fun iv => (C.uhash iv).bind fun uh =>
  (C.reconstruct iv uh δ ω.coms ω.nodes ω.c ω.cmult).bind fun rc =>
  (mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1) rc.labels.zipIdx).bind fun known =>
  .pure (iv, uh, rc, known)

def sfT (pk : PK C.P) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (ω : SfC C) (y : C.SfY) : Transcript C :=
  { ivpre := ω.ivpre, iv := y.1, com := y.2.2.1.com, c := ω.c, cmult := ω.cmult, ut := ω.ut
    vt := C.dTilde ch1 y.2.2.1 (C.delta δ) ω.ut, d := ω.d
    a0 := C.owfVerify pk ω.d y.2.2.1.Q y.2.2.1.qbar ch2 (C.delta δ) ω.a, a := ω.a
    coms := ω.coms, nodes := ω.nodes, labels := y.2.2.1.labels }

def sfG (pk : PK C.P) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (ω : SfC C) (y : C.SfY) : C.Gate :=
  fun e k' => C.gateValue ω.cmult (C.unmask pk (C.ext pk.x k') y.2.2.1 (C.delta δ) ch1 ch2 (C.sfT pk δ ch1 ch2 ω y))
    (y.2.2.2.getD e 0) (ω.tail.getD e 0) e

theorem sf_body (pk mu δ ch1 ch2) : C.qSimBody pk mu δ ch1 ch2 = (C.sfCoins δ).bind fun ω =>
    (C.sfRest mu δ ω).bind fun y => .pure (C.sfT pk δ ch1 ch2 ω y, C.sfG pk δ ch1 ch2 ω y) := by
  simp only [qSimBody, sfCoins, sfRest, bind_eq, pure_eq, bind_assoc', pure_bind']
  rfl

def sfQ1 (mu : C.Mu) (ω : SfC C) (y : C.SfY) : Query := ⟨.H21, C.z1 mu y.2.2.1.com ω.c ω.cmult ω.ivpre⟩
def sfQ2 (δ : C.Chal) (a1 : C.Ans) (ω : SfC C) (y : C.SfY) : Query :=
  ⟨.H22, C.z2 (a1.setWidth _) ω.ut (C.dTilde (a1.setWidth _) y.2.2.1 (C.delta δ) ω.ut) ω.d⟩
def sfQ3 (ch2 : C.Ch2) (t : Transcript C) (a3 : List C.Ans) : Cache C.P.M :=
  a3.zipIdx.map fun (a, ctr) => ((⟨.H23, C.z3 ch2 (t.a0 :: t.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)
def sfOut (t : Transcript C) (a3 : List C.Ans) : Option Bits :=
  if C.admissible ((a3.getLastD 0).setWidth _) then some (sufSig0 a3 t).toBits else none

def sfFin (pk : PK C.P) (mu : C.Mu) (a1 a2 : C.Ans) (a3 : List C.Ans) (ω : SfC C) (y : C.SfY) (st : QSt C) :
    Option Bits × QSt C :=
  let t := C.sfT pk (sufδ a3) (a1.setWidth _) (a2.setWidth _) ω y
  (C.sfOut t a3,
    { prog := (C.sfQ1 mu ω y, a1) :: (C.sfQ2 (sufδ a3) a1 ω y, a2) :: C.sfQ3 (a2.setWidth _) t a3 ++ st.prog
      recs := ⟨mu, a1.setWidth _, a2.setWidth _, C.sfOut t a3, ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩,
        C.sfG pk (sufδ a3) (a1.setWidth _) (a2.setWidth _) ω y⟩ :: st.recs })

abbrev sfOv : QSt C → Query → Option C.Ans := C.override fun _ => false
def sfRun {α : Type} (st : QSt C) (p : Prog C.O α) : Prog (FRO C.P.M) α :=
  C.qrun (fun q => ask (S := FRO C.P.M) (q, false)) C.sfOv st p

def sfSign (pk : PK C.P) (msg : Bits) (st : QSt C) : Prog (FRO C.P.M) (Option Bits × QSt C) :=
  (C.sfRun st (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam))).bind fun mu =>
  (C.sfRun st (C.sampleUntil (2 ^ 32))).bind fun a3 =>
  (C.sfRun st (C.sfCoins (sufδ a3))).bind fun ω =>
  (C.sfRun st (C.sfRest mu (sufδ a3) ω)).bind fun y =>
  (ask (S := FRO C.P.M) (C.sfQ1 mu ω y, true)).bind fun a1 =>
  (ask (S := FRO C.P.M) (C.sfQ2 (sufδ a3) a1 ω y, true)).bind fun a2 =>
  .pure (C.sfFin pk mu a1 a2 a3 ω y st)

def sfOr (pk : PK C.P) : (q : WQ) → QSt C → Prog (FRO C.P.M) (C.WSig.R q × QSt C)
  | .ro q, st => (C.sfRun st (ask (S := C.O) q)).bind fun a => .pure (a, st)
  | .sign msg, st => C.sfSign pk msg st

def sfEr (q : Query × Bool) : Prog C.O C.Ans := if q.2 then bits C.P.M else ask (S := C.O) q.1

variable {C}
theorem sfRun_er {α} (st : QSt C) (p : Prog C.O α) :
    (C.sfRun st p).lift (S := FRO C.P.M) C.sfEr = C.qrun (ask (S := C.O)) C.sfOv st p := by
  unfold sfRun qrun
  rw [lift_lift]
  congr 1; funext q
  cases C.sfOv st q
  · exact lift_ask (S := FRO C.P.M) C.sfEr (q, false)
  · rfl

theorem sfOr_ev (pk q st H F) :
    (C.qSimOracles (ask (S := C.O)) C.sfOv pk (fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2)) q st).ev H F =
      ((C.sfOr pk q st).lift (S := FRO C.P.M) C.sfEr).ev H F := by
  cases q with
  | ro q => simp only [qSimOracles, sfOr, lift_bind, sfRun_er, lift_pure]
  | sign msg =>
    have e1 : ∀ x, (ask (S := FRO C.P.M) (x, true)).lift (S := FRO C.P.M) C.sfEr = bits C.P.M :=
      fun x => lift_ask (S := FRO C.P.M) C.sfEr (x, true)
    have e2 : ∀ f, ev (ovr (C.sfOv st) H) (C.sampleUntil (S := C.O) (2 ^ 32)) f =
        ev H (C.sampleUntil (S := C.O) (2 ^ 32)) f := ev_coins (atMost_sampleUntil _) _ _
    simp only [qSimOracles, qSign, sfOr, sfSign, bind_eq, pure_eq, lift_bind, sfRun_er, lift_pure, e1, ev_bind,
      ev_qrun, sf_body, ev_bits, e2, pure_bind']
    generalize C.sampleUntil (S := C.O) (2 ^ 32) = su
    refine congrArg _ (funext fun mu => ?_)
    simp only [ev_avg]
    refine avg_congr fun a1 => avg_congr fun a2 => congrArg _ (funext fun a3 => ?_)
    show ev _ (C.sfCoins (sufδ a3)) (fun ω => ev _ (C.sfRest mu (sufδ a3) ω) fun y => F _) = _
    exact congrArg _ (funext fun ω => congrArg _ (funext fun y => rfl))

def sfGame {d : Nat} {α : Type} (pk : PK C.P) (B : QProg C.WSig C.P.M d α) (fin : α → QSt C → Prog C.O Bool) :
    QProg (FRO C.P.M) C.P.M d Bool :=
  (B.simulate (C.sfOr pk) C.sfOv {}).bind fun r => .ofProg (C.sfRun r.2 (fin r.1 r.2))

theorem sfGame_prob {d : Nat} {α : Type} (pk : PK C.P) (B : QProg C.WSig C.P.M d α)
    (fin : α → QSt C → Prog C.O Bool) :
    probQROM ((C.simState pk B).bind fun r => .ofProg (C.qrun (ask (S := C.O)) C.sfOv r.2 (fin r.1 r.2))) =
      probQROM (sfGame pk B fin).eraseG := by
  refine probQROM_congr fun H => ?_
  have e : (sfGame pk B fin).eraseG = (sfGame pk B fin).lift (S := FRO C.P.M) C.sfEr := rfl
  rw [e, sfGame, QProg.lift_bind, QProg.lift_simulate, run_bind, run_bind]
  simp only [QProg.lift_ofProg, sfRun_er]
  exact runK_sim_congr (· = ·) (fun s t h => by rw [h]) (fun q s t h F F' hF => by
    subst h
    rw [show F = F' from funext fun r => hF r.1 r.2 r.2 rfl]; exact sfOr_ev ..)
    (fun a s t ψ h => by rw [h]) B rfl _

/-! Counts -/
theorem sfRun_base {α} {P : Query → Bool} {p : Prog C.O α} {n} (h : AtMost (S := C.O) P p n) (st) :
    AtMost (S := FRO C.P.M) (fun q => !q.2 && P q.1) (C.sfRun st p) n :=
  atMost_qrun (P := P) (fun q => by
    simpa using atMost_ask (S := FRO C.P.M) (p := fun q => !q.2 && P q.1) (q, false)) h st

theorem sfRun_ghost {α} (P : Query → Bool) (p : Prog C.O α) (st) :
    AtMost (S := FRO C.P.M) (fun q => q.2 && P q.1) (C.sfRun st p) 0 :=
  atMost_lift_zero (fun q => by
    split
    · trivial
    · simpa using atMost_ask (S := FRO C.P.M) (p := fun q => q.2 && P q.1) (q, false)) p

theorem sf_pre_count (t mu δ) : AtMost (S := C.O) (hasTag t) (C.sfCoins δ) 0 ∧
    ∀ ω, AtMost (S := C.O) (hasTag t) (C.sfRest mu δ ω) (C.qCostBody t) := by
  refine ⟨AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
    AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ =>
    AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => trivial, fun ω => ?_⟩
  refine AtMost.mono (n := tg .H4 t + (tg .H0 t + (C.costRec t + C.P.nmult * tg .H5 t))) ?_
    (by unfold qCostBody costBody; omega)
  refine (atMost_hash ..).bind fun _ => (atMost_uhash _).bind fun _ =>
    (atMost_reconstruct ..).bind_on (all_reconstruct_labels ..) fun rc hrc => AtMost.map ?_ _
  refine AtMost.mono (atMost_mapList (n := tg .H5 t) fun _ _ => atMost_hash ..) ?_
  simp [hrc]

variable {d : Nat} {α : Type} {B : QProg C.WSig C.P.M d α} {q : Tag → Nat} {qs : Nat}

theorem sfGame_base (hB : C.QBnd B q qs) (pk) (t) {fin : α → QSt C → Prog C.O Bool} {nf}
    (hf : ∀ a s, AtMost (S := C.O) (hasTag t) (fin a s) nf) :
    (sfGame pk B fin).AtMost (S := FRO C.P.M) (fun q => !q.2 && q.1.tag = t) (·.tag = t)
      (q t + (tg .H20 t + C.qCostBody t) * qs + nf) := by
  refine QProg.AtMost.bind ?_ fun r => QProg.atMost_ofProg (sfRun_base (P := hasTag t) (hf ..) _)
  refine QProg.atMost_simulate (S := C.WSig) (fun x s => ?_) (hB.1 t) hB.2 _
  cases x with
  | ro x =>
    have := (sfRun_base (P := hasTag t) (atMost_ask (S := C.O) (p := hasTag t) x) s).map fun a => (a, s)
    simpa [sfOr, WQ.isSign, WQ.isRO, hasTag] using this
  | sign m =>
    have g : ∀ x, AtMost (S := FRO C.P.M) (fun q => !q.2 && hasTag t q.1) (ask (S := FRO C.P.M) (x, true)) 0 :=
      fun x => by simpa using atMost_ask (S := FRO C.P.M) (p := fun q => !q.2 && hasTag t q.1) (x, true)
    have := (sfRun_base (P := hasTag t) (atMost_hash (C := C) .H20 (C.z0 pk m) (2 * C.P.lam)) s).bind fun mu =>
      AtMost.bind0 (sfRun_base (atMost_sampleUntil (2 ^ 32)) s) fun a3 =>
      AtMost.bind0 (sfRun_base (sf_pre_count t mu (sufδ a3)).1 s) fun ω =>
      (sfRun_base ((sf_pre_count t mu (sufδ a3)).2 ω) s).bind (m := 0) fun y =>
      AtMost.bind0 (g (C.sfQ1 mu ω y)) fun a1 => (g (C.sfQ2 (sufδ a3) a1 ω y)).map
        fun a2 => C.sfFin pk mu a1 a2 a3 ω y s
    exact AtMost.mono this (by simp [WQ.isSign, WQ.isRO])

theorem sfGame_ghost (hB : C.QBnd B q qs) (pk) (P : Tag → Bool) (fin : α → QSt C → Prog C.O Bool) :
    (sfGame pk B fin).AtMost (S := FRO C.P.M) (fun q => q.2 && P q.1.tag) (fun _ => false)
      (((if P .H21 then 1 else 0) + if P .H22 then 1 else 0) * qs) := by
  refine QProg.AtMost.bind (n' := 0) ?_ fun r => QProg.atMost_ofProg (sfRun_ghost (fun q => P q.tag) _ _)
  have := QProg.atMost_simulate (S := C.WSig) (P := fun q : Query × Bool => q.2 && P q.1.tag) (h := C.sfOr pk)
    (ov := C.sfOv) (p₁ := fun _ => false) (c := (if P .H21 then 1 else 0) + if P .H22 then 1 else 0)
    (fun x s => ?_) (QProg.atMost_false B 0) hB.2 {}
  · simpa using this
  cases x with
  | ro x => exact AtMost.mono ((sfRun_ghost (fun q => P q.tag) _ s).map _) (by simp)
  | sign m =>
    have := AtMost.bind0 (sfRun_ghost (fun q => P q.tag) (C.hash .H20 (C.z0 pk m) (2 * C.P.lam)) s) fun mu =>
      AtMost.bind0 (sfRun_ghost (fun q => P q.tag) (C.sampleUntil (2 ^ 32)) s) fun a3 =>
      AtMost.bind0 (sfRun_ghost (fun q => P q.tag) (C.sfCoins (sufδ a3)) s) fun ω =>
      AtMost.bind0 (sfRun_ghost (fun q => P q.tag) (C.sfRest mu (sufδ a3) ω) s) fun y =>
      (atMost_ask (S := FRO C.P.M) (p := fun q => q.2 && P q.1.tag) (C.sfQ1 mu ω y, true)).mono (n' := if P .H21 then 1 else 0) (by simp [sfQ1]) |>.bind fun a1 =>
      AtMost.mono (n' := if P .H22 then 1 else 0) ((atMost_ask (S := FRO C.P.M) (p := fun q => q.2 && P q.1.tag)
        (C.sfQ2 (sufδ a3) a1 ω y, true)).map fun a2 => C.sfFin pk mu a1 a2 a3 ω y s) (by simp [sfQ2])
    exact AtMost.mono this (by simp [WQ.isSign])

end Ctx
end Faest
