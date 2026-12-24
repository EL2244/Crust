import Faest.QProof.IcmForgeBase
/-! The simulator's body and the final program of the adversary for A3, with cipher calls. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx Ideal.Forge Ideal

def qSimBodyO (C : Ctx) (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) :
    C.Adv C.O (Transcript C × C.Gate) := do
  let ivpre ← bits 128
  let nodes ← vec (bits C.P.lam) (C.revealed δ).length
  let coms ← vec (bits _) C.P.tau
  let c ← vec (bits _) (C.P.tau - 1)
  let cmult ← vec (bits _) 10
  let d ← bits C.P.ell
  let a ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6
  let ut ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4
  let tail ← vec (bits C.P.M) C.P.nmult
  let iv ← up (C.hash .H4 (C.zH4 ivpre mu) 128)
  let uh ← up (C.uhash iv)
  let rc ← reconstructO C iv uh δ coms nodes.toList c cmult
  let known ← up (mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1) rc.labels.zipIdx)
  let t : Transcript C :=
    { ivpre := ivpre, iv := iv, com := rc.com, c := c, cmult := cmult, ut := ut
      vt := C.dTilde ch1 rc (C.delta δ) ut, d := d
      a0 := C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ) a, a := a
      coms := coms, nodes := nodes.toList, labels := rc.labels }
  pure (t, fun e k' => C.gateValue cmult (C.unmask pk (C.ext pk.x k') rc (C.delta δ) ch1 ch2 t)
    (known.getD e 0) (tail.getD e 0) e)

variable {C : Ctx}

theorem unmask_eq (E : C.Ciph) (pk w) (rc : Recon C) (Δ c1 c2) (t : Transcript C) :
    (C.withE E).unmask pk w (rc' E rc) Δ c1 c2 (tr' E t) = C.unmask pk w rc Δ c1 c2 t := by
  have e1 : ∀ pk w V a b c, (C.withE E).owfProve pk w V a b c = C.owfProve pk w V a b c := fun _ _ _ _ _ _ => rfl
  have e2 : ∀ c U v, (C.withE E).voleHash c U v = C.voleHash c U v := fun _ _ _ => rfl
  have e3 : ∀ w : BitVec C.P.ell, (C.withE E).bitsToField w = C.bitsToField w := fun _ => rfl
  simp only [unmask, e1, e2, e3, rc', tr']

theorem qSimBodyO_maps (E : C.Ciph) (pk mu δ c1 c2) :
    Maps (fun r => (tr' E r.1, r.2)) ((qSimBodyO C pk mu δ c1 c2).given E) ((C.withE E).qSimBody pk mu δ c1 c2) := by
  simp only [qSimBodyO, qSimBody, bind_eq, pure_eq, Ideal.given_bind, given_up, given_bits, given_vec, given_pure]
  iterate 11 refine Maps.same _ fun _ => ?_
  refine (reconstructO_maps E ..).bind fun rc => Maps.same _ fun _ => Maps.pure (Prod.ext ?_ ?_)
  · rfl
  · funext e k
    dsimp only
    rw [← unmask_eq E]
    have g : (C.withE E).gateValue = C.gateValue := rfl
    have x : (C.withE E).ext = C.ext := rfl
    rw [g, x]
    congr 2

theorem calls_qSimBodyO (hP : ParamsOK C.P) (pk mu δ c1 c2) : (qSimBodyO C pk mu δ c1 c2).Calls C.W := by
  simp only [qSimBodyO, bind_eq, pure_eq]
  refine AtMost.bind0 (atMost_bits _ _) fun _ => ?_
  iterate 4 refine AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => ?_
  refine AtMost.bind0 (atMost_bits _ _) fun _ => ?_
  iterate 2 refine AtMost.bind0 (atMost_vec0 ((atMost_bits _ _).map _) _) fun _ => ?_
  refine AtMost.bind0 (atMost_vec0 (atMost_bits _ _) _) fun _ => ?_
  exact AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ =>
    (calls_reconstructO hP ..).bind (m := 0) fun _ => (calls_up _).map _

/-- The final program of the adversary. -/
def injFin (D : Ctx) (fin : D.Final (Bits × Bits)) (pk : PK D.P) (r : Bits × Bits) (v : D.View) :
    Prog D.O (BitVec 128 × D.Mu × List (Nat × D.Com)) := do
  let ok ← fin pk r v
  let σ := Signature.read D.P r.2
  let (mu, _, lv) ← D.reopen pk r.1 σ
  pure (σ.ivpre, mu, if ok then lv.zipIdx.flatMap fun (l, i) =>
    (l.eraseIdx (D.idx (σ.ch3.setWidth _) i)).map fun sc => (i, sc.2) else [])

theorem inj_fin (hP : ParamsOK C.P) {fin} (hf : FinOK C fin) (pk : PK C.P) (r) (v : C.View) :
    ∃ t : C.Adv C.O (BitVec 128 × C.Mu × List (Nat × C.Com)),
      (∀ E, t.given E = injFin (C.withE E) (fin _) pk r v) ∧ t.Calls (3 * C.W) := by
  obtain ⟨t, e, c⟩ := hf pk r v
  refine ⟨t.bind fun ok => (reopenO C pk r.1 (Signature.read C.P r.2)).bind fun o =>
    .pure (injOut (Signature.read C.P r.2) ok o.1 o.2.2), fun E => ?_, ?_⟩
  · simp only [Ideal.given_bind, e, given_reopenO, given_pure]; rfl
  · exact AtMost.mono (n := 2 * C.W + C.W) (AtMost.bind c fun _ => AtMost.map (calls_reopenO hP _ _ _) _) (by omega)

theorem qInjAdv_eq (D : Ctx) {d} (F : D.QFam d (Bits × Bits)) (fin) : D.qInjAdv F fin =
    (QProg.ofProg (bits _)).bind fun x => (QProg.ofProg (bits _)).bind fun y =>
      D.qSimRun (ask (S := D.O)) (D.override fun _ => false) ⟨x, y⟩
        (fun mu δ ch1 ch2 => .pure (D.qSimBody ⟨x, y⟩ mu δ ch1 ch2)) (F (fun _ => false) ⟨x, y⟩) (injFin D fin ⟨x, y⟩) := rfl

end Faest.QI.Forge
