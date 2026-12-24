import Faest.QProof.IcmForgeSim
/-! The tree distinguisher, as a program that calls the cipher. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx Ideal.Forge Ideal.Calls
variable {C : Ctx} {d : Nat} {α : Type}

/-- `qTreeBody` after the two hashes, for given leaves and streams. -/
def qTreeTail (C : Ctx) (k : C.Key) (pk : PK C.P) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (o : TreeOut C) (iv : Block)
    (x : Rows C × List (List C.Stream)) : Prog C.O (Transcript C × C.Gate) := do
  let com ← C.hashComs (C.openedComs δ o.coms x.1)
  let R := x.2.zipIdx.map fun (l, i) => l.set (C.idx δ i) (o.hid.getD i 0)
  let pre := C.signerPre R o.uhi
  let hs ← mapList (fun (le : C.Key × Nat) => do
      let h0 ← C.h5 iv le.2 le.1
      let h1 ← C.h5 iv le.2 (le.1 ^^^ pre.u.setWidth _)
      pure (h0, h1)) (C.labels pre.Y).zipIdx
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let w := C.ext pk.x k
  let a := C.owfProve pk w V pre.ubar vbar ch2
  pure ({ ivpre := o.ivpre, iv := iv, com := com, c := pre.c
          cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
          ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar, vt := C.voleHash ch1 V vbar
          d := w ^^^ pre.u, a0 := a[0], a := Vector.ofFn fun j => a.getD (j + 1) 0
          coms := o.coms, nodes := o.nodes
          labels := (C.labels pre.Y).zipIdx.map fun (l, e) =>
            if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l },
        fun _ _ => 0)

def treeInner (C : Ctx) (k : C.Key) (pk : PK C.P) : Inner C (TreeOut C) := fun mu δ c1 c2 o =>
  (up (C.hash .H4 (C.zH4 o.ivpre mu) 128)).bind fun iv => (up (C.uhash iv)).bind fun uh =>
    (enc iv (openB C uh δ o.nodes)).bind fun x => up (qTreeTail C k pk δ c1 c2 o iv x)

theorem treeInner_maps (E : C.Ciph) (k pk mu δ c1 c2 o) : Maps (fun r => (tr' E r.1, r.2))
    ((treeInner C k pk mu δ c1 c2 o).given E) ((C.withE E).qTreeBody k pk mu δ c1 c2 (out' E o)) := by
  simp only [treeInner, Ideal.given_bind, given_up, given_enc, ev_openB, qTreeTail, qTreeBody, bind_eq, pure_eq,
    pure_bind']
  exact Maps.same _ fun _ => Maps.same _ fun _ => Maps.same _ fun _ => Maps.same _ fun _ => rfl

theorem given_keyGen {S : Sig} {β : Type} (E : C.Ciph) (f : C.Key × PK C.P → C.QAdv S d β) :
    QProg.given E ((QProg.ofProg C.keyGen).bind f) = (QProg.ofProg C.keyGen).bind fun kp => (f kp).given E := rfl

theorem tree_adv (hP : ParamsOK C.P) (h0 : C.admissible 0 = true) {F : (E : C.Ciph) → (C.withE E).QFam d α} {p qs}
    (hF : FamOK C F p qs) {fin} (hf : FinOK C fin) : ∃ B : C.QAdv C.TreeSig d Bool,
    (∀ E, (B.given E).lift (treeTo E) = (C.withE E).qTreeAdv (F E) (fin _)) ∧
    B.Calls p (p * p + C.work 0 qs + (qs + 2) * C.W) ∧ B.Asks C.isTree qs ∧ B.Asks C.isWideTree 0 := by
  let B (kp : C.Key × PK C.P) := Classical.choose (hF (· == kp.1) kp.2)
  have hB (kp : C.Key × PK C.P) := Classical.choose_spec (hF (· == kp.1) kp.2)
  let t (pk a v) := Classical.choose (hf pk a v)
  have ht (pk a v) := Classical.choose_spec (hf pk a v)
  let ro (q : Query) : Prog C.TreeSig C.Ans := ask (S := C.TreeSig) (.ro q)
  let R (kp : C.Key × PK C.P) : C.QAdv C.TreeSig d Bool :=
    simRunQ C ro kp.2 (fun mu δ => ask (S := C.TreeSig) (.tree mu δ)) (treeInner C kp.1 kp.2) (B kp) (t kp.2)
  have key (P : (C.TreeSig.qcipher C.P.lam 128 d).Q → Bool) {n} (h : ∀ kp, (R kp).AtMost P (fun _ => false) n) :
      ((QProg.ofProg C.keyGen).bind R).AtMost P (fun _ => false) n :=
    QProg.AtMost.bind0 (QProg.atMost_ofProg (atMost_keyGen _ 0)) h
  have c (kp) : (R kp).Calls p (p * p + C.work 0 qs + (qs + 2) * C.W) :=
    calls_mono (simRunQ_calls (a := C.W) (fun _ _ _ _ _ => AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ =>
      (calls_enc (openB_count hP ..)).bind (m := 0) fun _ => calls_up _) (hB kp).2.1 (hB kp).2.2 fun x v => (ht _ x v).2)
      (Nat.le_refl _) (by rw [Nat.add_mul, Nat.mul_comm qs]; omega)
  refine ⟨(QProg.ofProg C.keyGen).bind R, fun E => ?_, ⟨key _ fun kp => (c kp).1, key _ fun kp => (c kp).2⟩,
    key _ fun kp => ?_, key _ fun kp => ?_⟩
  · rw [given_keyGen, QProg.lift_bind, QProg.lift_ofProg, keyGen_lift]
    unfold qTreeAdv
    congr 1; funext kp
    refine (simRunQ_eq (ro := ro) (outer := fun mu δ => ask (S := C.TreeSig) (.tree mu δ)) E (treeTo E)
      (ro' := fun q => ask (S := (C.withE E).TreeSig) (.ro q)) (fun q => lift_ask (S := C.TreeSig) (treeTo E) (.ro q))
      (body := fun mu δ ch1 ch2 => (ask (S := (C.withE E).TreeSig) (.tree mu δ)).bind fun o =>
        .pure ((C.withE E).qTreeBody kp.1 kp.2 mu δ ch1 ch2 o))
      (fun mu δ c1 c2 => ⟨_, ?_, treeInner_maps E kp.1 kp.2 mu δ c1 c2⟩) _ _).trans ?_
    · have e := lift_ask (S := C.TreeSig) (treeTo E) (.tree mu δ)
      erw [e, treeTo, bind_assoc']; rfl
    · simp only [B, t, (hB kp).1 E, fun a v => (ht kp.2 a v).1 E]
  · have := simRunQ_asks (inner := treeInner C kp.1 kp.2) (pk := kp.2) (ro := ro) (P := C.isTree) (j := 1)
      (outer := fun mu δ => ask (S := C.TreeSig) (.tree mu δ))
      (fun q => atMost_ask (S := C.TreeSig) _) (fun _ _ => atMost_ask (S := C.TreeSig) _) (hB kp).2.1 (t kp.2)
    rwa [Nat.one_mul] at this
  · have := simRunQ_asks (inner := treeInner C kp.1 kp.2) (pk := kp.2) (ro := ro) (P := C.isWideTree) (j := 0)
      (outer := fun mu δ => ask (S := C.TreeSig) (.tree mu δ))
      (fun q => atMost_ask (S := C.TreeSig) _) (fun mu a3 => by
        have w : (C.revealed (chalOf C a3)).length ≤ C.P.Topen := by
          unfold chalOf; dsimp only; split
          · next h => exact ((admissible_iff hP _).1 h).2
          · simpa using ((admissible_iff hP _).1 h0).2
        refine (atMost_ask (S := C.TreeSig) _).mono ?_
        simp [isWideTree, w]) (hB kp).2.1 (t kp.2)
    rwa [Nat.zero_mul] at this

end Faest.QI.Forge
