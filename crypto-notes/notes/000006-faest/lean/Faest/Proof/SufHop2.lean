import Faest.Proof.SufHop1
/-! Normal forms of the two signing simulators. -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable {C : Ctx}
attribute [local irreducible] sampleUntil

/-- The values that both simulators compute before the challenges are used. -/
structure Core (C : Ctx) where
  ivpre : BitVec 128
  nodes : List C.Key
  coms : Vector C.Com C.P.tau
  c : Vector (BitVec C.P.ell) (C.P.tau - 1)
  cmult : Vector (BitVec C.P.nmult) 10
  d : BitVec C.P.ell
  a : Vector C.K 6
  ut : Vector C.K 4
  iv : BitVec 128
  rc : Recon C

def core1 (C : Ctx) (mu : C.Mu) (δ : C.Chal) (ivpre : BitVec 128) (nodes : List C.Key) :
    Prog C.O (Core C) := do
  let coms ← vec (bits _) C.P.tau
  let c ← vec (bits _) (C.P.tau - 1)
  let cmult ← vec (bits _) 10
  let d ← bits C.P.ell
  let a ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6
  let ut ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4
  let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ coms nodes c cmult
  pure ⟨ivpre, nodes, coms, c, cmult, d, a, ut, iv, rc⟩

def core (C : Ctx) (mu : C.Mu) (δ : C.Chal) : Prog C.O (Core C) :=
  (bits 128).bind fun ivpre => (vec (bits C.P.lam) (C.revealed δ).length).bind fun nodes =>
    C.core1 mu δ ivpre nodes.toList

def mkT (C : Ctx) (pk : PK C.P) (δ : C.Chal) (x : Core C) (ch1 : C.Ch1) (ch2 : C.Ch2) : Transcript C :=
  { ivpre := x.ivpre, iv := x.iv, com := x.rc.com, c := x.c, cmult := x.cmult, ut := x.ut
    vt := C.dTilde ch1 x.rc (C.delta δ) x.ut, d := x.d
    a0 := C.owfVerify pk x.d x.rc.Q x.rc.qbar ch2 (C.delta δ) x.a, a := x.a
    coms := x.coms, nodes := x.nodes, labels := x.rc.labels }

def hq1 (C : Ctx) (mu : C.Mu) (x : Core C) : Query := ⟨.H21, C.z1 mu x.rc.com x.c x.cmult x.ivpre⟩
def hq2 (C : Ctx) (δ : C.Chal) (x : Core C) (ch1 : C.Ch1) : Query :=
  ⟨.H22, C.z2 ch1 x.ut (C.dTilde ch1 x.rc (C.delta δ) x.ut) x.d⟩

def sufTail (C : Ctx) (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (x : Core C) :
    Prog C.O (Transcript C × C.Ch1 × C.Ch2) :=
  (ask (S := C.O) (C.hq1 mu x)).bind fun a1 => (ask (S := C.O) (C.hq2 δ x (a1.setWidth _))).bind fun a2 =>
    .pure (C.mkT pk δ x (a1.setWidth _) (a2.setWidth _), a1.setWidth _, a2.setWidth _)

theorem simBody_eq (pk mu δ ch1 ch2) : C.simBody pk mu δ ch1 ch2 =
    (C.core mu δ).bind fun x => .pure (C.mkT pk δ x ch1 ch2) := by
  simp only [simBody, core, core1, bind_eq, pure_eq, bind_assoc', pure_bind', mkT]

theorem sufBody_eq (pk mu δ ivpre nodes) : C.sufBody pk mu δ ivpre nodes =
    (C.core1 mu δ ivpre nodes).bind (C.sufTail pk mu δ) := by
  simp only [sufBody, core1, bind_eq, pure_eq, bind_assoc', pure_bind', sufTail, hash, mkT, hq1, hq2]

def chOf (C : Ctx) (a3 : List C.Ans) : C.Key := (a3.getLastD 0).setWidth _
def δOf (C : Ctx) (a3 : List C.Ans) : C.Chal :=
  if C.admissible (C.chOf a3) then (C.chOf a3).setWidth _ else 0
def sigOf (C : Ctx) (a3 : List C.Ans) (t : Transcript C) : Option (Signature C.P) :=
  if C.admissible (C.chOf a3) then some
    { c := t.c, cmult := t.cmult, ut := t.ut, d := t.d, a := t.a, coms := t.coms
      nodes := Vector.ofFn fun i => t.nodes.getD i 0
      ch3 := C.chOf a3, ivpre := t.ivpre, ctr := BitVec.ofNat 32 (a3.length - 1) } else none
def q3Of' (C : Ctx) (a3 : List C.Ans) (t : Transcript C) (ch2 : C.Ch2) : Cache C.P.M :=
  a3.zipIdx.map fun (a, ctr) =>
    ((⟨.H23, C.z3 ch2 (t.a0 :: t.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)
def recOf (C : Ctx) (mu : C.Mu) (rho : C.Key) (a3 : List C.Ans) (t : Transcript C) (ch1 : C.Ch1) (ch2 : C.Ch2) : Rec C :=
  ⟨mu, rho, C.sigOf a3 t, ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩, ch1, ch2⟩

def postL (C : Ctx) (mu : C.Mu) (rho : C.Key) (a3 : List C.Ans) (r : (Transcript C × C.Ch1 × C.Ch2) × St C) :
    Option (Signature C.P) × St C :=
  (C.sigOf a3 r.1.1, { r.2 with prog := C.q3Of' a3 r.1.1 r.1.2.2 ++ r.2.prog
                                recs := C.recOf mu rho a3 r.1.1 r.1.2.1 r.1.2.2 :: r.2.recs })

def postR (C : Ctx) (mu : C.Mu) (rho : C.Key) (a1 a2 : C.Ans) (a3 : List C.Ans) (t : Transcript C) (st : St C) :
    Option (Signature C.P) × St C :=
  let ch1 : C.Ch1 := a1.setWidth _
  let ch2 : C.Ch2 := a2.setWidth _
  let q1 : Query := ⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩
  let q2 : Query := ⟨.H22, C.z2 ch1 t.ut t.vt t.d⟩
  let masks : Masks C := ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩
  (C.sigOf a3 t,
    { st with
      prog := (q1, a1) :: (q2, a2) :: C.q3Of' a3 t ch2 ++ st.prog
      recs := C.recOf mu rho a3 t ch1 ch2 :: st.recs
      bad := st.bad || (st.defined.contains q1 || st.defined.contains q2
        || st.defined.any (fun q => q.tag = .H23 && (toBits ch2).isPrefixOf q.inp)
        || st.recs.any (fun r => masks.clash C r.masks)) })

theorem simSign_eq (pk msg rho) (st : St C) :
    C.simSign (ask (S := C.O)) pk
      (fun mu δ ch1 ch2 => C.run (ask (S := C.O)) (C.simBody pk mu δ ch1 ch2)) msg rho st =
    (C.run (ask (S := C.O)) (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) st).bind fun r =>
      match r.2.recs.find? fun x => x.mu == r.1 && x.rho == rho with
      | some x => .pure (x.sig, { r.2 with signed := msg :: r.2.signed })
      | none => (bits C.P.M).bind fun a1 => (bits C.P.M).bind fun a2 =>
          (C.sampleUntil (2 ^ 32)).bind fun a3 =>
            (C.run (ask (S := C.O)) (C.core r.1 (C.δOf a3)) { r.2 with signed := msg :: r.2.signed }).bind
              fun y => .pure (C.postR r.1 rho a1 a2 a3
                (C.mkT pk (C.δOf a3) y.1 (a1.setWidth _) (a2.setWidth _)) y.2) := by
  simp only [simSign, bind_eq, pure_eq, simBody_eq]
  refine congrArg (Prog.bind _) (funext fun r => ?_)
  split
  · rename_i h; simp only [h]
  · rename_i h
    simp only [h]
    refine congrArg (Prog.bind _) (funext fun a1 => congrArg (Prog.bind _) (funext fun a2 =>
      congrArg (Prog.bind _) (funext fun a3 => ?_)))
    simp only [run, simulate_bind, simulate_pure, bind_assoc', pure_bind']
    exact congrArg (Prog.bind _) (funext fun y => rfl)

theorem run_core (mu δ) (st : St C) :
    C.run (ask (S := C.O)) (C.core mu δ) st = (bits 128).bind fun ivpre =>
      (vec (bits C.P.lam) (C.revealed δ).length).bind fun nodes =>
        C.run (ask (S := C.O)) (C.core1 mu δ ivpre nodes.toList) st := by
  simp only [core, run, simulate_bind, simulate_bits, bind_assoc', pure_bind']
  congr 1; funext ivpre
  rw [simulate_vec (simulate_bits _ _ _)]
  simp only [bind_assoc', pure_bind']

theorem sufSign_eq (pk msg rho) (st : St C) :
    (C.sufSign pk msg rho st).lift C.sprAnswer =
    (C.run (ask (S := C.O)) (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) st).bind fun r =>
      match r.2.recs.find? fun x => x.mu == r.1 && x.rho == rho with
      | some x => .pure (x.sig, r.2)
      | none => (C.sampleUntil (2 ^ 32)).bind fun a3 =>
          (C.run (ask (S := C.O)) (C.core r.1 (C.δOf a3)) r.2).bind fun y =>
            (C.run (ask (S := C.O)) (C.sufTail pk r.1 (C.δOf a3) y.1) y.2).bind fun z =>
              .pure (C.postL r.1 rho a3 z) := by
  simp only [sufSign, bind_eq, pure_eq, lift_bind, run_lift_h, sprRO_lift]
  refine congrArg (Prog.bind _) (funext fun r => ?_)
  split
  · rename_i h; simp only [h, lift_pure]
  · rename_i h
    simp only [h, lift_bind, sampleUntil_lift_h, run_lift_h, sprRO_lift, lift_pure]
    refine congrArg (Prog.bind _) (funext fun a3 => ?_)
    rw [lift_ask (S := C.SprSig)]
    simp only [sprAnswer, bind_eq, pure_eq, bind_assoc', pure_bind', run_core, sufBody_eq]
    simp only [run, simulate_bind, bind_assoc']
    exact congrArg (Prog.bind _) (funext fun _ => congrArg (Prog.bind _) (funext fun _ =>
      congrArg (Prog.bind _) (funext fun _ => congrArg (Prog.bind _) (funext fun _ => rfl))))

end Ctx
end Faest
