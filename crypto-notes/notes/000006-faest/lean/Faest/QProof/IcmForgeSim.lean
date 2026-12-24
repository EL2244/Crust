import Faest.QProof.IcmForgeBase
/-! The simulated signer, as a program that calls the cipher. -/
namespace Faest.QI.Forge
open Prog hiding pure bind
open Ctx Ideal.Forge
variable {C : Ctx} {d : Nat} {α β γ : Type} {S S' : Sig}

abbrev ov0 (C : Ctx) := C.override fun _ => false

def qrec' (E : C.Ciph) (r : QRec C) : QRec (C.withE E) := ⟨r.1, r.2, r.3, r.4, mk' E r.5, r.6⟩
def qst' (E : C.Ciph) (s : QSt C) : QSt (C.withE E) := ⟨s.prog, s.recs.map (qrec' E)⟩

theorem ov0_eq (E : C.Ciph) (s : QSt C) : ov0 (C.withE E) (qst' E s) = ov0 C s := by
  funext q
  have z : ∀ (D : Ctx) (l : List (QRec D)) (f : QRec D → Prop) [DecidablePred f] (g : QRec D → Option D.Ans),
      l.findSome? (fun r => if f r ∧ false = true then g r else none) = none := fun D l f _ g =>
    List.findSome?_eq_none_iff.2 fun r _ => by simp
  unfold ov0 override
  simp only [z, ite_self]
  rfl

theorem view_eq (E : C.Ciph) (s : QSt C) : (qst' E s).view = s.view := by
  simp only [QSt.view, qst', List.map_map]; rfl

variable (C) (ro : Query → Prog S C.Ans)

def roOv (st : QSt C) (q : Query) : Prog S C.Ans := match ov0 C st q with
  | some a => .pure a
  | none => ro q

def qrunO (st : QSt C) (p : C.Adv C.O α) : Prog (S.cipher C.P.lam 128) α :=
  p.lift (both (S := C.O) (fun q => up (roOv C ro st q)) cipAsk)

/-- What `qSign` does with the transcript. -/
def signEnd (mu : C.Mu) (a1 a2 : C.Ans) (a3 : List C.Ans) (st : QSt C) (t : Transcript C) (gate : C.Gate) :
    Option Bits × QSt C :=
  let ch1 : C.Ch1 := a1.setWidth _
  let ch2 : C.Ch2 := a2.setWidth _
  let ch3 : C.Key := (a3.getLastD 0).setWidth _
  let q1 : Query := ⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩
  let q2 : Query := ⟨.H22, C.z2 ch1 t.ut t.vt t.d⟩
  let q3 := a3.zipIdx.map fun (a, ctr) =>
    ((⟨.H23, C.z3 ch2 (t.a0 :: t.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)
  let σ : Signature C.P :=
    { c := t.c, cmult := t.cmult, ut := t.ut, d := t.d, a := t.a, coms := t.coms
      nodes := Vector.ofFn fun i => t.nodes.getD i 0
      ch3 := ch3, ivpre := t.ivpre, ctr := BitVec.ofNat 32 (a3.length - 1) }
  let out := if C.admissible ch3 then some σ.toBits else none
  (out, { prog := (q1, a1) :: (q2, a2) :: q3 ++ st.prog
          recs := ⟨mu, ch1, ch2, out, ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩, gate⟩ :: st.recs })

def chalOf (a3 : List C.Ans) : C.Chal :=
  let ch3 : C.Key := (a3.getLastD 0).setWidth _
  if C.admissible ch3 then ch3.setWidth _ else 0

/-- `outer` asks the oracles of the game, `inner` computes the transcript. -/
abbrev Inner (γ : Type) := C.Mu → C.Chal → C.Ch1 → C.Ch2 → γ → C.Adv C.O (Transcript C × C.Gate)

variable (pk : PK C.P) (outer : C.Mu → C.Chal → Prog S γ) (inner : Inner C γ)

def qSignO (msg : Bits) (st : QSt C) : Prog (S.cipher C.P.lam 128) (Option Bits × QSt C) :=
  (up (C.qrun ro (ov0 C) st (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)))).bind fun mu =>
  (bits C.P.M).bind fun a1 => (bits C.P.M).bind fun a2 => (up (C.sampleUntil (2 ^ 32))).bind fun a3 =>
  (up (outer mu (chalOf C a3))).bind fun o =>
  (qrunO C ro st (inner mu (chalOf C a3) (a1.setWidth _) (a2.setWidth _) o)).bind fun tg =>
  .pure (signEnd C mu a1 a2 a3 st tg.1 tg.2)

def simO : Handler C.WSig (S.cipher C.P.lam 128) (QSt C)
  | .ro q, st => (up (roOv C ro st q)).bind fun a => .pure (a, st)
  | .sign msg, st => qSignO C ro pk outer inner msg st

def simRunQ (B : C.QAdv C.WSig d α) (fin : α → C.View → C.Adv C.O β) : C.QAdv S d β :=
  (B.simulate (extQ (simO C ro pk outer inner)) (ov0 C) {}).bind fun r =>
    .ofProg (upQ (qrunO C ro r.2 (fin r.1 r.2.view)))

variable {C ro pk outer inner}

theorem lift_roOv (E : C.Ciph) (g : (q : S.Q) → Prog S' (S.R q)) {ro' : Query → Prog S' C.Ans}
    (hro : ∀ q, (ro q).lift g = ro' q) (st q) : (roOv C ro st q).lift g = roOv (C.withE E) ro' (qst' E st) q := by
  unfold roOv; rw [ov0_eq]; cases ov0 C st q
  · exact hro q
  · rfl

theorem qrun_eq (ro : Query → Prog S C.Ans) (st) (p : Prog C.O α) :
    C.qrun ro (ov0 C) st p = p.lift (S := C.O) (roOv C ro st) := rfl

theorem lift_qrun (E : C.Ciph) (g : (q : S.Q) → Prog S' (S.R q)) {ro' : Query → Prog S' C.Ans}
    (hro : ∀ q, (ro q).lift g = ro' q) (st) (p : Prog C.O α) :
    (C.qrun ro (ov0 C) st p).lift g = (C.withE E).qrun ro' (ov0 _) (qst' E st) p := by
  rw [qrun_eq, qrun_eq, lift_lift]; congr 1; funext q; exact lift_roOv E g hro st q

theorem lift_qrunO (E : C.Ciph) (g : (q : S.Q) → Prog S' (S.R q)) {ro' : Query → Prog S' C.Ans}
    (hro : ∀ q, (ro q).lift g = ro' q) (st) (p : C.Adv C.O α) :
    ((qrunO C ro st p).given E).lift g = (C.withE E).qrun ro' (ov0 _) (qst' E st) (p.given E) := by
  rw [qrun_eq, given_lift, given_lift, qrunO, lift_lift]
  congr 1; funext q; cases q with
  | inl q => exact ((given_lift _ E g).symm.trans (congrArg (Prog.lift g) (given_up _ E))).trans (lift_roOv E g hro st q)
  | inr c => exact lift_ask ..

theorem qSign_eq (body : C.QBody S) (msg st) : C.qSign ro (ov0 C) pk body msg st =
    (C.qrun ro (ov0 C) st (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam))).bind fun mu =>
    (bits C.P.M).bind fun a1 => (bits C.P.M).bind fun a2 => (C.sampleUntil (2 ^ 32)).bind fun a3 =>
    (body mu (chalOf C a3) (a1.setWidth _) (a2.setWidth _)).bind fun p =>
    (C.qrun ro (ov0 C) st p).bind fun tg => .pure (signEnd C mu a1 a2 a3 st tg.1 tg.2) := rfl

/-- With the cipher fixed and the queries translated by `g`, the run is `qSimRun`. -/
theorem simRunQ_eq (E : C.Ciph) (g : (q : S.Q) → Prog S' (S.R q)) {ro' : Query → Prog S' C.Ans}
    (hro : ∀ q, (ro q).lift g = ro' q) {body : (C.withE E).QBody S'}
    (hb : ∀ mu δ c1 c2, ∃ inner' : γ → Prog C.O (Transcript (C.withE E) × C.Gate),
      body mu δ c1 c2 = ((outer mu δ).lift g).bind (fun o => .pure (inner' o)) ∧
      ∀ o, Maps (fun r => (tr' E r.1, r.2)) ((inner mu δ c1 c2 o).given E) (inner' o))
    (B : C.QAdv C.WSig d α) (fin : α → C.View → C.Adv C.O β) :
    (QProg.given E (simRunQ C ro pk outer inner B fin)).lift g =
      (C.withE E).qSimRun ro' (ov0 _) pk body (B.given E) fun a v => (fin a v).given E := by
  have e : ∀ q s, Maps (fun r => (r.1, qst' E r.2)) (((simO C ro pk outer inner q s).given E).lift g)
      ((C.withE E).qSimOracles ro' (ov0 _) pk body q (qst' E s)) := by
    intro q s
    cases q with
    | ro q =>
      simp only [simO, qSimOracles, Ideal.given_bind, given_up, given_pure, lift_bind, lift_pure, qrun_eq]
      exact (Maps.of_eq ((lift_ask (S := C.O) _ q).trans (lift_roOv E g hro s q).symm)).bind fun _ => rfl
    | sign msg =>
      simp only [simO, qSimOracles, qSignO, qSign_eq, Ideal.given_bind, given_up, given_pure, given_bits, lift_bind,
        lift_pure, lift_bits, sampleUntil_lift, sampleUntil_eq, lift_qrun E g hro, lift_qrunO E g hro]
      refine Maps.same _ fun mu => Maps.same _ fun a1 => Maps.same _ fun a2 => Maps.same _ fun a3 => ?_
      obtain ⟨inner', h1, h2⟩ := hb mu (chalOf C a3) (a1.setWidth _) (a2.setWidth _)
      refine (congrArg (fun b => Maps _ _ (Prog.bind b _)) h1).mpr ?_
      rw [bind_assoc']
      refine Maps.same _ fun o => ?_
      exact ((h2 o).lift (roOv (C.withE E) ro' (qst' E s))).bind fun _ => rfl
  unfold simRunQ qSimRun
  rw [QI.given_bind, QProg.lift_bind, given_extQ, QProg.lift_simulate]
  have := simulate_maps e (ov0_eq E) (B.given E) {}
  refine Eq.trans ?_ (congrArg (QProg.bind · _) this).symm
  rw [QProg.bind_assoc]
  congr 1; funext r
  rw [given_upQ, QProg.lift_ofProg, lift_qrunO E g hro, QProg.pure_bind]
  simp only [view_eq]

theorem calls_qrunO (st) {p : C.Adv C.O α} {a} (h : p.Calls a) : (qrunO C ro st p).Calls a := by
  refine AtMost.lift (S := C.O.cipher _ _) (fun q => ?_) h
  cases q with
  | inl q => exact calls_up _
  | inr c => exact atMost_ask (S := S.cipher _ _) _

theorem roOv_zero {P : S.Q → Bool} (hro : ∀ q, (ro q).AtMost P 0) (st q) : (roOv C ro st q).AtMost P 0 := by
  unfold roOv; split
  · trivial
  · exact hro q

theorem asks_qrunO {P : S.Q → Bool} (hro : ∀ q, (ro q).AtMost P 0) (st) (p : C.Adv C.O α) :
    (qrunO C ro st p).Asks P 0 := by
  refine atMost_lift_zero (S := C.O.cipher _ _) (fun q => ?_) p
  cases q with
  | inl q => exact asks_up (roOv_zero hro st q)
  | inr c => exact atMost_ask (S := S.cipher _ _) _

theorem simRunQ_calls {a nf p c qs : Nat} (hi : ∀ mu δ c1 c2 o, (inner mu δ c1 c2 o).Calls a)
    {B : C.QAdv C.WSig d α} (h1 : B.Asks WQ.isSign qs) (h2 : B.Calls p c) {fin : α → C.View → C.Adv C.O β}
    (hf : ∀ x v, (fin x v).Calls nf) : QProg.Calls (simRunQ C ro pk outer inner B fin) p (c + a * qs + nf) := by
  refine calls_bind (p' := 0) (calls_extQ (P := WQ.isSign) (fun q s => ?_) h1 h2 _ _) fun r =>
    calls_upQ (calls_qrunO _ (hf _ _))
  cases q with
  | ro q => exact AtMost.map (calls_up _) _
  | sign msg =>
    exact AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
      AtMost.bind0 (calls_up _) fun _ => AtMost.bind0 (calls_up _) fun _ => AtMost.map (calls_qrunO _ (hi ..)) _

theorem simRunQ_asks {P : S.Q → Bool} {j qs : Nat} (hro : ∀ q, (ro q).AtMost P 0)
    (ho : ∀ mu a3, (outer mu (chalOf C a3)).AtMost P j) {B : C.QAdv C.WSig d α} (h1 : B.Asks WQ.isSign qs)
    (fin : α → C.View → C.Adv C.O β) : QProg.Asks (simRunQ C ro pk outer inner B fin) P (j * qs) := by
  refine asks_bind (j' := 0) (asks_extQ (P := WQ.isSign) (fun q s => ?_) h1 _ _) fun r =>
    asks_upQ (asks_qrunO hro _ _)
  cases q with
  | ro q => exact AtMost.map (asks_up (roOv_zero hro _ _)) _
  | sign msg =>
    exact AtMost.bind0 (asks_up (atMost_lift_zero (S := C.O) (roOv_zero hro s) _)) fun _ =>
      AtMost.bind0 (atMost_bits _ _) fun _ => AtMost.bind0 (atMost_bits _ _) fun _ =>
      AtMost.bind0 (asks_up (atMost_sampleUntil _)) fun _ =>
      AtMost.bind (m := 0) (asks_up (ho ..)) fun _ => AtMost.map (asks_qrunO hro _ _) _

end Faest.QI.Forge
