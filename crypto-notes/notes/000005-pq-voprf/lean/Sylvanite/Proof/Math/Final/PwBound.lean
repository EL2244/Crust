import Sylvanite.Proof.Math.Final.PwReal
import Sylvanite.Proof.Math.Final.Played
import Sylvanite.Proof.Math.Final.ClientMain
/-! Query bounds of the adversaries in the password theorem. -/
open ENNReal
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R}

/-- A weight on the server calls that a call stands for: a stolen output is a direct evaluation. -/
def Pw.srvW (w : Srv → ℕ) : Pw → ℕ
  | .srv q => w q
  | .steal .. => w (.value 0 [] [])
  | .watch .. => w (.session 0 [] [] false)
  | .start .. => w (.start 0 [] [])
  | _ => 0

/-- A weight on the calls of the victim's client. -/
def Pw.cliW (w : Cli Unit → ℕ) : Pw → ℕ
  | .cli q => w q
  | _ => 0

/-- Hash queries; keys, upkeep, requests, direct evaluations, tests, sessions and carried responses
at the servers; loads, starts and finishes of the victim's client. -/
structure PwBound (A : M.Adv Pw (Pw.Ans Leak) Bytes) (qH qK qU qE qF qV qS qN mL mS mF : ℕ) : Prop where
  hash : Model.Hashes A qH
  key : Calls A (Pw.srvW Srv.wKey) qK
  upkeep : Calls A (Pw.srvW Srv.wUpkeep) qU
  eval : Calls A (Pw.srvW Srv.wEval) qE
  value : Calls A (Pw.srvW Srv.wValue) qF
  check : Calls A (Pw.srvW Srv.wCheck) qV
  session : Calls A (Pw.srvW Srv.wSession) qS
  finish : Calls A (Pw.srvW Srv.wFinish) qN
  load : Calls A (Pw.cliW Cli.wLoad) mL
  start : Calls A (Pw.cliW Cli.wStart) mS
  close : Calls A (Pw.cliW Cli.wFinish) mF

namespace Scheme
variable {S : Scheme Q R Leak} {X : S.ClientSim} {cKey cLoad cBlind cEval cFin cVal : ℕ}
  {A : M.Adv Pw (Pw.Ans Leak) Bytes} {qH qK qU qE qF qV qS qN mL mS mF : ℕ}

/-- The weight does not depend on the arguments of the calls that the victim makes. -/
def Plain (w : Srv → ℕ) : Prop := (∀ i t x, w (.value i t x) = w (.value 0 [] [])) ∧
  (∀ i t x, w (.session i t x false) = w (.session 0 [] [] false)) ∧
  ∀ i t x, w (.start i t x) = w (.start 0 [] [])

theorem cost_victim (T : Scheme Q R Leak) {w : Srv → ℕ} (hw : Plain w)
    {W : (M.E ⊕ Q) ⊕ Srv → ℕ} (hW : ∀ q, W (.inr q) = w q) (q : Pw) (hq : q.isCli = false) (v) :
    (T.victim (M := M) q v).Cost W (Pw.srvW w q) := by
  have c : ∀ q, (call (M := M) (RG := Srv.Ans Leak) q).Cost W (w q) := fun q => hW q ▸ Cost.ask ..
  obtain ⟨pw, b, st, cl⟩ := v
  cases q with
  | cli q => cases hq
  | srv q => exact ((c q).map _).map _
  | enrol D => cases pw; exacts [(Cost.coin _ _).map _, .pure ..]
  | steal i t => cases pw; exacts [.pure .., ((c _).mono (hw.1 ..).le).map _]
  | watch i t => cases pw; exacts [.pure .., (((c _).mono (hw.2.1 ..).le).map _).map _]
  | start i t => cases pw; exacts [.pure .., (((c _).mono (hw.2.2 ..).le).map _).map _]

theorem calls_pwPrf {w : Srv → ℕ} (hw : Plain w) {n} (h : Calls A (Pw.srvW w) n) (g p) :
    Calls (pwPrf X g p A) w n := by
  refine (Calls.wrap (fun q v => ?_) h _).map _
  cases hq : q.isCli with
  | false =>
    rw [show blankVictim X q v = X.mute.victim q v by cases q <;> first | rfl | cases hq]
    exact cost_victim _ hw (fun _ => rfl) q hq v
  | true =>
    obtain ⟨q, rfl⟩ : ∃ q', q = .cli q' := by cases q <;> first | exact ⟨_, rfl⟩ | cases hq
    exact (Calls.alone _ _).map _

theorem cost_mute (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (x q s) :
    (X.mute.pwClient x q s).QBound (cLoad * q.wLoad + cBlind * q.wStart + cFin * q.wFinish) := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, _⟩ | ⟨j, r⟩ <;>
    simp only [pwClient, clients, Cli.wLoad, Cli.wStart, Cli.wFinish, mul_zero, mul_one, add_zero,
      zero_add]
  · exact (hC.validate ..).bind (m := 0) fun _ => .pure ..
  · split
    exacts [.pure .., (hC.stored ..).bind (m := 0) fun _ => .pure ..]
  · split
    exacts [(hC.start ..).bind (m := 0) fun _ => .pure .., .pure ..]
  · refine Cost.map ?_ _
    split
    · split
      exacts [.pure .., ((hC.finish ..).map _).bind (m := 0) fun _ => .pure ..]
    · exact .pure ..

/-- The POPRF adversary runs the simulated client itself. -/
theorem pwPrf_bound (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (h : PwBound A qH qK qU qE qF qV qS qN mL mS mF) (g p) : SrvBound (pwPrf X g p A)
      (qH + (cLoad * mL + cBlind * mS + cFin * mF)) qK qU qE qF qV qS qN := by
  have k : ∀ {w : Srv → ℕ} {n}, Plain w → Calls A (Pw.srvW w) n → Calls (pwPrf X g p A) w n :=
    fun a b => calls_pwPrf a b g p
  refine ⟨(Hashes.wrap (fun q v => ?_) h.hash (((h.load.smul cLoad).add (h.start.smul cBlind)).add
    (h.close.smul cFin)) _).map _, k ?_ h.key, k ?_ h.upkeep, k ?_ h.eval, k ?_ h.value, k ?_ h.check,
    k ?_ h.session, k ?_ h.finish⟩
  · cases hq : q.isCli with
    | false =>
      rw [show blankVictim X q v = X.mute.victim q v by cases q <;> first | rfl | cases hq]
      exact Cost.mono (cost_victim (w := fun _ => 0) _ ⟨by simp, by simp, by simp⟩ (fun _ => rfl) q hq v)
        (by cases q <;> simp [Pw.srvW])
    | true =>
      obtain ⟨q, rfl⟩ : ∃ q', q = .cli q' := by cases q <;> first | exact ⟨_, rfl⟩ | cases hq
      exact (Hashes.hon (cost_mute hC ..)).map _
  all_goals exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The hash queries of a server call, honest clients included. -/
def wEvery (cKey cLoad cBlind cEval cFin cVal : ℕ) (q : Srv) : ℕ :=
  wServe cKey cEval cVal q + (cLoad + cBlind + cFin) * q.wSession + cFin * q.wFinish

theorem cost_servers_all (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) (q : Srv) (s) :
    (S.servers q s).QBound (wEvery cKey cLoad cBlind cEval cFin cVal q) := by
  have rq : ∀ sk pk t xs, (S.request sk pk t xs).QBound (cLoad + cBlind) := fun _ _ _ _ =>
    (hC.validate ..).bind fun ⟨_, o⟩ => by cases o; exacts [.pure .., (hC.blind ..).map _]
  cases q with
  | session i t xs b =>
    refine Cost.mono (n := cLoad + cBlind + (cEval + cFin)) ?_
      (by simp [wEvery, wServe, Srv.wSession, Srv.wEval]; omega)
    refine cost_onKey (S := S) fun sk pk => Cost.map (c := S.session sk pk t xs) ?_ _
    refine (rq sk pk t xs).bind ?_
    rintro ⟨_, _ | ⟨req, st⟩⟩
    · exact .pure ..
    refine (hC.blindEval ..).bind ?_
    rintro ⟨_, _ | resp⟩
    exacts [.pure .., (hC.finalize ..).bind (m := 0) fun _ => .pure ..]
  | start i t xs =>
    exact ((cost_onKey fun _ _ => rq ..).bind (m := 0) fun _ => .pure ..).mono
      (by simp [wEvery, Srv.wSession]; omega)
  | finish j r =>
    refine Cost.mono (n := cFin) ?_ (by simp [wEvery, Srv.wFinish])
    simp only [servers]; split
    exacts [(hC.finalize ..).map _, .pure ..]
  | _ => exact (cost_servers hC _ _ rfl rfl).mono (by simp [wEvery, add_assoc])

/-- The adversary of the simulation game runs the servers itself. -/
theorem pwEnv_bound (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (h : PwBound A qH qK qU qE qF qV qS qN mL mS mF) (g p) : EnvBound (S.pwEnv g p A)
      (qH + ((1 + cKey) * qK + cKey * qU + cEval * (qE + qS) + cVal * (qF + qV)
        + (cLoad + cBlind + cFin) * qS + cFin * qN)) mL mS mF := by
  have e : ∀ q s, q.isCli = false → S.outerVictim (M := M) q s = (fun o => (o.1.1, o.1.2, o.2)) <$>
      alone (serve S.servers (S.victim q s.1) s.2) := fun q s hq => by
    cases q <;> first | rfl | cases hq
  have k : ∀ {w : Cli Unit → ℕ} {w' : Cli (List Bytes) → ℕ} {n}, (∀ l, w' (.load l) ≤ w (.load l)) →
      (∀ k t x, w' (.start k t x) ≤ w (.start k t ())) → (∀ j r, w' (.finish j r) ≤ w (.finish j r)) →
      Calls A (Pw.cliW w) n → Calls (S.pwEnv g p A) w' n := fun a b c d => by
    refine (Calls.wrap (fun q s => ?_) d _).map _
    cases hq : q.isCli with
    | false => rw [e q s hq]; exact ((Calls.alone _ _).mono (Nat.zero_le _)).map _
    | true =>
      obtain ⟨q, rfl⟩ : ∃ q', q = .cli q' := by cases q <;> first | exact ⟨_, rfl⟩ | cases hq
      cases q
      exacts [((Calls.call _ _).mono (a _)).map _, ((Calls.call _ _).mono (b ..)).map _,
        (((Calls.call _ _).mono (c ..)).map _).map _]
  refine ⟨(Hashes.wrap (w := Pw.srvW (wEvery cKey cLoad cBlind cEval cFin cVal)) (fun q s => ?_) h.hash
    ?_ _).map _, k ?_ ?_ ?_ h.load, k ?_ ?_ ?_ h.start, k ?_ ?_ ?_ h.close⟩
  · cases hq : q.isCli with
    | false =>
      rw [e q s hq]
      refine (Hashes.alone ((cost_serve (cost_servers_all hC) (n := 0) ?_ (cost_victim _
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ (fun _ => rfl) q hq _) _).mono
        (by simp))).map _
      exact Cost.mono (cost_victim (w := fun _ => 0) _ ⟨by simp, by simp, by simp⟩ (fun _ => rfl) q hq _)
        (by cases q <;> simp [Pw.srvW])
    | true =>
      obtain ⟨q, rfl⟩ : ∃ q', q = .cli q' := by cases q <;> first | exact ⟨_, rfl⟩ | cases hq
      cases q
      exacts [(Hashes.call _).map _, (Hashes.call _).map _, ((Hashes.call _).map _).map _]
  · refine ((((((h.key.smul (1 + cKey)).add (h.upkeep.smul cKey)).add
      ((h.eval.add h.session).smul cEval)).add ((h.value.add h.check).smul cVal)).add
      (h.session.smul (cLoad + cBlind + cFin))).add (h.finish.smul cFin)).mono_weight fun q => ?_
    cases q <;> exact le_rfl
  all_goals intros; exact le_rfl

end Scheme

end Sylvanite.Final
