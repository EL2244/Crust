import Sylvanite.Spec.Final.RedSlim
import Sylvanite.Proof.Math.Final.Played
import Sylvanite.Proof.Math.Protocol.Omu.Queries
/-! The calls and hash queries of a slim adversary. -/
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure

/-- Only `corrupt` changes the list of corrupt keys. -/
def QSim.Steady {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {M : Quantum.Reg Q} {Leak : Type}
    (X : QSim R R' M Leak) : Prop :=
  ∀ q s, (∀ i, q ≠ .inr (.corrupt i)) → (X.call q s).Ends fun o => X.corrupt o.2 = X.corrupt s

namespace Scheme
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {M : Model Q R} {α : Type}
  {L : S.Last} {X : S.ClientSim} {E : S.Echo X}

/-- The number of inputs of a session. -/
def _root_.Sylvanite.Final.Srv.wInputs : Srv → ℕ | .session _ _ xs _ => xs.length | _ => 0

theorem calls_values (w : Srv → ℕ) {a} (h : ∀ i t x, w (.value i t x) ≤ a) (i t xs) :
    Calls (values i t xs : M.Adv Srv (Srv.Ans Leak) _) w (a * xs.length) := by
  induction xs with
  | nil => exact .pure ..
  | cons x xs ih =>
    exact ((Calls.call _ _).bind fun _ => ih.map _).mono (by have := h i t x; simp [mul_add]; omega)

theorem hashes_values (i t xs) : Model.Hashes (values i t xs : M.Adv Srv (Srv.Ans Leak) _) 0 := by
  induction xs with
  | nil => exact .pure ..
  | cons x xs ih => exact (Model.Hashes.call _).bind (m := 0) fun _ => ih.map _

/-- Calls of weight `w`, where `value` weighs at most `a`. -/
theorem calls_slimCall (w v : Srv → ℕ) {a} (h : ∀ i t x, w (.value i t x) ≤ a)
    (hv : ∀ q, q.wFat = 0 → w q ≤ v q) (hc : ∀ q, a * (q.wCheck + q.wInputs) ≤ v q) (made q s) :
    Calls (S.slimCall (M := M) L X E made q s) w (v q) := by
  have p := fun q hq => (Calls.call (M := M) (RG := Srv.Ans Leak) w q).mono (hv q hq)
  cases q <;> simp only [slimCall]
  case key => exact .pure ..
  case corrupt => split; exacts [(p _ rfl).map _, .pure ..]
  case start => exact (Calls.alone ..).mono (Nat.zero_le _)
  case finish => exact (Calls.alone ..).mono (Nat.zero_le _)
  all_goals rcases s.key _ with _ | k <;> try exact .pure ..
  case upkeep.some => exact (p _ rfl).map _
  case value.some => exact (p _ rfl).map _
  case eval.some i t req =>
    dsimp only [Option.elim]
    rcases s.replies.lookup _ with _ | r
    exacts [(p _ rfl).map _, ((Calls.alone ..).map _).mono (Nat.zero_le _)]
  case check.some i t x y =>
    exact ((Calls.call w _).bind (m := 0) fun _ => (Calls.alone ..).map _).mono
      ((h i t x).trans (by simpa [Srv.wCheck, Srv.wInputs] using hc (.check i t x y)))
  case session.some i t xs shown =>
    refine ((Calls.alone _ w).bind (m := a * xs.length) ?_).mono
      (by simpa [Srv.wCheck, Srv.wInputs] using hc (.session i t xs shown))
    rintro ⟨⟨l, req, resp, ok⟩, s⟩
    dsimp only; split
    exacts [.pure .., (calls_values w h ..).map _]

/-- After its keys a slim adversary calls only `corrupt`, `upkeep`, `eval` and `value`. -/
theorem slimRest_slim (A : M.Adv Srv (Srv.Ans Leak) α) (made) :
    Calls (S.slimRest L X E A made) Srv.wFat 0 :=
  (Calls.wrap (calls_slimCall _ (fun _ => 0) (a := 0) (fun _ _ _ => le_rfl) (fun _ h => h.le)
    (by simp) made) (Calls.zero A) _).map _

theorem slimRest_eval {A : M.Adv Srv (Srv.Ans Leak) α} {n} (h : Calls A Srv.wEval n) (made) :
    Calls (S.slimRest L X E A made) Srv.wEval n :=
  (Calls.wrap (calls_slimCall _ _ (a := 0) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    (by simp) made) h _).map _

theorem slimRest_upkeep {A : M.Adv Srv (Srv.Ans Leak) α} {n} (h : Calls A Srv.wUpkeep n) (made) :
    Calls (S.slimRest L X E A made) Srv.wUpkeep n :=
  (Calls.wrap (calls_slimCall _ _ (a := 0) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
    (by simp) made) h _).map _

/-- Bounds on the hash queries of the public programs. -/
structure PublicCosts (L : S.Last) (E : S.Echo X) (cReply cAgain cVerdict : ℕ) : Prop where
  reply : ∀ st, (E.reply st).QBound cReply
  again : ∀ pk t r r', (E.again pk t r r').QBound cAgain
  verdict : ∀ r t n m b, (L.verdict r t n m b).QBound cVerdict

variable {cKey cLoad cBlind cEval cFin cVal cReply cAgain cVerdict : ℕ}

def wSlim (cReq cAgain cFin cVerdict : ℕ) (q : Srv) : ℕ :=
  cAgain * q.wEval + cVerdict * q.wCheck + (cReq + cAgain + cFin) * q.wSession + cFin * q.wFinish

theorem cost_slimRequest (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (hP : PublicCosts L E cReply cAgain cVerdict) (i t lens k s) :
    (S.slimRequest X E i t lens k s).QBound (cLoad + cBlind + cReply) := by
  refine ((hC.validate _ _).bind (m := cBlind + cReply) ?_).mono (by omega)
  rintro ⟨l, _ | ck⟩
  · exact .pure ..
  refine (hC.start ..).bind ?_
  rintro ⟨l, _ | ⟨req, st⟩⟩
  · exact .pure ..
  exact (hP.reply _).bind (m := 0) fun _ => .pure ..

theorem hashes_slimCall (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (hP : PublicCosts L E cReply cAgain cVerdict) (made q s) :
    Model.Hashes (S.slimCall (M := M) L X E made q s)
      (wSlim (cLoad + cBlind + cReply) cAgain cFin cVerdict q) := by
  have p := fun q n => (Model.Hashes.call (M := M) (RG := Srv.Ans Leak) q).mono (Nat.zero_le n)
  cases q <;> simp only [slimCall, wSlim, Srv.wEval, Srv.wCheck, Srv.wSession, Srv.wFinish,
    mul_zero, mul_one, add_zero, zero_add]
  case key => exact .pure ..
  case corrupt => split; exacts [(p _ _).map _, .pure ..]
  case start =>
    refine .hon (Cost.map ?_ _)
    rcases s.key _ with _ | k
    exacts [.pure .., (cost_slimRequest hC hP ..).mono (by omega)]
  case finish =>
    refine .hon ?_
    unfold slimFinish; split
    exacts [(hC.finish ..).map _, .pure ..]
  all_goals rcases s.key _ with _ | k <;> try exact .pure ..
  case upkeep.some => exact (p _ _).map _
  case value.some => exact (p _ _).map _
  case eval.some i t req =>
    dsimp only [Option.elim]
    rcases s.replies.lookup _ with _ | r
    exacts [(p _ _).map _, (Model.Hashes.hon (hP.again ..)).map _]
  case check.some i t x y =>
    exact ((Model.Hashes.call _).bind fun _ => (Model.Hashes.hon (hP.verdict ..)).map _).mono (by omega)
  case session.some i t xs shown =>
    refine (Model.Hashes.hon ?_).bind (m := 0) ?_
    · refine ((cost_slimRequest hC hP ..).bind (m := cAgain + cFin) ?_).mono
        (Nat.add_assoc ..).ge
      rintro ⟨⟨l, _ | ⟨req, st, resp⟩⟩, s⟩
      · exact .pure ..
      refine (hP.again ..).bind ?_
      rintro ⟨l, _ | resp⟩
      · exact .pure ..
      exact (hC.finish ..).bind (m := 0) fun _ => .pure ..
    rintro ⟨⟨l, req, resp, ok⟩, s⟩
    dsimp only; split
    exacts [.pure .., (hashes_values ..).map _]

theorem slimRest_hashes (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (hP : PublicCosts L E cReply cAgain cVerdict) {A : M.Adv Srv (Srv.Ans Leak) α}
    {qH qK qU qE qF qV qS qN} (h : SrvBound A qH qK qU qE qF qV qS qN) (made) :
    Model.Hashes (S.slimRest L X E A made) (qH + (cAgain * qE + cVerdict * qV +
      (cLoad + cBlind + cReply + cAgain + cFin) * qS + cFin * qN)) :=
  (Model.Hashes.wrap (hashes_slimCall hC hP made) h.hash
    ((((h.eval.smul _).add (h.check.smul _)).add (h.session.smul _)).add (h.finish.smul _)) _).map _

end Scheme
end Sylvanite.Final
