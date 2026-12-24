import Sylvanite.Spec.Final.RedRecall
import Sylvanite.Spec.Final.Claims
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Final.Guess
import Sylvanite.Proof.Math.Final.ForgeCost
/-! The calls of the POPRF simulator. -/
namespace Sylvanite.Final
open Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R} {α : Type}

namespace Scheme
variable {S : Scheme Q R Leak} {L : S.Last} {A : M.Adv Srv (Srv.Ans Leak) α}

theorem nameOf_cost {c} (hn : ∀ r, (L.name r).QBound c) (o) : (S.nameOf L o).QBound c := by
  cases o
  exacts [.pure .., (hn _).map _]

variable {X : S.ClientSim} {cKey cLoad cBlind cEval cFin cVal cName c : ℕ}

theorem Costs.muted (h : S.Costs X cKey cLoad cBlind cEval cFin cVal) :
    (S.muted X).Costs { X with } cKey cLoad cBlind cEval cFin cVal :=
  { h with
    derive := fun _ _ => Cost.coin ..
    blind := fun _ _ _ => (h.start ..).map _
    finalize := fun ⟨a, st⟩ r => (h.finish st r).bind (m := 0) fun ⟨⟨l, d⟩, st⟩ => by
      cases d with
      | none => exact .pure ..
      | some d =>
        refine Cost.bind (n := 0) (m := 0) ?_ fun _ => .pure ..
        induction a.2.2.zip d with
        | nil => exact .pure ..
        | cons x l ih =>
          rw [List.mapM_cons]
          exact Cost.bind (n := 0) (m := 0) (.pure ..) fun _ => ih.bind (m := 0) fun _ => .pure .. }

theorem simulator_calls (q s) : Calls ((S.simulator L X (M := M)).step q s) (fun _ => 1)
    (Sum.elim (Sum.elim 0 fun _ => 1) 0 q) := by
  rcases q with (e | q) | q
  · exact (Calls.alone _ _).map _
  · refine Calls.map (((Calls.alone _ _).bind (m := 1) fun r => ?_).mono (by simp)) _
    split
    · split
      · refine ((Calls.alone _ _).bind (m := 1) fun _ => ?_).mono (by simp)
        split_ifs
        exacts [(Calls.call _ _).map _, .pure ..]
      · exact .pure ..
    · exact .pure ..
  · exact Calls.alone _ _

theorem simulator_bound {E : S.Echo X} (h : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (l : S.LastCosts L X E cName c cVal) : (S.simulator L X (M := M)).Bounded (1 + cVal)
      (SimQ.price (cKey + 1 + cName) cLoad cBlind cEval cFin cVal) := by
  refine ⟨fun q s => ?_, simulator_calls⟩
  have rl : ∀ q s, (S.relay X q s).QBound (wAll cKey cLoad cBlind cEval cFin cVal q) :=
    fun q s => (servers_cost h.muted q s.srv).map _
  rcases q with (e | q) | q
  · exact (Hashes.alone (Cost.ask ..)).map _
  · refine Hashes.map ((Hashes.hon (Cost.ask q)).bind fun r => ?_) _
    split
    · split
      · refine (Hashes.hon (l.point ..)).bind (m := 0) fun _ => ?_
        split_ifs
        exacts [(Hashes.call _).map _, .pure ..]
      · exact .pure ..
    · exact .pure ..
  · refine Hashes.hon ?_
    cases q with
    | key src =>
      exact (rl (.key src) s).bind' (fun ⟨_, _⟩ => (nameOf_cost l.name _).map _) (by
        simp [wAll, SimQ.price, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
          Srv.wSession, Srv.wFinish])
    | respond => exact .pure ..
    | permit => exact (onKey_cost fun _ _ => (l.permit ..).map _).map _
    | verdict => exact (onKey_cost fun _ _ => (l.verdict ..).map _).map _
    | accept i t r | session i t r =>
      exact ((rl _ s).map _).mono (by
        simp [wAll, SimQ.price, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
          Srv.wSession, Srv.wFinish])
    | _ =>
      exact (rl _ s).mono (by
        simp [wAll, SimQ.price, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
          Srv.wSession, Srv.wFinish] <;> omega)

end Scheme

theorem Simulator.Bounded.mono {Y : Simulator M M Leak} {a a' w w'} (h : Y.Bounded a w) (ha : a ≤ a')
    (hw : ∀ q, w q ≤ w' q) : Y.Bounded a' w' :=
  ⟨fun q s => (h.hashes q s).mono (by rcases q with (_ | _) | q; exacts [le_rfl, ha, hw q]), h.calls⟩

end Sylvanite.Final
