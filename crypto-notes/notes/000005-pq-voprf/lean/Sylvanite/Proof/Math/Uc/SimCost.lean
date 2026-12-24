import Sylvanite.Spec.Uc.Price
import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Final.Basic
/-! The oracle calls of the simulator. -/
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q A O F Leak α : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F}

theorem Shape.cost_logged {w : Q → ℕ} {c : Comp Q (fun _ => A) α} {n} (h : c.Cost w n) (L : P.L) :
    (P.logged c L).Cost w n := h.sim (fun q _ => (Cost.ask q).map _) L

omit [DecidableEq Q] in
theorem cost_onKey {β} {s : S.Servers} {i d} {c : S.SK → Bytes → Comp Q (fun _ => A) β} {w n}
    (h : ∀ k pk, (c k pk).Cost w n) : (S.onKey s i d c).Cost w n := by
  unfold Scheme.onKey; split
  exacts [(h _ _).map _, .pure ..]

variable [Fintype A] [Nonempty A] [Fintype O] [Nonempty O] {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
  (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
include h

theorem Setting.cost_key (src) (s : S.Servers) : (S.servers (.key src) s).QBound (1 + cKey) := by
  refine Cost.bind (n := 1) ?_ fun o => ?_
  · rcases src with _ | ⟨j, l⟩
    · exact (Cost.coin ..).map _
    · unfold Scheme.newSeed; dsimp only; split
      · exact .pure ..
      · exact Cost.bind' (Cost.coin _ 0) (fun _ => (h.costs.derive ..).map _) le_rfl
  · dsimp only; split
    exacts [(h.costs.keyGen _).map _, .pure ..]

theorem Setting.cost_load (l lim) (s : S.Clients) : (S.clients lim (.load l) s).QBound cLoad := by
  cases l with
  | full pk r => exact (h.costs.validate ..).map _
  | short sh r =>
    unfold Scheme.clients; dsimp only; split
    exacts [.pure .., (h.costs.stored ..).map _]

theorem Setting.cost_answer (q : SimQ) (s : P.State) :
    (P.answer q s).QBound (q.cost cKey cLoad cBlind cEval cFin cVal) := by
  cases q with
  | key src => exact (h.cost_key ..).map _
  | corrupt i => exact Cost.map (by unfold Scheme.servers; exact cost_onKey fun _ _ => .pure ..) _
  | upkeep i =>
    exact Cost.map (by unfold Scheme.servers; exact cost_onKey fun _ _ => (h.costs.upkeep _).map _) _
  | accept i t r =>
    refine Cost.map (Cost.map ?_ _) _
    unfold Scheme.servers; exact cost_onKey fun _ _ => (h.costs.blindEval ..).map _
  | respond => exact .pure ..
  | permit i t n => exact (cost_onKey fun _ _ => (h.more.permit ..).map _).map _
  | verdict i t n m b => exact (cost_onKey fun _ _ => (h.more.verdict ..).map _).map _
  | load l => exact (h.cost_load ..).map _
  | start j k t l =>
    unfold Shape.answer; dsimp only; split
    exacts [.pure .., (h.costs.start ..).map _]
  | finish j r =>
    unfold Shape.answer; dsimp only; split
    exacts [.pure .., (h.costs.finish ..).map _]

theorem Setting.cost_keyFor (keys ref) (L : P.L) : (P.keyFor keys ref L).QBound (cLoad + cExt) := by
  unfold Shape.keyFor; split
  · exact .pure ..
  refine Cost.map ?_ _
  unfold Shape.foreign; split
  · exact .pure ..
  refine (Shape.cost_logged (h.costs.validate ..) _).bind fun o => ?_
  obtain ⟨⟨_, _ | ck⟩, L⟩ := o
  exacts [.pure .., Shape.cost_logged (h.more.extract ..) _]

omit h in
theorem cost_lift {c : Comp Q (fun _ => A) α} {n} (hc : c.QBound n) :
    (Shape.lift bytes c).Cost wQ n ∧ (Shape.lift bytes c).Cost wP 0 := by
  unfold Shape.lift alone
  rw [subst_subst]
  exact ⟨hc.subst fun _ => Cost.ask .., (Cost.zero c).subst fun _ => Cost.ask ..⟩

omit h in
theorem cost_value (i ref t x l) (s : P.State) :
    (P.value bytes i ref t x l s).Cost wQ 0 ∧ (P.value bytes i ref t x l s).Cost wP 1 := by
  unfold Shape.value; split
  · split
    · exact ⟨.pure .., .pure ..⟩
    · exact ⟨(Cost.ask ..).map _, (Cost.ask ..).map _⟩
  · exact ⟨(Cost.ask ..).map _, (Cost.ask ..).map _⟩

/-- A hash query costs at most one validation, one extraction, one symbol and one value. -/
theorem Setting.cost_hash (q : Q) (s) :
    ((P.simulator bytes).step (.inl (.inr q)) s).Cost wQ (1 + (cLoad + cExt + cVal)) ∧
    ((P.simulator bytes).step (.inl (.inr q)) s).Cost wP 1 := by
  have a := cost_lift (bytes := bytes) (Shape.cost_logged (Cost.ask (w := fun _ => 1) q) s.2)
  have b := fun keys ref L => cost_lift (bytes := bytes) (h.cost_keyFor keys ref L)
  have c := fun k r t x => cost_lift (bytes := bytes) (h.more.symbol k r t x)
  constructor
  · refine a.1.bind fun o => ?_
    dsimp only; split; swap; exact .pure ..
    refine (b ..).1.bind fun ⟨⟨i, k⟩, L⟩ => ?_
    dsimp only; split; swap; exact .pure ..
    refine (c ..).1.bind' (fun o => ?_) (m := 0) le_rfl
    split; swap; exact .pure ..
    exact (cost_value ..).1.map _
  · refine a.2.bind' (fun o => ?_) (m := 1) le_rfl
    dsimp only; split; swap; exact .pure ..
    refine (b ..).2.bind' (fun ⟨⟨i, k⟩, L⟩ => ?_) (m := 1) le_rfl
    dsimp only; split; swap; exact .pure ..
    refine (c ..).2.bind' (fun o => ?_) (m := 1) le_rfl
    split; swap; exact .pure ..
    exact (cost_value ..).2.map _

/-- The other calls run honest or public programs and touch no random function. -/
theorem Setting.cost_call (q : SimQ) (s) :
    ((P.simulator bytes).step (.inr q) s).Cost wQ (q.cost cKey cLoad cBlind cEval cFin cVal) ∧
    ((P.simulator bytes).step (.inr q) s).Cost wP 0 :=
  have a := cost_lift (bytes := bytes) (Shape.cost_logged (h.cost_answer q s.1) s.2)
  ⟨a.1.map _, a.2.map _⟩

end Sylvanite.Final.Uc
