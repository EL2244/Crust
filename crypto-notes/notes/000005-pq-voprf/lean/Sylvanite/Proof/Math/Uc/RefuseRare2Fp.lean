import Sylvanite.Proof.Math.Uc.RefuseRare2Base
import Sylvanite.Proof.Math.Uc.Collide
import Sylvanite.Proof.Math.Uc.SimCost
import Sylvanite.Proof.Math.Uc.RefuseCostBooks
/-! A wrong candidate passes a test only through a collision among last queries. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

/-- Queries of positive weight `z` do not occur, so their handlers do not matter. -/
theorem Comp.Cost.sim_on {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α σ : Type} {w z : Q → ℕ}
    {w' : Q' → ℕ} {h : ∀ q, σ → Comp Q' R' (R q × σ)} (hh : ∀ q s, z q = 0 → (h q s).Cost w' (w q))
    {c : Comp Q R α} {n} (hc : c.Cost w n) (hz : c.Cost z 0) (s : σ) : (c.sim h s).Cost w' n := by
  induction hc generalizing s with
  | pure a n => exact .pure ..
  | query q k n _ ih =>
    obtain ⟨a, b⟩ := hz.of_query
    exact (hh q s (by omega)).bind fun o => ih _ (by simpa using b o.1) _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b (hz.of_sample b) s

namespace Final.Uc
open Model
variable {Q A O F Leak β : Type} [DecidableEq Q] [Field F] [DecidableEq F]
  [Fintype A] [Nonempty A] [Fintype O] [Nonempty O]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F} {U : Aux P} {bytes : O → Bytes}
  {free : Q → Prop} {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
  (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)

variable (P) in
def wl (q : Q) : ℕ := if P.read q ≠ none then 1 else 0

theorem Avoids.wl {c : Comp Q (fun _ => A) β} (h : Avoids c (P.read · ≠ none)) : c.Cost (wl P) 0 :=
  Cost.mono_weight (fun q => by unfold Uc.wl; split <;> simp [*]) h

theorem wl_ask (q : Q) : (ask q : Comp Q (fun _ => A) A).Cost (wl P) 1 :=
  (Cost.ask q).mono (by unfold wl; split <;> simp)

variable (P) in
/-- The last queries that an operation causes. -/
def Op.lasts (n : ℕ) : ((Rom Q A).E ⊕ Q) ⊕ Op Q F → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr q) => wl P q
  | .inr (.last ..) | .inr (.out ..) => 1
  | .inr (.cli (.finish ..)) => n
  | _ => 0

/-- The candidates that an operation adds. -/
def Op.tests (n : ℕ) : ((Rom Q A).E ⊕ Q) ⊕ Op Q F → ℕ
  | .inr (.test ..) => 1
  | .inr (.finish ..) => n
  | _ => 0

/-- Server calls that the bookkeeper never makes. -/
def Op.never : ((Rom Q A).E ⊕ Q) ⊕ Op Q F → ℕ
  | .inr (.srv q) => q.wValue + q.wCheck + q.wSession + q.wFinish
  | _ => 0

theorem gi_tests (q k) (s : Ghost C F × Tab Q O F) (hs : s.1.tested.length ≤ k) :
    Leaves (fun o => o.2.1.tested.length ≤ k + Op.tests S.nOut q) (gi U bytes q s) := by
  refine Leaves.map' (q := fun o => o.1.2.tested.length ≤ k + Op.tests S.nOut q) ?_ fun _ e => e
  refine Leaves.of_sim (p := fun o : _ × Ghost C F => o.2.tested.length ≤ k + Op.tests S.nOut q)
    (Leaves.of_subst ?_ _) _ _
  rcases q with (e | q) | q
  · exact e.elim
  · exact .map _ fun _ => hs
  rcases q with q | (l | ⟨j, t, xs⟩ | ⟨j, r⟩) | ⟨i, pk, j, t, l⟩ | ⟨j, r⟩ | ⟨p, r, v⟩ | ⟨p, d, n⟩ | ⟨q, n⟩ <;>
    simp only [ghostStep, ghost, Op.tests]
  · exact .map _ fun _ => hs
  · exact .map _ fun _ => hs
  · split
    exacts [.pure hs, .map _ fun _ => hs]
  · split
    · exact .pure hs
    · refine Leaves.of_subst (.bind _ fun o => ?_) _
      split
      exacts [.bind _ fun _ => .pure hs, .pure hs]
  · refine .bind _ fun _ => ?_
    split
    exacts [.pure hs, .map _ fun _ => hs]
  · split
    · exact .pure (hs.trans le_self_add)
    · refine .map _ fun _ => ?_
      simp only [List.length_append, List.length_map, List.length_take]; omega
  · exact .map _ fun _ => by simpa using hs
  · exact .bind _ fun _ => .map _ fun _ => hs
  · exact .map _ fun _ => hs

include h

theorem symbolAt_wl (sv p) : (symbolAt P sv p).Cost (wl P) 0 := by
  unfold symbolAt; split
  exacts [(Avoids.wl ((h.apart.symbol ..).mono fun _ => .inl)).map _, .pure ..]

theorem gi_lasts (q) (s : Ghost C F × Tab Q O F) (hq : Op.never q = 0) :
    (gi U bytes q s).Cost (wl P) (Op.lasts P S.nOut q) := by
  refine Cost.map ?_ _
  have a := h.apart
  rcases q with (e | q) | q
  · exact e.elim
  · simp only [ghostStep]; rw [inn_map]; exact ((Cost.ask q).map _).map _
  rcases q with q | (l | ⟨j, t, xs⟩ | ⟨j, r⟩) | ⟨i, pk, j, t, l⟩ | ⟨j, r⟩ | ⟨p, r, v⟩ | ⟨p, d, n⟩ | ⟨q, n⟩ <;>
    simp only [ghostStep, ghost, Op.lasts]
  · rw [inn_map, inn_gplain]
    refine .map (.map ?_ _) _
    cases q with
    | key src =>
      refine Cost.bind (n := 0) (m := 0) ?_ fun o => ?_
      · rcases src with _ | ⟨j, l⟩
        · exact (Cost.coin ..).map _
        · unfold Scheme.newSeed; dsimp only; split
          · exact .pure ..
          · exact Cost.bind' (Cost.coin _ 0) (fun _ => (a.derive ..).wl.map _) le_rfl
      · dsimp only; split
        exacts [(a.keyGen _).wl.map _, .pure ..]
    | corrupt i => unfold Scheme.servers; exact cost_onKey fun _ _ => .pure ..
    | upkeep i => unfold Scheme.servers; exact cost_onKey fun _ _ => (a.upkeep _).wl.map _
    | eval i => unfold Scheme.servers; exact cost_onKey fun _ _ => (a.blindEval ..).wl.map _
    | _ => simp [Op.never, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish] at hq
  · rw [inn_map, inn_gplain]
    refine .map (.map ?_ _) _
    cases l with
    | full pk r => exact (a.validate ..).wl.map _
    | short sh r =>
      unfold Scheme.clients; dsimp only; split
      exacts [.pure .., (a.stored ..).wl.map _]
  · split
    · exact .pure ..
    · rw [inn_map, inn_gplain]; exact ((a.start ..).wl.map _).map _
  · split
    · exact .pure ..
    rw [inn_gplain]
    refine .map (Cost.bind' (a.finish ..).wl (m := S.nOut) (fun o => ?_) (by simp)) _
    split
    · refine Cost.bind' (Cost.mapM (m := 1) (fun xd => ?_) _) (fun _ => .pure _ 0)
        (by simp only [List.length_take]; omega)
      refine Cost.bind' (Avoids.wl ((a.symbol ..).mono fun _ => .inl)) (m := 1) (fun c => ?_) le_rfl
      split
      exacts [(wl_ask _).map _, .pure ..]
    · exact .pure ..
  · rw [inn_bind]
    refine Cost.bind (n := 0) (m := 0) ?_ fun _ => ?_
    · split
      · rw [inn_map]; exact ((Cost.coin ..).map _).map _
      · exact .pure ..
    · split
      · exact .pure ..
      · rw [inn_map, inn_gplain]; exact ((a.start ..).wl.map _).map _
  · split
    · exact .pure ..
    · rw [inn_map, inn_gplain]; exact ((a.finish ..).wl.map _).map _
  · rw [inn_map, inn_gplain]; exact ((symbolAt_wl h ..).map _).map _
  · rw [inn_bind, inn_gplain]
    refine Cost.bind' ((symbolAt_wl h ..).map _) (m := 1) (fun _ => ?_) le_rfl
    rw [inn_map]; exact ((cost_inn_named ..).mono (by unfold wl; split <;> simp)).map _
  · rw [inn_map]; exact ((cost_inn_named ..).mono (by unfold wl; split <;> simp)).map _

theorem audit_wl (s : Ghost C F) : (audit P s).Cost (wl P) (s.tested.length * 2) := by
  refine Cost.bind' (Cost.mapM (m := 2) (fun e => ?_) _) (m := 0) (fun _ => ?_) le_rfl
  · refine Cost.bind' (symbolAt_wl h ..) (m := 2) (fun c => ?_) le_rfl
    split
    exacts [(wl_ask _).bind fun _ => (wl_ask _).map _, .pure ..]
  · exact Cost.bind' (Cost.mapM (m := 0) (fun _ => (symbolAt_wl h ..).map _) _) (fun _ => .pure _ 0) (by simp)

omit h in
theorem collides_suffix {p : Q → Prop} {L L' : Log Q fun _ => A} (e : L <:+ L')
    (c : Collides P.split p L) : Collides P.split p L' :=
  let ⟨a, ha, b, hb, x⟩ := c; ⟨a, e.subset ha, b, e.subset hb, x⟩

omit h in
theorem any_mapM {f : β → Comp Q (fun _ => A) Bool} {E : Log Q (fun _ => A) → Prop}
    (mono : ∀ L L', L <:+ L' → E L → E L')
    (hf : ∀ a L, ∀ o ∈ ((f a).run (ro (unif fun _ => A)) L).support, o.1 = true → E o.2) (l : List β) :
    ∀ L, ∀ o ∈ ((l.mapM f).run (ro (unif fun _ => A)) L).support, o.1.any id → E o.2 := by
  induction l with
  | nil => intro L o ho; simp at ho; simp [ho]
  | cons a l ih =>
    intro L o ho e
    simp only [List.mapM_cons, run_bind, PMF.mem_support_bind_iff, pure_def, run_pure,
      PMF.mem_support_pure_iff] at ho
    obtain ⟨x, hx, y, hy, rfl⟩ := ho
    simp only [List.any_cons, id, Bool.or_eq_true] at e
    exact e.elim (fun e => mono _ _ (run_ro_suffix _ _ _ y hy) (hf a L x hx e)) (ih _ y hy)

theorem audit_collides (s : Ghost C F) (L) :
    ∀ o ∈ ((audit P s).run (ro (unif fun _ => A)) L).support, o.1.1 = true →
      Collides P.split (P.read · ≠ none) o.2 := by
  intro o ho e
  simp only [audit, run_bind, PMF.mem_support_bind_iff, pure_def, run_pure,
    PMF.mem_support_pure_iff] at ho
  obtain ⟨x, hx, y, hy, rfl⟩ := ho
  refine collides_suffix (run_ro_suffix _ _ _ y hy)
    (any_mapM (fun _ _ => collides_suffix) (fun a L o ho e => ?_) _ L x hx e)
  simp only [run_bind, PMF.mem_support_bind_iff] at ho
  obtain ⟨⟨c, L₁⟩, hc, ho⟩ := ho
  rcases c with _ | ⟨ref, c⟩
  · simp at ho; simp [ho] at e
  have rd : ∀ v, P.read (P.last (ref, a.1.2.1, a.1.2.2, v)) = some (ref, a.1.2.1, a.1.2.2, v) := by
    have := mem_eval_of_run _ _ _ _ hc (fun q => (L₁.get q).getD (Classical.arbitrary A))
      fun q r e => by simp [show L₁.get q = some r from e]
    unfold symbolAt at this
    split at this
    · obtain ⟨c', m, e⟩ := may_map.1 this
      obtain ⟨c'', rfl, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      obtain ⟨o, g, l⟩ := (h.laws fun q => (L₁.get q).getD (Classical.arbitrary A)).symbol _ _ _ _
      exact (l _ (Gives.eq g m).symm).2
    · simp at this
  simp only [run_bind, run_ask, PMF.mem_support_bind_iff, run_pure,
    PMF.mem_support_pure_iff] at ho
  obtain ⟨b, hb, b', hb', rfl⟩ := ho
  simp only [decide_eq_true_eq] at e
  refine ⟨⟨_, b.1⟩, (ro_suffix _ hb').subset (Log.mem_of_get (ro_get _ hb)), ⟨_, b'.1⟩,
    Log.mem_of_get (ro_get _ hb'), by simp [rd], by simp [rd], fun x => e.1 ?_, e.2⟩
  have := congrArg P.read x
  simpa [rd] using this

theorem fp_le_of {lim n m α} {Z : Env (Rom Q A) free Leak α} {a b : ℕ}
    (h₁ : (books P bytes lim n m Z).Cost (Op.lasts P S.nOut) a)
    (h₂ : (books P bytes lim n m Z).Cost (Op.tests S.nOut) b)
    (h₃ : (books P bytes lim n m Z).Cost Op.never 0) :
    Pr (audited U bytes lim n m Z) (fun x => x.2.1) ≤
      ((a + 2 * b : ℕ) : ℝ≥0∞) ^ 2 / (2 * Fintype.card O) := by
  have c : (inside U bytes lim n m Z >>= fun o => (o, ·) <$> audit P o.2).Cost (wl P) (a + 2 * b) := by
    refine Cost.bind_leaves (p := fun o => o.2.tested.length ≤ b) ?_ ?_
      fun o ho => ((audit_wl h o.2).mono (by omega)).map _
    · rw [inside_eq]; exact (Cost.sim_on (gi_lasts h) h₁ h₃ _).map _
    · rw [inside_eq]
      exact (Leaves.sim_count (fun k (s : Ghost C F × Tab Q O F) => s.1.tested.length ≤ k)
        (fun _ _ _ e => e.trans le_self_add) (fun q k s => gi_tests q k s) h₂ (k := 0) le_rfl).map'
        fun _ e => by simpa using e
  refine le_trans ?_ (collides_le P.split (P.read · ≠ none) c)
  rw [audited, rom_run_hon, Privacy.Pr_map]
  refine Privacy.Pr_mono _ fun o ho e => ?_
  simp only [run_bind, run_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at ho
  obtain ⟨x, -, y, hy, rfl⟩ := ho
  exact audit_collides h _ _ y hy e

omit h in
theorem cost_pub {W : ((Rom Q A).E ⊕ Q) ⊕ Op Q F → ℕ} {c : Comp Q (fun _ => A) β} {n}
    (hc : c.Cost (fun q => W (.inl (.inr q))) n) : (pub c : BProg Q A O F Leak β).Cost W n := by
  unfold pub alone hon
  rw [subst_subst]
  exact hc.subst fun _ => Cost.ask ..

theorem fp_le {lim m α} {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF : ℕ}
    (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (audited U bytes lim qH m Z) (fun x => x.2.1) ≤
      (tLast S.nOut qH qV qF m : ℝ≥0∞) ^ 2 / (2 * Fintype.card O) := by
  have a : OpBound P (Op.lasts P S.nOut) 1 0 0 0 0 0 0 S.nOut 0 1 := by
    constructor <;> intros <;> first
      | exact cost_pub (h.apart.permit ..).wl
      | exact cost_pub (h.apart.verdict ..).wl
      | (simp only [Op.lasts, wl]; first | done | omega | (split <;> omega))
  have b : OpBound P (Op.tests S.nOut) 0 0 0 0 0 0 0 S.nOut 1 0 := by
    constructor <;> intros <;> first | exact cost_pub (Cost.zero _) | simp [Op.tests]
  have c : OpBound P Op.never 0 0 0 0 0 0 0 0 0 0 := by
    constructor <;> intros <;> first
      | exact cost_pub (Cost.zero _)
      | simp [Op.never, Srv.wValue, Srv.wCheck, Srv.wSession, Srv.wFinish]
  refine (fp_le_of h (a.cost hZ) (b.cost hZ) ((c.cost hZ).mono (by simp [tBooks]))).trans ?_
  gcongr
  have : qF * max S.nOut 1 ≤ qF * (S.nOut + 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [tBooks, tLast, nTest]
  ring_nf at this ⊢
  omega

end Final.Uc
end Sylvanite
