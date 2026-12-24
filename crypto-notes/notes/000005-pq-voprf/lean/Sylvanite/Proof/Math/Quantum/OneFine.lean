import Sylvanite.Proof.Math.Quantum.OmuFine
import Sylvanite.Proof.Math.Quantum.KeyGenOmu
import Sylvanite.Proof.Math.Final.Guess
import Sylvanite.Proof.Math.Final.LawsCost
/-! The finer count through the reductions from many keys on strings to the typed forger. -/
open ENNReal
namespace Sylvanite

theorem Nizk.verify_hot {St Wit Coins Msg Part Leaf X D : Type} [DecidableEq D]
    (P : Nizk.Iop St Wit Coins Msg Part Leaf X) (st) (π : Nizk.Proof Msg Part D) :
    (P.verify Nizk.romOracle st π).Cost Nizk.hot (2 * π.msgs.length + 1) := by
  open Nizk Comp in
  let S : Merkle.Sim (Comp _ (Ans St Msg Leaf D X)) (Comp _ (Ans St Msg Leaf D X)) :=
    ⟨fun x _ => x.Cost hot 0, fun _ => .pure _ _, fun h h' => h.bind h'⟩
  refine Cost.mono (n := 0 + (0 + (2 * π.msgs.length + (1 + 0)))) (Cost.bind (Cost.ask _) fun _ =>
    Cost.bind (Cost.ask _) fun _ => Cost.bind (graded_replay (G := gradedCost _ hot) (O := romOracle)
      (fun q => (Cost.ask (w := hot) (.inl q)).mono (hot_le _))
      (fun q => Cost.ask (w := hot) (.inr q)) ..) fun _ =>
    (Cost.ask _).bind fun x => ?_) (by omega)
  split
  · exact .pure _ _
  · have z : ∀ {x : Comp _ _ Bool}, S.rel x x → x.Cost hot 0 := id
    exact z <| S.bind (sim_mapM S (fun _ => S.bind (Cost.ask _) fun _ => S.pure _) _) fun _ =>
      S.bind (S.root (fun _ _ _ => Cost.ask _) ..) fun _ => S.pure _

theorem Nizk.ite_verify_hot {St Wit Coins Msg Part Leaf X D : Type} [DecidableEq D]
    (P : Nizk.Iop St Wit Coins Msg Part Leaf X) (st) (π : Nizk.Proof Msg Part D) {n m : ℕ}
    (h : 2 * n + 1 ≤ m) : Comp.Cost Nizk.hot
      (if π.msgs.length = n then P.verify Nizk.romOracle st π else pure false) m := by
  split
  · rename_i e; exact (verify_hot ..).mono (e ▸ h)
  · exact .pure _ _

namespace Final
open Model Suite Seeding Quantum Bridge
open Sylvanite.Comp hiding pure

section Generic
variable {Q G α : Type} {R : Q → Type} {RG : G → Type} {M : Model Q R} {Leak : Type}

/-- Four for each unit of the adversary's effect, `w` for hash queries and `v` for game calls. -/
abbrev wt (M : Model Q R) (w : Q → ℕ) (v : G → ℕ) : (M.E ⊕ Q) ⊕ G → ℕ :=
  Sum.elim (Sum.elim (fun x => 4 * M.cost x) w) v

theorem wt_hon {w : Q → ℕ} {v : G → ℕ} {c : Comp Q R α} {n} (h : c.Cost w n) :
    (alone (hon c) : M.Adv G RG α).Cost (wt M w v) n :=
  have : (hon c : M.Prog α).Cost (Sum.elim (fun x => 4 * M.cost x) w) n :=
    Cost.subst (fun _ => Cost.ask ..) h
  Cost.subst (fun _ => Cost.ask ..) this

/-- A request weighs `e`. -/
def Scheme.OneAdv.Hot (A : Scheme.OneAdv M Leak) (w : Q → ℕ) (e H : ℕ) : Prop :=
  ∀ k, (A k).Cost (wt M w fun q => e * q.wEval) H

/-- What the servers' calls weigh. -/
structure Scheme.Warm (S : Scheme Q R Leak) (w : Q → ℕ) (e : ℕ) : Prop where
  le : ∀ q, w q ≤ 4
  keyGen : ∀ s, (S.keyGen s).Cost w 0
  upkeep : ∀ k, (S.upkeep k).Cost w 0
  blindEval : ∀ k t r, (S.blindEval k t r).Cost w e
  verify : ∀ k t x y, (S.verify k t x y).Cost w 4

theorem Scheme.guess_hot {S : Scheme Q R Leak} {X : S.ClientSim} {cKey cLoad cBlind cEval cFin cVal}
    (hC : S.Costs X cKey cLoad cBlind cEval cFin cVal) {w e} (hw : S.Warm w e) {u} [NeZero u]
    {A : M.Adv Srv (Srv.Ans Leak) Forgery} {qH qE qV} (hH : Model.Hashes A qH)
    (hE : Calls A Srv.wEval qE) (hV : Calls A Srv.wCheck qV) (hA : Calls A wOther 0) :
    (S.fresh.guess u A).Hot w e (4 * qH + e * qE + 4 * qV) := fun k => by
  set b := 4 * (cVal + (cLoad + cBlind + cEval + cFin))
  have seed : ∀ src s, (S.fresh.newSeed src s).Cost w 0 := by
    rintro (_ | ⟨j, l⟩) s <;> simp only [newSeed]
    · exact (Cost.coin _ _).map _
    · split_ifs
      · exact .pure ..
      · exact (Cost.coin _ 0).bind' (fun _ => (Cost.coin _ 0).bind (m := 0) fun _ => .pure ..) le_rfl
  have key : ∀ {β s i} {d : β} {c n}, (∀ sk pk, (c sk pk).Cost w n) →
      (S.fresh.onKey s i d c).Cost w n := fun h => by
    unfold onKey; split
    exacts [(h _ _).map _, .pure ..]
  have srv : ∀ q s, (S.fresh.servers q s).Cost w (e * q.wEval + 4 * q.wCheck + b * wOther q) := by
    intro q s
    have all := ((servers_cost hC.fresh q s).smul 4).mono_weight (v := w) fun q => by
      simpa using hw.le q
    cases q <;> simp only [servers] at all ⊢
    case key =>
      refine (seed _ _).bind' (m := 0) ?_ (by omega)
      rintro ⟨_ | sd, s⟩
      exacts [.pure .., (hw.keyGen _).bind (m := 0) fun _ => .pure ..]
    case corrupt => exact key fun _ _ => .pure ..
    case upkeep => exact (key fun _ _ => (hw.upkeep _).map _).mono (Nat.zero_le _)
    case eval => exact (key fun _ _ => (hw.blindEval ..).map _).mono (by simp only [Srv.wEval]; omega)
    case check => exact (key fun _ _ => (hw.verify ..).map _).mono (by simp only [Srv.wCheck]; omega)
    all_goals
      refine all.mono ?_
      simp [wAll, wOther, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck, Srv.wSession,
        Srv.wFinish, b]
      try omega
  refine (Cost.coin _ 0).bind' (fun i => Cost.map ?_ _) (zero_add _).le
  rw [wrap_eq]
  refine (Cost.sim ?_
    (((((Cost.smul 4 hH).add (hE.smul e)).add (hV.smul 4)).add (hA.smul b))) _).mono (by simp)
  rintro ((x | q) | q) s
  · exact Cost.map ((Cost.ask ..).mono (by simp)) _
  · exact Cost.map ((Cost.ask ..).mono (by simpa using hw.le q)) _
  · have := srv q s.1
    simp only [Sum.elim_inr, mul_zero, zero_add]
    cases q <;> simp only [wrapH, others] <;> (try split_ifs) <;> first
      | exact (wt_hon this).map _
      | exact ((wt_hon (seed _ _)).map _).mono (Nat.zero_le _)
      | exact ((Cost.ask _).map _).mono (by simp only [Sum.elim_inr, One.wEval, Srv.wEval]; omega)
end Generic

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {α : Type}
  (c : (C.suite N).cl.Q → ℕ)

noncomputable def heatZ : (C.seeding N).Q → ℕ := Sum.elim (heat c) fun _ => 0
/-- A string may stand for any typed query. -/
noncomputable def heatT : TQ C N → ℕ := Sum.elim (fun _ => 4) (heatZ c)

variable {c} {cc : ℕ}

theorem heat_lift {p : (C.suite N).M α} {n} (h : p.Cost (heat c) n) :
    ((C.seeding N).lift p).Cost (heatZ c) n := by
  refine Cost.subst (fun q => ?_) h
  rcases q with (_ | _ | _ | _ | _ | _) | _
  case inl.kid => exact .query _ _ 0 fun _ => .query _ _ 0 fun _ => .query _ _ 0 fun _ => .pure ..
  all_goals exact Cost.ask _

theorem heat_hash (q : (C.suite N).HQ) : (hash q).Cost (heat c) (heat c (.inl q)) := Cost.ask _

theorem heat_attempt (t) : ((C.seeding N).keyAttempt t).Cost (heat c) 0 := by
  refine .bind' (m := 0) (heat_hash _) (fun r => ?_) le_rfl
  dsimp only
  split
  · split_ifs
    · split
      · refine .bind (n := 0) (m := 0) (Cost.subst (fun q => Cost.ask (w := heat c) (.inr (.inr q)))
          (Cost.zero _)) fun π => ?_
        split
        exacts [.bind' (heat_hash _) (fun _ => .pure _ 0) le_rfl, .pure _ _]
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

theorem heat_keyGen (s) : ((C.seeding N).keyGen s).Cost (heatZ c) 0 := by
  have x : ∀ q, (extra (Z := C.seeding N) q).Cost (heatZ c) 0 := fun _ => Cost.ask _
  exact .bind' (m := 0) (n := (C.suite N).P.keyTries * 0 + (C.suite N).P.keyTries * 0)
    (.bind (cost_forFin fun _ => x _) fun _ => cost_forFin fun _ => x _)
    (fun ts => heat_lift ((Weigh.firstSome_cost (fun i => (heat_attempt _).map _) _).1.mono
      (by simp))) (by simp)

theorem heat_prf (W : (C.suite N).Codec) (kid k t x) :
    ((C.seeding N).wPrf W kid k t x).Cost (heatZ c) 4 := by
  unfold wPrf; split
  swap; · exact .pure _ _
  refine heat_lift (.bind' (m := 4) (heat_hash _) (fun r => ?_) le_rfl)
  split
  swap; · exact .pure _ _
  refine .bind' (m := 4) (heat_hash _) (fun r => ?_) le_rfl
  dsimp only; split_ifs
  exacts [.pure _ _, (heat_hash _).map _]

variable (hv : ∀ st K π, ((C.suite N).cl.verify st K π).Cost c cc)
include hv

theorem heat_verify (st K π) : (liftCl ((C.suite N).cl.verify st K π)).Cost (heat c) cc :=
  Cost.subst (fun q => Cost.ask (w := heat c) (.inr (.inl q))) (hv st K π)

theorem heat_evaluate (W : (C.suite N).Codec) (sk t r) :
    ((C.seeding N).wEvaluate W sk t r).Cost (heatZ c) (cc + 4) := by
  unfold wEvaluate; split
  swap; · exact .pure _ _
  refine (heat_lift (.bind' (m := cc + 4) (heat_hash _) (fun r => ?_) (zero_add _).le)).map _
  split
  swap; · exact .pure _ _
  refine .bind (heat_verify hv ..) fun o => ?_
  split_ifs
  swap; · exact .pure _ _
  refine Cost.map ?_ _
  unfold respond; dsimp only; split_ifs
  exacts [.pure _ _, .bind' (heat_hash _) (fun _ => .pure _ 0) le_rfl]

omit hv in
theorem heatT_le (hc : ∀ q, c q ≤ 4) (q) : heatT c q ≤ 4 := by
  rcases q with _ | ((_ | _ | _ | _ | _ | _) | q | _) | _ <;>
    first | exact hc q | simp [heatT, heatZ, heat, G9.wLast]

theorem warm_attempts (hc : ∀ q, c q ≤ 4) (W Good) :
    (typed W (attempts W) Good).Warm (heatT c) (cc + 4) where
  le := heatT_le hc
  keyGen s := by
    dsimp only [typed]; split
    · exact .pure _ _
    refine Cost.liftR (.bind' (m := 0) ((heat_keyGen _).map _) (fun o => ?_) le_rfl)
    rcases o with ⟨l, _ | ⟨i, k⟩⟩
    exacts [.pure _ _, .query _ _ 0 fun _ => .pure _ _]
  upkeep _ := .pure _ _
  blindEval _ _ _ := Cost.liftR ((heat_evaluate hv ..).map _)
  verify _ _ _ _ := Cost.liftR ((heat_prf ..).map _)

/-- The same count for a typed forger. -/
def TypedForger.Hot {M : Model (TQ C N) (TR C N)} (B : TypedForger M) (c : (C.suite N).cl.Q → ℕ)
    (e H : ℕ) : Prop := ∀ pk π, (B pk π).Cost (wt M (heatT c) (OQ.heat c e)) H

theorem cache_hot {M : Model (TQ C N) (TR C N)} (W t₀) {A : Scheme.OneAdv M ℕ} {e H} (he : cc ≤ e)
    (h : A.Hot (heatT c) e H) : (cache W t₀ A).Hot c e H := fun pk π => by
  refine Cost.bind' (n := 0) (wt_hon (Cost.liftR (heat_lift
    (.query _ _ 0 fun _ => .query _ _ 0 fun _ => .pure ..)))) (fun k => Cost.map ?_ _) (zero_add _).le
  rw [wrap_eq]
  refine Cost.sim ?_ (h _) _
  rintro (q | q) s
  · exact Cost.map (Cost.ask ..) _
  · refine cached_cost (v := fun q => e * q.wEval) k _ (fun t r _ _ => (wt_hon (Cost.liftR
      (heat_lift (n := cc) ?_))).mono (by simpa [Scheme.One.wEval] using he))
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl) q s
    refine .bind' (m := cc) (heat_hash _) (fun x => ?_) (zero_add _).le
    split
    exacts [heat_verify hv .., .pure ..]

omit hv
variable (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R) {M₀ : Reg Bytes} {e H : ℕ}

theorem TypedForger.apart_hot (hc : ∀ q, c q ≤ 4) {B : TypedForger (qromT β M₀)} (h : B.Hot c e H) :
    (B.apart β).Hot c e H := fun pk π => by
  refine (Cost.sim ?_ (h pk π) _).map _
  rintro ((o | q | q) | g) L
  · refine Cost.liftL (((((Final.apart β).step_cost (.inl o) L).smul 4).mono_weight ?_).mono ?_)
    · rintro ((_ | _) | q); exacts [le_rfl, le_rfl, heatT_le hc q]
    · cases o <;> exact le_rfl
  · refine Cost.liftL ((((Final.apart β).step_cost (M := M₀) (.inr q) L).smul 4).mono_weight ?_)
    rintro ((_ | _) | q); exacts [le_rfl, le_rfl, heatT_le hc q]
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _

theorem TypedForger.typed_hot {M : Reg (TQ C N)} {B : TypedForger (qrom (TR C N) M)}
    (h : B.Hot c e H) : B.typed.Hot c e H := fun pk π => by
  refine Cost.bind' (n := 0) (w := weight 4 (OQ.heat c e))
    (Cost.ask (w := weight 4 (OQ.heat c e)) (.inr (.hash _))) (fun kid => ?_) (zero_add _).le
  refine Cost.subst (w := Sum.elim (weight 4 (heat c)) (Sum.elim (OQ.heat c e) fun _ => 0)) ?_
    (KAdv.typed_cost (w := heatT c) (fun _ => le_rfl) (Cost.subst ?_ (h pk π)))
  · rintro (((_ | _) | q) | (q | _ | _) | _)
    exacts [Cost.ask _, Cost.ask _, Cost.ask (w := weight 4 (OQ.heat c e)) (.inr (.hash q)),
      .pure _ _, Cost.ask _, Cost.ask _, .pure _ _]
  · rintro (((_ | _) | q) | (q | _ | _)) <;> exact Cost.ask _

end Final
end Sylvanite
