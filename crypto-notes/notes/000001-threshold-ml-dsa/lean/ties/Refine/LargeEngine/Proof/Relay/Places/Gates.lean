import Refine.LargeEngine.Proof.Relay.Places.Hand
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step Words Node To Shape Test)
open large_engine.text (Text)
open seed_engine (Abort)
open Proof Calls
namespace Places

/-- One gate of a class. -/
def gateStep (d : Desk) (held : List (List Vector)) (ρ : Ring) (y : Summing × Grid × ℕ) (st : Step) : Except Abort (Summing × Grid × ℕ) :=
  match st.kind with
  | .Gate w => (fun a => (a, gather y.2.1 y.2.2 (gridAt (held.getD w.pool.val []) 0) w.at.val st.count.val, y.2.2 + st.count.val)) <$>
      (if d.plan.values then addTerms else addPoints) ρ (bitsOf ρ) y.2.2 st.count.val y.1
  | _ => pure (y.1, y.2.1, y.2.2 + st.count.val)
theorem gates_eq (d : Desk) (z : Table) (c : Class) (k : ℕ) : d.gates z c k =
    (fun y => d.handed { z with texts := y.1.2 } c.ring (.Aimed .Lanes) c.lanes (d.round + k) (some y.2.1) (some
      (if d.plan.values then (d.values c.ring).apply y.2.1 y.1.1 else (d.values c.ring).apply y.1.1 (.zero (d.values c.ring).rows c.lanes)))) <$>
    (c.steps.map (stepAt d.plan)).foldlM (gateStep d z.held c.ring) ((if d.plan.values then .zero (d.values c.ring).rows c.lanes
      else .zero (d.values c.ring).cols c.lanes, z.texts), .zero (d.values c.ring).cols c.lanes, 0) := by
  rw [← bind_pure_comp]; rfl

variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ]
/-- What the gates have sent, and the corrections so far. -/
structure Gating (d : Desk) (ρ : Ring) (lanes : ℕ) (texts : Slice Text) (sent x : Planes Self (UScalar ty)) (y : Summing × Grid × ℕ) : Prop where
  sent : Holds ρ sent y.1.1
  texts : List.Forall₂ Reads texts.val y.1.2
  held : Holds ρ x y.2.1
  sizes : y.1.1.planes = (if d.plan.values then (d.values ρ).rows else d.plan.terms.n.val * coords ρ) ∧ y.1.1.count = lanes ∧
    y.1.2.length = d.plan.terms.n.val ∧ y.2.1.planes = d.plan.terms.n.val * coords ρ ∧ y.2.1.count = lanes
variable {r : relay.Relay} {d : Desk} {t₀ replies : List Text} {z : Table} {calls lanes k : ℕ} (h : Scene r d t₀ replies z calls lanes k)
include h
theorem take_gate_spec {i : ℕ} (hi : i < d.plan.steps.val.length) (hρ : (stepAt d.plan i).ring = ρ) (a : Usize) {texts sent x y n}
    (hy : Gating d ρ n texts sent x y) (ha : a.val = y.2.2) (room : y.2.2 + (stepAt d.plan i).count.val ≤ n) :
    relay.Relay.take_gate H r (stepAt d.plan i) a texts sent x ⦃ o texts' sent' x' => match gateStep d z.held ρ y (stepAt d.plan i) with
      | .ok y' => o = .Ok () ∧ Gating d ρ n texts' sent' x' y' ∧ y'.2.2 = y.2.2 + (stepAt d.plan i).count.val
      | .error e => o = .Err e ⦄ := by
  have W := words64 H.BaseInst
  have ok := h.plan.steps i hi
  have sz := Supply.sizes h.plan.terms
  unfold StepOk at ok
  generalize stepAt d.plan i = st at *
  obtain ⟨⟨g, L⟩, X, a'⟩ := y
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hy
  dsimp only at *
  subst ha
  unfold relay.Relay.take_gate gateStep
  cases e : st.kind with
  | Lift => simpa [pure, Except.pure] using ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩
  | Values => simpa [pure, Except.pure] using ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩
  | Gate w =>
    simp only [e, hρ] at ok ⊢
    have sp := ok.2.2.2.2.2.2.2.2
    obtain ⟨G, e1, e2, e3⟩ : Sized ((z.held.getD w.pool.val []).getD 0 none) ρ (d.plan.terms.n.val * coords ρ) (poolAt d.plan w.pool.val).2.val := by
      split at sp
      exacts [spare_sized h.held sp ok.2.2.1 (κ := .Wire .Lanes) rfl, spare_sized h.held sp ok.2.2.1 (κ := .Gate) rfl]
    obtain ⟨v, u, f1, f2, f3⟩ := held_data h.table.held e1
    have key := gathered_holds.2 H ρ x X u G w.at a st.count s3 f3 (by omega) (e3 ▸ sp.1.2.2) (by omega)
    rw [show gridAt (z.held.getD w.pool.val []) 0 = G by rw [gridAt, e1]; rfl, h.table.names.1, Build.idx' f1]
    simp only [bind_tc_ok, Build.idx' (i := 0#usize) f2]
    by_cases c : d.plan.values = true
    · simp only [c, if_true] at s4 ⊢
      step as ⟨σ, hσ⟩
      step as ⟨b, hb⟩
      rw [hσ] at hb
      step with values_spec H.BaseInst texts L sent g a st.count b s2 s1 (by omega) (hb ▸ Supply.width ρ) (by omega) as ⟨o, texts', sent', k1⟩
      rw [hb] at k1
      cases m : addTerms ρ (bitsOf ρ) a.val st.count.val (g, L) with
      | error e => rw [m] at k1; subst k1; simp [branch_err, residual, Functor.map, Except.map]
      | ok y =>
        rw [m] at k1
        obtain ⟨rfl, k2, k3⟩ := k1
        obtain ⟨p1, p2, p3⟩ := addTerms_shape m
        simp only [branch_ok, bind_tc_ok]
        step with key as ⟨x', hx'⟩
        exact ⟨⟨k2, k3, hx', by simp only [c, if_true]; exact p1.trans s4, p2.trans s5, p3.trans s6, s7, s8⟩, rfl⟩
    · simp only [c, if_false, Bool.false_eq_true] at s4 ⊢
      step as ⟨σ, hσ⟩
      step as ⟨b, hb⟩
      rw [hσ] at hb
      step with points_spec H.BaseInst texts L sent g a st.count b s2 s1 (by rw [s4, s6]) (hb ▸ Supply.width ρ) (by omega) as ⟨o, texts', sent', k1⟩
      rw [hb] at k1
      cases m : addPoints ρ (bitsOf ρ) a.val st.count.val (g, L) with
      | error e => rw [m] at k1; subst k1; simp [branch_err, residual, Functor.map, Except.map]
      | ok y =>
        rw [m] at k1
        obtain ⟨rfl, k2, k3⟩ := k1
        obtain ⟨p1, p2, p3⟩ := addPoints_shape m
        simp only [branch_ok, bind_tc_ok]
        step with key as ⟨x', hx'⟩
        exact ⟨⟨k2, k3, hx', by simp only [c, if_false, Bool.false_eq_true]; exact p1.trans s4, p2.trans s5, p3.trans s6, s7, s8⟩, rfl⟩
theorem take_gates_spec (c : places.Class) (hc : ClassOk d.plan d.round (classOf c)) (hρ : c.ring = ρ) {texts sent x y}
    (hy : Gating d ρ c.lanes.val texts sent x y) (h0 : y.2.2 = 0) :
    relay.Relay.take_gates H r c texts sent x ⦃ o texts' sent' x' =>
      match ((nats c.steps.val).map (stepAt d.plan)).foldlM (gateStep d z.held ρ) y with
      | .ok y' => o = .Ok () ∧ Gating d ρ c.lanes.val texts' sent' x' y'
      | .error e => o = .Err e ⦄ := by
  have w := Calls.wide (W := words64 H.BaseInst)
  have ms : 2 * c.lanes.val ≤ _ := hc.mass
  have := h.plan.mass
  unfold relay.Relay.take_gates relay.Relay.take_gates_loop
  refine exit_loop _ (fun i (s : Slice Text × Planes Self (UScalar ty) × Planes Self (UScalar ty) × Usize) =>
    ∃ y', (((nats c.steps.val).map (stepAt d.plan)).take i).foldlM (gateStep d z.held ρ) y = .ok y' ∧ Gating d ρ c.lanes.val s.1 s.2.1 s.2.2.1 y' ∧
      s.2.2.2.val = y'.2.2 ∧ y'.2.2 = (((nats c.steps.val).take i).map fun j => (stepAt d.plan j).count.val).sum) _ _ _
    ⟨y, rfl, hy, h0.symm, h0⟩ (fun i it it' ⟨t, s, u, a⟩ hi nx ⟨y', f1, f2, f3, f4⟩ => ?_) fun it it' ⟨t, s, u, a⟩ nx ⟨y', f1, f2, _⟩ => ?_
  · have hi : i.val < c.steps.val.length := by simpa using hi
    have hi' : i.val < (nats c.steps.val).length := by simpa [nats] using hi
    have e : (nats c.steps.val)[i.val] = c.steps.val[i.val].val := by simp [nats]
    have part : _ + _ ≤ c.lanes.val := hc.part (i := i.val) hi'
    obtain ⟨q1, -, q2, -⟩ := hc.steps _ (List.getElem_mem hi')
    dsimp only [classOf] at part q1 q2 f2 f3
    rw [e] at part q1 q2
    have e' : ((nats c.steps.val).map (stepAt d.plan))[i.val]'(by simpa using hi') = stepAt d.plan c.steps.val[i.val].val := by
      rw [List.getElem_map, e]
    simp only [relay.Relay.take_gates_loop.body, nx, bind_tc_ok, Build.unc, Build.idx _ _ hi, h.table.names.1, Build.idx _ _ q1, ← Build.stepAt_lt q1]
    step with take_gate_spec H h q1 (q2.trans hρ) a f2 f3 (by omega) as ⟨o, t', s', u', k1⟩
    cases m : gateStep d z.held ρ y' (stepAt d.plan c.steps.val[i.val].val) with
    | error e =>
      rw [m] at k1; subst k1
      simp only [branch_err, residual, bind_tc_ok, spec_ok]
      refine .inr ⟨_, rfl, ?_⟩
      rw [foldlM_error (by simpa using hi') f1 (e' ▸ m)]
    | ok y'' =>
      rw [m] at k1
      obtain ⟨rfl, k2, k3⟩ := k1
      simp only [branch_ok, bind_tc_ok]
      step as ⟨a', ha'⟩
      refine .inl ⟨_, rfl, y'', by rw [foldlM_next (by simpa using hi') f1, e', m], k2, by dsimp only; omega, ?_⟩
      rw [k3, f4, List.take_succ_eq_append_getElem hi', List.map_append, List.sum_append, e]; simp
  · simp only [relay.Relay.take_gates_loop.body, nx, bind_tc_ok]
    rw [List.take_of_length_le (by simp [nats])] at f1
    refine ⟨_, rfl, ?_⟩
    rw [f1]; exact ⟨rfl, f2⟩
omit h in
theorem gates_spec {replies : Slice Text} {k : Usize} {texts : Slice Text} (h : Scene r d texts.val replies.val z calls lanes k.val)
    (c : places.Class) (hc : ClassOk d.plan d.round (classOf c)) (hρ : c.ring = ρ) (ne : ρ ≠ .Huge) :
    relay.Relay.gates H r c k texts replies ⦃ o r' texts' replies' =>
      Phase r d (d.gates z (classOf c) k.val) (calls + 1) (lanes + c.lanes.val) (·.held = z.held) o r' texts' replies' ⦄ := by
  have ms : 2 * c.lanes.val ≤ _ := hc.mass
  have := h.plan.mass
  have cols := values_cols h.plan.terms ρ
  have un := (unknowns_length d.plan.terms ρ []).1
  have ok : CodeOk d.plan.terms.slots.val (.Source ρ .Lanes) := .inl (by simp [Admits, ne])
  unfold relay.Relay.gates
  step as ⟨σ, hσ⟩
  simp only [lift, bind_tc_ok, hσ]
  step with reader_spec h.table.readers ne _ (Numbers.number_cast ρ) as ⟨m, hm⟩
  step with Calls.Planes.new_spec H.BaseInst m.cols c.lanes (hm.cols ▸ hm.caps.2) (by omega) as ⟨x, hx⟩
  step with Calls.Planes.new_spec H.BaseInst m.rows c.lanes (hm.rows ▸ hm.caps.1) (by omega) as ⟨s, hs⟩
  rw [hm.cols] at hx
  rw [hm.rows] at hs
  rw [gates_eq, h.table.names.1]
  dsimp only [classOf]
  rw [hρ]
  by_cases v : d.plan.values = true
  · simp only [v, if_true]
    step with take_gates_spec H h c hc hρ (y := ((.zero (d.values ρ).rows c.lanes.val, z.texts), .zero (d.values ρ).cols c.lanes.val, 0))
      ⟨hs, h.table.texts.1, hx, by simp [v], rfl, h.table.texts.2, cols, rfl⟩ rfl as ⟨o, t', s', x', k1⟩
    generalize List.foldlM (m := Except Abort) _ _ _ = F at k1 ⊢
    rcases F with e | y
    · subst k1
      simp only [branch_err, residual, bind_tc_ok, spec_ok]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, k2, k3, k4, k5, k6, k7, k8, k9⟩ := k1
      simp only [v, if_true] at k5
      simp only [branch_ok, bind_tc_ok]
      step with Matrix.apply_spec H.BaseInst m _ hm x' s' _ _ k4 k2 (k8.trans cols.symm) k5 (k6.trans k9.symm) as ⟨u, hu⟩
      step with hand_spec H (h.read k3 k7) .Lanes (x := some x') (g := some _) k4 hu ok
        (fun a ha => by cases ha; exact ⟨k8, k9.trans k6.symm⟩) (k5.trans un.symm) as ⟨r', out, q1, q2⟩
      rw [apply_count, k6] at q2
      exact ⟨rfl, q2, q1, rfl⟩
  · simp only [v, if_false, Bool.false_eq_true]
    step as ⟨x₀, e₀⟩
    subst e₀
    step with take_gates_spec H h c hc hρ (y := ((.zero (d.values ρ).cols c.lanes.val, z.texts), .zero (d.values ρ).cols c.lanes.val, 0))
      ⟨hx, h.table.texts.1, hx, by simp [v, cols], rfl, h.table.texts.2, cols, rfl⟩ rfl as ⟨o, t', s', x', k1⟩
    generalize List.foldlM (m := Except Abort) _ _ _ = F at k1 ⊢
    rcases F with e | y
    · subst k1
      simp only [branch_err, residual, bind_tc_ok, spec_ok]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, k2, k3, k4, k5, k6, k7, k8, k9⟩ := k1
      simp only [v, if_false, Bool.false_eq_true] at k5
      simp only [branch_ok, bind_tc_ok]
      step with Matrix.apply_spec H.BaseInst m _ hm s' s _ _ k2 hs (k5.trans cols.symm) rfl k6.symm as ⟨u, hu⟩
      step with hand_spec H (h.read k3 k7) .Lanes (x := some x') (g := some _) k4 hu ok
        (fun a ha => by cases ha; exact ⟨k8, k9⟩) un.symm as ⟨r', out, q1, q2⟩
      exact ⟨rfl, q2, q1, rfl⟩

end Places
end Refine.LargeEngine
