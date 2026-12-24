import Refine.LargeEngine.Proof.Relay.Places.Gates
import Refine.LargeEngine.Proof.Relay.Places.Lifts
import Refine.LargeEngine.Proof.Relay.Places.Values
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
variable {r : relay.Relay} {d : Desk} {texts replies : Slice Text} {z : Table} {calls lanes : ℕ} {k : Usize}

theorem class_spec {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ]
    (h : Scene r d texts.val replies.val z calls lanes k.val) (c : places.Class) (hc : ClassOk d.plan d.round (classOf c)) (hρ : c.ring = ρ) :
    relay.Relay.class H r c k texts replies ⦃ o r' texts' replies' => Phase r d (d.place z (classOf c, k.val)) (calls + 1)
      (lanes + newLanes d.plan (classOf c)) (·.held = z.held) o r' texts' replies' ⦄ := by
  obtain ⟨a, m, u⟩ := List.exists_cons_of_ne_nil (show c.steps.val ≠ [] by simpa [classOf, nats] using hc.some)
  have e : (classOf c).steps.headD 0 = a.val := by simp [classOf, nats, u]
  obtain ⟨q1, -, q2, q3⟩ := hc.steps _ hc.head
  rw [e] at q1 q2 q3
  have ne : ρ ≠ .Huge := (q2.trans hρ) ▸ (h.plan.steps _ q1).2.2.2.1
  have q3 : _ = c.kind.val := q3
  have i0 := Build.idx' (v := c.steps) (i := 0#usize) (x := a) (by simp [u])
  have i1 := Build.idx _ _ q1
  rw [← Build.stepAt_lt q1] at i1
  unfold relay.Relay.class Desk.place newLanes
  simp only [i0, i1, bind_tc_ok, h.table.names.1, e]
  cases s : (stepAt d.plan a.val).kind with
  | Gate w =>
    have k0 : c.kind.val = 0 := by rw [← q3, kindNumber, s]
    have k1 : c.kind ≠ 1#usize := fun u => by simp [u] at k0
    simp only [k1, if_false, show (classOf c).kind = 0 from k0, if_true, zero_ne_one]
    exact gates_spec H h c hc hρ ne
  | Values aim w =>
    have k2 : (classOf c).kind = 2 := by rw [classOf, ← q3, kindNumber, s]
    simp only [k2, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    exact by_values_spec H h _ q1 (q2.trans hρ) s
  | Lift =>
    have k1 : c.kind.val = 1 := by rw [← q3, kindNumber, s]
    have k1' : c.kind = 1#usize := UScalar.eq_of_val_eq k1
    simp only [show (classOf c).kind = 1 from k1, if_true, one_ne_zero, if_false, lifts_eq]
    rw [if_pos k1']
    step with lifts_spec H h c hc hρ k1 as ⟨o, t', k2⟩
    dsimp only [classOf] at k2 ⊢
    generalize List.foldlM (m := Except Abort) _ _ _ = F at k2 ⊢
    rcases F with e | y
    · subst k2
      simp only [branch_err, residual, bind_tc_ok, spec_ok]
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨p, rfl, k3, k4, k5, k6, k7⟩ := k2
    simp only [branch_ok, bind_tc_ok]
    step with hand_spec H (h.read k4 k5) .Lanes (x := none) (g := none) trivial k3 (.inl (by simp [Admits, ne])) nofun
      (k6.trans (unknowns_length _ ρ []).1.symm) as ⟨r', out, q1, q2⟩
    rw [k7, ← hρ] at q2
    exact ⟨rfl, q2, q1, rfl⟩
theorem class_any_spec [Fact Words64] (h : Scene r d texts.val replies.val z calls lanes k.val) (c : places.Class)
    (hc : ClassOk d.plan d.round (classOf c)) :
    relay.Relay.class_any r c k texts replies ⦃ o r' texts' replies' => Phase r d (d.place z (classOf c, k.val)) (calls + 1)
      (lanes + newLanes d.plan (classOf c)) (·.held = z.held) o r' texts' replies' ⦄ := by
  obtain ⟨q1, -, q2, -⟩ := hc.steps _ hc.head
  have ne : c.ring ≠ .Huge := fun e => (h.plan.steps _ q1).2.2.2.1 (q2.trans e)
  unfold relay.Relay.class_any
  cases e : c.ring
  exacts [class_spec onBit h c hc e, class_spec onSmall h c hc e, class_spec onWide h c hc e, class_spec onQ h c hc e, absurd e ne]
end Places
open Places

theorem places_spec [Fact Words64] (r : relay.Relay) (d : Desk) (texts replies : Slice Text) (z : Table) (hP : Formed d.plan)
    (hr : stage d.plan d.round = .Places) (h2 : 2 ≤ d.round) (hz : HeldOk d.plan z.held)
    (h : OnTable r d texts.val replies.val z (callsBefore d.plan d.round) 0) :
    relay.Relay.places r texts replies ⦃ o r' texts' replies' => Phase r d ((classes d.plan d.round).zipIdx.foldlM d.place z)
      (callsBefore d.plan (d.round + 1)) (2 ^ 40) (·.held = z.held) o r' texts' replies' ⦄ := by
  have ms := hP.mass
  have last : d.round ≤ d.plan.last.val := by
    by_contra c
    unfold stage at hr
    rw [if_neg (by omega), if_neg c] at hr
    split_ifs at hr
    rcases u : rounds d.plan - d.round with _ | _ | _ | _ | _ <;> simp [u] at hr
  have := Build.last_le d.plan
  have n1 := classes_length d.plan d.round
  have n2 := callsBefore_succ d.plan h2
  have n3 := callsBefore_le d.plan (d.round + 1)
  have n4 := newLanes_sum hP d.round
  unfold relay.Relay.places relay.Relay.places_loop
  rw [h.names.1]
  step with ((ordered_holds Fact.out _ hP).1 r.round).1 as ⟨v, hv⟩
  rw [h.names.2.2.1] at hv
  have len : v.val.length = (classes d.plan d.round).length := by rw [← hv, List.length_map]
  refine exit_loop _ (fun i (s : relay.Relay × Slice Text × Slice Text) =>
    ∃ y, ((classes d.plan d.round).zipIdx.take i).foldlM d.place z = .ok y ∧ y.held = z.held ∧ s.1.plan = r.plan ∧ s.1.view = r.view ∧
      OnTable s.1 d s.2.1.val s.2.2.val y (callsBefore d.plan d.round + i) (((classes d.plan d.round).take i).map (newLanes d.plan)).sum) _ _ _
    ⟨z, rfl, rfl, rfl, rfl, h⟩ (fun i it it' ⟨r', t, s⟩ hi nx ⟨y, f1, f2, f3, f4, f5⟩ => ?_) fun it it' ⟨r', t, s⟩ nx ⟨y, f1, f2, f3, f4, f5⟩ => ?_
  · have hi : i.val < v.val.length := by simpa using hi
    have hi' : i.val < (classes d.plan d.round).length := len ▸ hi
    have e : (classes d.plan d.round)[i.val] = classOf v.val[i.val] := by simp [← hv]
    have e' : (classes d.plan d.round).zipIdx[i.val]'(by simpa using hi') = (classOf v.val[i.val], i.val) := by simp [e]
    have part := (((List.take_sublist i.val (classes d.plan d.round)).map (newLanes d.plan)).sum_le_sum fun _ _ => Nat.zero_le _)
    simp only [relay.Relay.places_loop.body, nx, bind_tc_ok, Build.unc, Build.idx _ _ hi]
    step with class_any_spec (k := i) ⟨f5, hP, f2 ▸ hz, by omega, by omega, by omega⟩ v.val[i.val] (class_ok (e ▸ List.getElem_mem hi'))
      as ⟨o, r'', t', s', k1⟩
    cases m : d.place y (classOf v.val[i.val], i.val) with
    | error e =>
      rw [m] at k1
      obtain ⟨rfl, k2, k3⟩ := k1
      simp only [branch_err, Places.residual, bind_tc_ok, spec_ok]
      refine .inr ⟨_, rfl, ?_⟩
      rw [foldlM_error (by simpa using hi') f1 (e' ▸ m)]
      exact ⟨rfl, k2.trans f3, k3.trans f4⟩
    | ok y' =>
      rw [m] at k1
      obtain ⟨rfl, k2, k3, k4⟩ := k1
      simp only [branch_ok, bind_tc_ok, spec_ok]
      refine .inl ⟨_, rfl, y', by rw [foldlM_next (by simpa using hi') f1, e', m], k4.trans f2, k2.names.1.trans h.names.1.symm,
        k3.trans f4, k2.more le_rfl ?_⟩
      rw [List.take_succ_eq_append_getElem hi', List.map_append, List.sum_append, e]; simp
  · simp only [relay.Relay.places_loop.body, nx, bind_tc_ok]
    rw [List.take_of_length_le (by simp [len])] at f1 f5
    refine ⟨_, rfl, ?_⟩
    rw [f1]
    exact ⟨rfl, f5.more (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length]; omega) (by omega), f4, f2⟩

end Refine.LargeEngine
