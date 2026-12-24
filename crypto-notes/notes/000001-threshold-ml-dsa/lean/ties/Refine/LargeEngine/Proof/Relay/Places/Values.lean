import Refine.LargeEngine.Proof.Relay.Places.Seated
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

/-! ## Where values go -/
section
variable {P : Plan} {st : Step} {aim : To} {w : Words} (e : st.kind = .Values aim w) (ne : st.ring ≠ .Huge) (tk : Takes aim st.ring st.count.val)
include e ne tk
theorem seat_facts (h : aim = .Packed ∨ Widens aim) : let (W, y) := (heldIn aim st.ring, gives aim P.terms.slots.val st.ring st.count.val)
    W ≠ .Q ∧ (Widens aim → W = .Wide ∨ W = .Huge) ∧ (W = .Huge → Widens aim) ∧
    seatRows P.terms aim = (unknowns P.terms W (.Wire y.1) []).length ∧ (∀ p, aim = .Coordinates p → 1 ≤ p.val) ∧
    ∀ v < sentPlanes P st, ∀ i < st.count.val, (seat aim st.count.val v i).1 < seatRows P.terms aim ∧ (seat aim st.count.val v i).2 < y.2 := by
  have un := fun W => unknowns_length P.terms W []
  have low (v : ℕ) : v % 4 * st.count.val ≤ 3 * st.count.val := Nat.mul_le_mul_right _ (by omega)
  rcases h with rfl | ⟨p, rfl⟩ | rfl
  · have nw : ¬ Widens .Packed := by simp [Widens]
    have four : lanes st.ring = 4 := by cases c : st.ring <;> first | rfl | exact absurd c tk
    simp only [heldIn, nw, if_false, gives, seatRows, sentPlanes, e, seat, four, reduceCtorEq, (un _).2.2.2.2.2.2.1]
    exact ⟨tk, nofun, ne, by simp, nofun, fun v hv i hi => ⟨by omega, by have := low v; omega⟩⟩
  · have yw : Widens (.Coordinates p) := .inl ⟨p, rfl⟩
    obtain ⟨t1, t2, t3⟩ := tk
    simp only [heldIn, yw, if_true, gives, seatRows, sentPlanes, e, seat, reduceCtorEq, if_false, (un _).2.2.1]
    have : ∀ v < P.terms.slots.val * 4, ∀ i < st.count.val, 8 * (v / 4) + i % p.val < P.terms.slots.val * 8 ∧
        (v % 4 * st.count.val + i) / p.val < 4 * st.count.val / max p.val 1 := fun v hv i hi => by
      have := low v
      rcases t2 with t | t <;> simp only [t, max_self, show max 8 1 = 8 from rfl] at t3 ⊢ <;> omega
    have one : ∀ p', To.Coordinates p = .Coordinates p' → 1 ≤ p'.val := fun _ c => by cases c; omega
    cases c : st.ring <;> simp only [c, wider, Option.isSome_none, Bool.false_eq_true] at t1 <;>
      exact ⟨nofun, by simp [wider], fun _ => trivial, rfl, one, this⟩
  · have yw : Widens .Level := .inr rfl
    obtain ⟨t1, t2⟩ := tk
    simp only [heldIn, yw, if_true, gives, seatRows, sentPlanes, e, seat, (un _).2.2.2.2.2.2.2.1]
    cases c : st.ring <;> simp only [c, wider, Option.isSome_none, Bool.false_eq_true] at t1 <;>
      exact ⟨nofun, by simp [wider], fun _ => trivial, rfl, nofun, fun v hv i hi => by omega⟩
omit ne in
theorem spot_facts (hs : 1 ≤ P.terms.slots.val) (h : ¬ (aim = .Packed ∨ Widens aim)) : let y := gives aim P.terms.slots.val st.ring st.count.val
    heldPlanes st ≤ P.terms.slots.val * lanes st.ring ∧ heldPlanes st = (unknowns P.terms st.ring (.Wire y.1) []).length ∧
    ∀ v < sentPlanes P st, ∀ i < st.count.val, (spot st.ring aim st.count.val v i).1 < heldPlanes st ∧ (spot st.ring aim st.count.val v i).2 < y.2 := by
  obtain ⟨-, u1, -, -, u2, u3, -⟩ := unknowns_length P.terms st.ring []
  have l1 : 1 ≤ lanes st.ring := by cases st.ring <;> simp [lanes]
  have l2 : lanes st.ring ≤ P.terms.slots.val * lanes st.ring := Nat.le_mul_of_pos_left _ hs
  have four : st.ring ≠ .Q → lanes st.ring = 4 := fun t => by cases c : st.ring <;> first | rfl | exact absurd c t
  cases aim <;> simp only [heldPlanes, sentPlanes, e, gives, spot, u1, u2, u3, Takes] at tk ⊢
  · refine ⟨l2, trivial, fun v hv i hi => ?_⟩
    have := index_lt hv hi
    have := tk.2.mul_left (P.terms.slots.val * lanes st.ring)
    have := four tk.1
    omega
  · exact ⟨by omega, trivial, fun v hv i hi => ⟨by omega, index_lt hv hi⟩⟩
  · rw [four tk] at l2 ⊢
    exact ⟨l2, trivial, fun v hv i hi => ⟨by omega, index_lt (by omega) hi⟩⟩
  · exact ⟨by omega, trivial, fun v hv i hi => ⟨by omega, index_lt hv hi⟩⟩
  · exact ⟨by omega, by rcases tk with rfl | rfl <;> simp only [u2, u3], fun v hv i hi => ⟨by omega, by
      obtain rfl : v = 0 := by omega
      omega⟩⟩
  · exact ⟨by omega, trivial, fun v hv i hi => ⟨by omega, index_lt hv hi⟩⟩
  all_goals simp [Widens] at h
end

variable {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [HeldLaws H ρ]
  {r : relay.Relay} {d : Desk} {replies : Slice Text} {z : Table} {calls lanes : ℕ} {k : Usize}
theorem seated_any_spec {texts : List Text} (h : Scene r d texts replies.val z calls lanes k.val) (nh : ρ ≠ .Huge) (aim : To) (w : Words)
    (out : Usize) (ho : out.val < d.plan.nodes.val.length) {node : Node} (e : nodeAt d.plan out.val = node) (ne : node.ring ≠ .Q)
    (sum : Planes Self (UScalar ty)) (g : Grid) (hs : Holds ρ sum g) (wide : Widens aim → node.ring = .Wide ∨ node.ring = .Huge)
    (hh : node.ring = .Huge → Widens aim) (sp : Spare d.plan w (.Source node.ring node.shape) node.count.val) (hc : 1 ≤ node.count.val)
    (rows : seatRows d.plan.terms aim = (unknowns d.plan.terms node.ring (.Wire node.shape) []).length)
    (hp : ∀ p, aim = .Coordinates p → 1 ≤ p.val)
    (fit : ∀ v < g.planes, ∀ i < g.count, (seat aim g.count v i).1 < seatRows d.plan.terms aim ∧ (seat aim g.count v i).2 < node.count.val) :
    relay.Relay.seated_any H r (aim, w, out) sum k replies ⦃ r' replies' => r'.view = r.view ∧ OnTable r' d texts replies'.val
      (d.handed z node.ring (.Aimed node.shape) node.count.val (d.round + k.val) (some (wordsIn z.held w 0 node.count.val))
        (some (d.seated ρ node.ring aim g (wordsIn z.held w 0 node.count.val)))) (calls + 1) (lanes + node.count.val) ⦄ := by
  have W := words64 H.BaseInst
  unfold relay.Relay.seated_any
  simp only [Build.unc, h.table.names.1, Build.idx _ _ ho, ← Build.nodeAt_lt ho, e, bind_tc_ok, Build.nodeClone, Build.ringEq]
  have key := fun {S t} (H' : base.Held S (UScalar t)) [HeldLaws H' node.ring] =>
    seated_spec H H' h nh ne aim w node sum g hs wide hh sp hc rows hp fit
  cases c : node.ring <;> simp only [c, reduceCtorEq, decide_false, decide_true, if_true, if_false, Bool.false_eq_true] at key ne ⊢
  exacts [key onBit, key onSmall, key onWide, absurd rfl ne, key onHuge]
theorem by_values_spec {texts : Slice Text} (h : Scene r d texts.val replies.val z calls lanes k.val) (i : Usize)
    (hi : i.val < d.plan.steps.val.length) (hρ : (stepAt d.plan i.val).ring = ρ) {aim : To} {w : Words}
    (e : (stepAt d.plan i.val).kind = .Values aim w) :
    relay.Relay.by_values H r (i, aim, w) k texts replies ⦃ o r' texts' replies' =>
      Phase r d (d.byValues z (stepAt d.plan i.val) aim w k.val) (calls + 1) (lanes + countAt d.plan (stepAt d.plan i.val).out)
        (·.held = z.held) o r' texts' replies' ⦄ := by
  have W := words64 H.BaseInst
  have ok := h.plan.steps _ hi
  have sz := Supply.sizes h.plan.terms
  have ms := steps_sum d.plan (List.nodup_singleton i.val) (by simpa using hi)
  have := h.plan.mass
  obtain ⟨t1, t2⟩ := h.table.texts
  unfold StepOk at ok
  unfold relay.Relay.by_values Desk.byValues
  simp only [Build.unc, h.table.names.1, Build.idx _ _ hi, ← Build.stepAt_lt hi, bind_tc_ok, bind_pure_comp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ms
  generalize stepAt d.plan i.val = st at *
  subst hρ
  simp only [e] at ok
  obtain ⟨-, -, o1, nh, tk, ⟨n1, n2, n3, n4⟩, -, sp, -⟩ := ok
  have n0 : 1 ≤ (nodeAt d.plan st.out.val).count.val := (h.plan.nodes _ n1).1
  rw [← n2, ← n3, ← n4] at sp
  have sent : sentPlanes d.plan st < 2 ^ 16 := by
    have : LargeEngine.lanes st.ring ≤ 4 := by cases st.ring <;> simp [LargeEngine.lanes]
    have := Nat.mul_le_mul_left d.plan.terms.slots.val this
    unfold sentPlanes; split <;> omega
  step with ((ordered_holds W.out _ h.plan).2.2.1 st).1 as ⟨n, hn⟩
  step with Calls.Planes.new_spec H.BaseInst n st.count (by omega) (by omega) as ⟨s, hs⟩
  step as ⟨σ, hσ⟩
  step as ⟨b, hb⟩
  rw [hσ] at hb
  rw [hn] at hs
  step with values_spec H.BaseInst texts _ s _ 0#usize st.count b t1 hs (by omega) (hb ▸ Supply.width _) (by simp) as ⟨o, t', s', k1⟩
  rw [hb] at k1
  cases m : addTerms st.ring (bitsOf st.ring) 0 st.count.val (.zero (sentPlanes d.plan st) st.count.val, z.texts) with
  | error e =>
    rw [m] at k1; subst k1
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    exact ⟨rfl, rfl, rfl⟩
  | ok y =>
    rw [m] at k1
    obtain ⟨rfl, k2, k3⟩ := k1
    obtain ⟨p1, p2, p3⟩ := addTerms_shape m
    have p1 : y.1.planes = sentPlanes d.plan st := p1
    have p2 : y.1.count = st.count.val := p2
    have h' := h.read k3 (p3.trans t2)
    simp only [branch_ok, bind_tc_ok, Build.toEq, Build.wide_eq]
    by_cases c : aim = .Packed ∨ Widens aim
    · obtain ⟨f1, f2, f3, f4, f5, f6⟩ := seat_facts (P := d.plan) e nh tk c
      rw [← n2] at f1 f2 f3 f4
      rw [← n4] at f4
      rw [← n3, ← p1, ← p2] at f6
      have key := seated_any_spec H h' nh aim w st.out n1 rfl f1 s' _ k2 f2 f3 sp n0 f4 f5 f6
      simp only [c, if_true]
      by_cases c' : aim = .Packed
      · simp only [c', decide_true, if_true] at key ⊢
        step with key as ⟨r', out, q1, q2⟩
        exact ⟨rfl, q2, q1, rfl⟩
      · simp only [c', c.resolve_left c', decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
        step with key as ⟨r', out, q1, q2⟩
        exact ⟨rfl, q2, q1, rfl⟩
    · obtain ⟨f1, f2, f3⟩ := spot_facts (P := d.plan) e tk sz.2.1 c
      rw [← n4] at f2
      rw [← n3, ← p1, ← p2] at f3
      rw [heldIn, if_neg (not_or.1 c).2] at n2
      simp only [(not_or.1 c).1, (not_or.1 c).2, decide_false, if_false, Bool.false_eq_true, or_self, n2] at sp ⊢
      step as ⟨node, hnode⟩
      rw [← Build.nodeAt_lt n1] at hnode
      subst hnode
      have sized := spare_sized h.held sp n0 (ρ := st.ring) (κ := .Wire _) rfl
      have xp : _ = d.plan.terms.n.val * coords st.ring := words_planes (count := (nodeAt d.plan st.out.val).count.val) sized
      step as ⟨σ', hσ'⟩
      simp only [lift, bind_tc_ok, hσ']
      step with reader_spec h.table.readers nh _ (Numbers.number_cast _) as ⟨a, ha⟩
      rw [Matrix.clone_eq, bind_tc_ok]
      step with part_spec H r z.held w 0#usize _ _ _ h.table.held sized sp.1.2.2 as ⟨x, hx⟩
      step with ((ordered_holds W.out _ h.plan).2.2.1 st).2 as ⟨u, hu⟩
      step with Matrix.keep_spec a _ ha u (hu ▸ f1) as ⟨a', ha', _⟩
      rw [hu] at ha'
      step with Matrix.times_spec H.BaseInst a' _ ha' x _ hx (xp.trans (values_cols h.plan.terms _).symm) as ⟨v, hv⟩
      step with (carried_holds.2 H.BaseInst _ nh aim).1 s' v _ _ 1#u64 1 true k2 hv (isScalar_one _) f3 (p2 ▸ o1) as ⟨s'', v', q⟩
      step with hand_spec H h' _ (x := some x) (g := some _) hx (show Holds _ v' _ from q.2) (sp.1.2.1 ▸ (h.plan.pools.2 _ sp.1.1).1)
        (fun a ha => by cases ha; exact ⟨xp, rfl⟩) f2 as ⟨r', out, q1, q2⟩
      exact ⟨rfl, q2, q1, rfl⟩

end Places
end Refine.LargeEngine
