import Refine.LargeEngine.Proof.Run.Send.Step
import Refine.LargeEngine.Proof.List.Send
/-! The messages of all places of a round. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.program (Plan Step Words Node To Shape Test Code)
open large_engine.places (Stage)
open large_engine.text (Text)
open seed_engine (Abort)
open Common (Bytes)
open Proof
namespace Sends
variable {r : run.Run} {s : Party}

/-- One more place. -/
def turn (s : Party) (x : Party.Sending) (i : ℕ) : Option Party.Sending := (fun y => (x.1 ++ y.1, y.2)) <$> s.place (stepAt s.plan i) x.2
theorem foldlM_flat {α β σ : Type} (f : α → List β) (g : σ → β → Option σ) (l : List α) (z : σ) :
    (l.flatMap f).foldlM g z = l.foldlM (fun z a => (f a).foldlM g z) z := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih => simp [List.foldlM_append, ih]
theorem lanes_sum (P : Plan) (round : ℕ) : ((classes P round).map (·.lanes)).sum ≤ 12 * mass P := by
  refine classes_sum _ fun kind ρ => ?_
  have := steps_sum P (group_nodup P round kind ρ) fun i hi => (mem_group.1 hi).1
  unfold groupClasses
  dsimp only
  split
  · simp only [List.map_map, Function.comp_def]; omega
  · split <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega

section
variable (h : Seen r s) (c : places.Class) (hc : ClassOk s.plan s.round (classOf c)) (pads : Slice mldsa.keccak.Stream) (t : Text)
  (x y : Party.Sending) (hS : AreFrom pads.val x.2) (ht : Wrote t x.1) (hl : x.1.length < 2 ^ 58)
  (hy : (classOf c).steps.foldlM (turn s) x = some y)
include h hc hS ht hl hy
theorem class_spec {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) {ρ : Ring} [L : HeldLaws H ρ] (e : c.ring = ρ) :
    run.Run.send_class H r c pads t ⦃ pads' t' => AreFrom pads'.val y.2 ∧ Wrote t' y.1 ∧ y.1.length ≤ x.1.length + 2 ^ 16 * c.lanes.val ⦄ := by
  have m := hc.mass
  have := h.ready.plan.1.mass
  have len : (classOf c).steps.length = c.steps.val.length := nats_length _
  unfold run.Run.send_class run.Run.send_class_loop
  refine index_loop _ (fun i (u : Slice mldsa.keccak.Stream × Text) => ∃ z, ((classOf c).steps.take i).foldlM (turn s) x = some z ∧
    AreFrom u.1.val z.2 ∧ Wrote u.2 z.1 ∧
    z.1.length ≤ x.1.length + 2 ^ 16 * (((classOf c).steps.take i).map fun j => (stepAt s.plan j).count.val).sum) _ _ _ _ (by simp)
    ⟨x, rfl, hS, ht, by simp⟩ ?_ ?_
  · rintro i it it' ⟨p, u⟩ hi en ⟨z, h1, h2, h3, h4⟩
    have hi : i.val < c.steps.val.length := by simpa using hi
    have hi' : i.val < (classOf c).steps.length := len ▸ hi
    have ej : (classOf c).steps[i.val] = c.steps.val[i.val].val := by simp [classOf, nats]
    obtain ⟨o1, o2, o3, -⟩ := hc.steps _ (List.getElem_mem hi')
    have b := hc.part hi'
    obtain ⟨z', hz⟩ := foldlM_some hi' h1 hy
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
    have o1' : c.steps.val[i.val].val < r.plan.steps.val.length := by rw [h.plan, ← ej]; exact o1
    have es : r.plan.steps.val[c.steps.val[i.val].val] = stepAt s.plan (classOf c).steps[i.val] := by
      rw [← Build.stepAt_lt o1', h.plan, ej]
    simp only [run.Run.send_class_loop.body, en, bind_tc_ok, uncurry_apply_pair, Build.idx _ _ hi, Build.idx _ _ o1', es]
    have : HeldLaws H (stepAt s.plan (classOf c).steps[i.val]).ring := (o3.trans e).symm ▸ L
    step with step_spec H h _ p _ h2 u _ h3 a ha o1 rfl o2 (by omega) as ⟨p', u', g⟩
    refine ⟨_, rfl, _, (foldlM_next hi' h1).trans hz, g.1, g.2.1, ?_⟩
    have := g.2.2
    rw [Pairs.sum_take _ _ hi', List.length_append]
    omega
  · rintro it it' ⟨p, u⟩ en ⟨z, h1, h2, h3, h4⟩
    simp only [run.Run.send_class_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [len])] at h1 h4
    obtain rfl : z = y := Option.some.inj (h1.symm.trans hy)
    exact (spec_ok _).2 ⟨_, rfl, h2, h3, by rw [← hc.lanes] at h4; exact h4⟩
theorem any_spec [Fact Words64] :
    run.Run.send_any r c pads t ⦃ pads' t' => AreFrom pads'.val y.2 ∧ Wrote t' y.1 ∧ y.1.length ≤ x.1.length + 2 ^ 16 * c.lanes.val ⦄ := by
  unfold run.Run.send_any
  cases e : c.ring
  case Huge =>
    obtain ⟨a, -, b, -⟩ := hc.steps _ hc.head
    exact absurd (b.trans e) (h.ready.plan.1.steps _ a).2.2.2.1
  all_goals exact class_spec h c hc pads t x y hS ht hl hy _ e
end

variable [W : Fact Words64] (k : Keys) (hk : Fit k) (hr : r.round.val = s.round) (hv : bytes r.view.val = s.view)
include hk hr hv
theorem pads_spec (hp : r.plan = s.plan) (cs : Slice places.Class) : run.Run.pads r k cs ⦃ p =>
    AreFrom p.val (if s.plan.values ∨ ∃ c ∈ (cs.val.map classOf).getLast?, c.kind = 2 then padsOf k s.round s.view else []) ⦄ := by
  have all := Calls.macs.pads_spec k r.round r.view hk
  rw [hr, hv] at all
  unfold run.Run.pads
  rw [hp]
  split
  · rwa [if_pos (.inl ‹_›)]
  rename_i v
  step as ⟨b, hb⟩
  split
  · have : cs.val = [] := by simp_all
    simp [v, this, AreFrom]
  have ne : cs.val ≠ [] := by simp_all
  have := List.length_pos_iff.2 ne
  step as ⟨i, hi⟩
  step as ⟨c, hc⟩
  have e : (cs.val.map classOf).getLast? = some (classOf c) := by
    rw [List.getLast?_map, List.getLast?_eq_getElem?, hc]
    simp [hi, this]
  rw [e]
  split <;> rename_i u
  · rwa [if_pos (.inr ⟨_, rfl, by simp [classOf, u]⟩)]
  · have : c.kind.val ≠ 2 := fun a => u (UScalar.eq_of_val_eq a)
    simp [v, classOf, this, AreFrom]
theorem places_spec (h : Seen r s) (t : Text) (ht : Wrote t []) (l : Bits) (hl : s.places k = some l) :
    run.Run.send_places r k .Places t ⦃ t' => Wrote t' l ∧ l.length < 2 ^ 58 ⦄ := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hl
  have total := lanes_sum s.plan s.round
  have := h.ready.plan.1.mass
  simp only [run.Run.send_places, stageEq, decide_true, bind_tc_ok, if_true]
  step with ((ordered_holds W.out r.plan (h.plan ▸ h.ready.plan.1)).1 r.round).1 as ⟨cs, hc⟩
  rw [h.plan, hr] at hc
  step with pads_spec k hk hr hv h.plan as ⟨p, hp⟩
  rw [deref_val, hc] at hp
  unfold Party.pads at hy
  generalize (if s.plan.values ∨ ∃ c ∈ (classes s.plan s.round).getLast?, c.kind = 2 then padsOf k s.round s.view else []) = S at hp hy
  replace hy : (classes s.plan s.round).foldlM (fun z c => c.steps.foldlM (turn s) z) ([], S) = some y := (foldlM_flat ..).symm.trans hy
  have len : (classes s.plan s.round).length = cs.val.length := by rw [← hc, List.length_map]
  unfold run.Run.send_places_loop
  refine index_loop _ (fun i (u : Text × alloc.vec.Vec mldsa.keccak.Stream) => ∃ z,
    ((classes s.plan s.round).take i).foldlM (fun z c => c.steps.foldlM (turn s) z) ([], S) = some z ∧
    AreFrom u.2.val z.2 ∧ Wrote u.1 z.1 ∧ z.1.length ≤ 2 ^ 16 * (((classes s.plan s.round).take i).map (·.lanes)).sum) _ _ _ _ (by simp)
    ⟨_, rfl, hp, ht, by simp⟩ ?_ ?_
  · rintro i it it' ⟨u, p⟩ hi en ⟨z, h1, h2, h3, h4⟩
    have hi : i.val < cs.val.length := by simpa using hi
    have hi' : i.val < (classes s.plan s.round).length := len ▸ hi
    have ej : (classes s.plan s.round)[i.val] = classOf cs.val[i.val] := by simp [← hc]
    have b := Pairs.take_le (·.lanes) (classes s.plan s.round) i.val
    obtain ⟨z', hz⟩ := foldlM_some hi' h1 hy
    simp only [run.Run.send_places_loop.body, en, bind_tc_ok, uncurry_apply_pair, Build.idx _ _ hi, lift, alloc.vec.Vec.deref_mut, ← h.plan]
    step with any_spec h cs.val[i.val] (ej ▸ class_ok (List.getElem_mem hi')) p.slice u z z' h2 h3 (by omega) (ej ▸ hz) as ⟨p', u', g1, g2, g3⟩
    rw [h.plan]
    refine ⟨_, rfl, _, (foldlM_next hi' h1).trans hz, g1, g2, ?_⟩
    rw [Pairs.sum_take _ _ hi', ej]
    simp only [classOf]
    omega
  · rintro it it' ⟨u, p⟩ en ⟨z, h1, h2, h3, h4⟩
    simp only [run.Run.send_places_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [len])] at h1 h4
    obtain rfl : z = y := Option.some.inj (h1.symm.trans hy)
    exact (spec_ok _).2 ⟨_, rfl, h3, by omega⟩

end Sends
end Refine.LargeEngine
