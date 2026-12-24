import Refine.GraupelKeygen.Proof.Program.PlaceNew
/-! # src/placement.rs and src/layout.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable [graupel_keygen.Ext] {R : Prog.Run} {p : program.Program} {pl : graupel_keygen.placement.Placement}
theorem placement_spec : graupel_keygen.layout.placement ⦃ pl => PlacementIs pl ⦄ := Place.placement_is
theorem PlacementIs.laid (h : PlacementIs pl) : LaidOut pl.layout :=
  ⟨h.layout.cts_eq, h.layout.pairs_eq, h.layout.ranges, h.tosses⟩
theorem rows_spec : graupel_keygen.placement.Placement.rows pl = ok pl.sets := by
  refine clone_vec _ _ fun S => ?_
  show mac.Placed.Insts.CoreCloneClone.clone S = _
  have u (v) := clone_vec core.clone.CloneUsize v fun _ => rfl
  have w (v) := clone_vec core.clone.CloneU32 v fun _ => rfl
  simp only [mac.Placed.Insts.CoreCloneClone.clone, mac.Stacks.Insts.CoreCloneClone.clone, u, w, Std.lift, bind_tc_ok]
theorem slot_wire (g : Good R p) (one : oneAt p = Layout.one) {a : ℕ} (ha : a < 16384 * 95) : a < p.wires.val := by
  have := (g.toFormed.den_base (R := R) (w := oneAt p) le_rfl).2.2
  unfold Layout.one at one; omega
theorem slots_spec (g : Good R p) {s : Slice U32} {n : ℕ} {a : ℕ → ℕ} (len : s.val.length = n) (ha : ∀ i < n, s.val[i]!.val = a i)
    (lt : ∀ i < n, a i < p.wires.val) (room : Room p (n + 1)) :
    graupel_keygen.placement.Placement.slots p s ⦃ r => Listed R p r.2 (n + 1) ∧ At r.2 r.1 n a ⦄ := by
  have small : n < 2 ^ 31 := by unfold Room at room; omega
  unfold graupel_keygen.placement.Placement.slots graupel_keygen.placement.Placement.slots_loop
  refine spec_bind (push_loop (fun (w : U32) (x : ℕ) => w.val = x) (fun v : alloc.vec.Vec U32 => v.val) (fun i : Fin n => a i) _
    (by simpa using len) rfl (fun i it it' v hi e hv => ?_) fun it it' v e => ?_) fun v hv => ?_
  · simp only [graupel_keygen.placement.Placement.slots_loop.body, e, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec s i (show i.val < s.val.length from len ▸ hi)) fun x hx => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun v' h' => spec.ret ⟨v', x, rfl, h', ?_⟩
    rw [hx, ← getElem!_pos s.val _ (len ▸ hi)]; exact ha i hi
  · simp only [graupel_keygen.placement.Placement.slots_loop.body, e, bind_tc_ok]; rfl
  · exact list_at g (by simpa using hv.1) (fun i hi => by simpa using hv.2 ⟨i, hi⟩ hi) lt room
variable (h : PlacementIs pl) (g : Good R p) (one : oneAt p = Layout.one) {region first count : Usize} {n st : ℕ} (hn : count.val = n)
include h g one hn
theorem twins_spec (hr : [0, 153728, 159360][region.val]? = some st) (hf : st + first.val + n ≤ 343680) (room : Room p (2 * n + 2)) :
    graupel_keygen.placement.Placement.impl.twins pl p region first count ⦃ r => Listed R p r.2 (2 * n + 2) ∧
      At r.2 r.1.val[0]! n (fun i => twin (st + first.val + i) 0) ∧ At r.2 r.1.val[1]! n fun i => twin (st + first.val + i) 1 ⦄ := by
  have tw : Place.TwinsAre 343680 pl.twins.val := h.twins
  have len := tw.len
  have lt (i) (hi : i < n) (s) (hs : s < 2) : twin (st + first.val + i) s < p.wires.val :=
    slot_wire g one (by have := twin_lt (t := st + first.val + i) (by omega) hs; omega)
  unfold graupel_keygen.placement.Placement.impl.twins graupel_keygen.placement.Placement.impl.twins_loop
  refine spec_bind (nats_some h.twin_starts hr) fun a ha => spec_bind (Pl.add_is (n := st + first) (by omega) (by omega)) fun b hb => ?_
  refine spec_bind (nats_some h.twin_starts hr) fun a' ha' => spec_bind (Pl.add_is (n := st + first) (by omega) (by omega)) fun b' hb' => ?_
  refine spec_bind (Pl.add_is (n := st + first + n) (by omega) (by omega)) fun e he => ?_
  generalize st + first.val = f at *
  refine spec_bind (index_loop _ (fun t (s : alloc.vec.Vec U32 × alloc.vec.Vec U32) => f ≤ t ∧
      nats s.1.val = (List.range (t - f)).map (fun i => twin (f + i) 0) ∧
      nats s.2.val = (List.range (t - f)).map fun i => twin (f + i) 1)
    (fun s => nats s.1.val = (List.range n).map (fun i => twin (f + i) 0) ∧
      nats s.2.val = (List.range n).map fun i => twin (f + i) 1) _ _ _ (by omega) ⟨by omega, by simp [hb, nats], by simp [hb, nats]⟩
    ?_ ?_) ?_
  · rintro t it it' ⟨l, r⟩ ht e' ⟨h0, h1, h2⟩
    have l1 := nats_len h1; have l2 := nats_len h2
    dsimp only at l1 l2 h1 h2
    simp only [graupel_keygen.placement.Placement.impl.twins_loop.body, e', bind_tc_ok]
    refine spec_bind (index_at _ (by omega)) fun x hx => spec_bind (Pl.array_at x (by decide)) fun y hy => ?_
    refine spec_bind (Pl.push_is _ _ (by omega)) fun l' hl => ?_
    refine spec_bind (index_at _ (by omega)) fun x' hx' => spec_bind (Pl.array_at x' (by decide)) fun y' hy' => ?_
    refine spec_bind (Pl.push_is _ _ (by omega)) fun r' hr => spec.ret ⟨(l', r'), rfl, by omega, ?_, ?_⟩
    all_goals rw [show t.val + 1 - f = (t.val - f) + 1 by omega]
    · exact hl ▸ Pl.nats_push h1 (by rw [hy, hx, show f + (t.val - f) = t.val by omega]; exact tw.at (side := 0) (by omega) (by decide))
    · exact hr ▸ Pl.nats_push h2 (by rw [hy', hx', show f + (t.val - f) = t.val by omega]; exact tw.at (side := 1) (by omega) (by decide))
  · rintro it it' ⟨l, r⟩ e' ⟨-, h1, h2⟩
    simp only [graupel_keygen.placement.Placement.impl.twins_loop.body, e', bind_tc_ok]
    rw [show e.val - f = n by omega] at h1 h2
    exact spec.ret ⟨_, rfl, h1, h2⟩
  · rintro ⟨l, r⟩ ⟨h1, h2⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (list_at g (by simpa using nats_len h1) (fun i hi => by simpa using nats_get h1 hi) (fun i hi => lt i hi 0 (by omega))
      (by unfold Room at room ⊢; omega)) ?_
    rintro ⟨w, p1⟩ ⟨s1, a1⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (list_at s1.good (by simpa using nats_len h2) (fun i hi => by simpa using nats_get h2 hi)
      (fun i hi => (lt i hi 1 (by omega)).trans_le s1.later.wires) (s1.room (by unfold Room at room ⊢; omega))) ?_
    rintro ⟨w', p2⟩ ⟨s2, a2⟩
    exact spec.ret ⟨(s1.trans s2).weaken (by omega), a1.mono s2.later, a2⟩
theorem free_spec (hr : [0, 163464][region.val]? = some st) (hf : st + first.val + n ≤ 347409) (room : Room p (n + 1)) :
    graupel_keygen.placement.Placement.impl.free pl p region first count ⦃ r => Listed R p r.2 (n + 1) ∧
      At r.2 r.1 n fun i => free (st + first.val + i) ⦄ := by
  have len := nats_len h.free
  unfold graupel_keygen.placement.Placement.impl.free
  refine spec_bind (nats_some h.free_starts hr) fun a ha => spec_bind (Pl.add_is (n := st + first) (by omega) (by omega)) fun b hb => ?_
  refine spec_bind (Pl.add_is (n := st + first + n) (by omega) (by omega)) fun e he => ?_
  refine spec_bind (range_at _ (by omega) (by omega)) fun s hs => ?_
  refine slots_spec g (by omega) (fun i hi => ?_) (fun i hi => slot_wire g one (free_lt (by omega))) room
  rw [hs.2 i (by omega), nats_get h.free (by omega), hb]
end Refine.GraupelKeygen.Program
