import Refine.MoulinMajorityFull.Proof.ProgramClaimMask
import Refine.MoulinMajorityFull.Proof.ProgramNodeMapCall
import Refine.MoulinMajorityFull.Proof.ProgramNodeSum
import Refine.MoulinMajorityFull.Proof.ProgramRoundLand3
import Refine.MoulinMajorityFull.Proof.ProgramRoundSquares
import Refine.MoulinMajorityFull.Proof.ProgramRoundStart
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeigh
import Refine.MoulinMajorityFull.Proof.ProgramVecList
open Refine.MoulinMajorityFull.Prog.Round moulin_majority_full.field moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)

theorem Wires.run_spec (c : program.Program) (first : Wire) (len : Usize) (h : len.val < 2 ^ 32) :
    program.Wires.run first len ⦃ w => IsW c w (Wv.run first.val len.val) ⦄ := by
  apply Prog.Vec.Wires.run_spec
  all_goals assumption
theorem Wires.dealt_spec (c : program.Program) (places : core.ops.range.Range Usize) (h : places.start.val ≤ places.end.val)
    (h' : places.end.val < 2 ^ 32) :
    program.Wires.dealt places ⦃ w => IsW c w (Wv.run places.start.val (places.end.val - places.start.val)) ⦄ := by
  apply Prog.Vec.Wires.dealt_spec
  all_goals assumption
theorem Wires.repeat_spec (c : program.Program) (wire : Wire) (len : Usize) (h : len.val < 2 ^ 32) :
    program.Wires.repeat wire len ⦃ w => IsW c w (Wv.rep wire.val len.val) ⦄ := by
  apply Prog.Vec.Wires.repeat_spec
  all_goals assumption
theorem Wires.len_spec {c : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) :
    program.Wires.impl.len w ⦃ r => r.val = v.len ⦄ := by
  apply Prog.Vec.Wires.len_spec
  all_goals assumption
theorem Wires.is_empty_spec {c : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) :
    program.Wires.is_empty w ⦃ r => r = decide (v.len = 0) ⦄ := by
  apply Prog.Vec.Wires.is_empty_spec
  all_goals assumption
theorem Wires.slice_spec {c : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) (r : core.ops.range.Range Usize)
    (ab : r.start.val ≤ r.end.val) (hb : r.end.val ≤ v.len)
    (ha : (if v.listed ≠ 0 then v.base + r.start.val else v.base + v.step * r.start.val) < 2 ^ 32) :
    program.Wires.slice w r ⦃ w' => IsW c w' (v.slice r.start.val r.end.val) ⦄ := by
  apply Prog.Vec.Wires.slice_spec
  all_goals assumption
theorem Wires.at_wire_spec {c : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) (e : v.listed = 0) (hl : 0 < v.len) :
    program.Wires.at_wire w ⦃ r => r.val = v.base ⦄ := by
  apply Prog.Vec.Wires.at_wire_spec
  all_goals assumption
theorem Wires.every_spec {c : program.Program} {w : program.Wires} {v : Wv} (h : IsW c w v) (e : v.listed = 0) (s : Usize) (hs : 0 < s.val)
    (hs' : s.val < 2 ^ 32) (hst : v.step * s.val < 2 ^ 32) :
    program.Wires.every w s ⦃ w' => IsW c w' (v.every s.val) ⦄ := by
  apply Prog.Vec.Wires.every_spec
  all_goals assumption

namespace Prog
variable {c : program.Program} {m : Prog}

theorem public_spec (hw : System.Platform.numBits = 64) (signs shows : Usize) (dealt : Array Usize 2#usize) (pre : PreStart signs.val (dealtOf dealt))
    (pts : Bool → ℕ → Moulin.Fp) :
    program.Program.public signs dealt shows ⦃ c => Is c (start true pts signs.val (dealtOf dealt)) ⦄ := by
  apply Round.public_spec
  all_goals assumption
theorem new_spec (hw : System.Platform.numBits = 64) (points : secret.Secret (alloc.vec.Vec field.Fp)) (signs shows : Usize)
    (dealt : Array Usize 2#usize) (pre : PreStart signs.val (dealtOf dealt))
    (hl : (points : alloc.vec.Vec field.Fp).val.length = dealtOf dealt false + dealtOf dealt true)
    (hc : ∀ x ∈ (points : alloc.vec.Vec field.Fp).val, FpOk x) :
    program.Program.new points signs dealt shows ⦃ c => Is c (start false
      (ptsOf (points : alloc.vec.Vec field.Fp).val (dealtOf dealt)) signs.val (dealtOf dealt)) ⦄ := by
  apply Round.new_spec
  all_goals assumption

theorem one_spec (h : Is c m) : c.one ⦃ r => r.val = m.one ⦄ := by
  apply Vec.one_spec
  all_goals assumption
theorem take_spec (h : Is c m) (k : program.Dealt) (n : Usize) (pre : m.PreTake (dealtKind k) n.val) :
    c.take k n ⦃ r => Is r.2 (m.take (dealtKind k) n.val).2 ∧ IsW r.2 r.1 (m.take (dealtKind k) n.val).1 ∧ Ext c r.2 ⦄ := by
  apply Vec.take_spec
  all_goals assumption
theorem keep_spec (h : Is c m) (x : Slice field.Fp) (hx : ∀ a ∈ x.val, FpOk a) (pre : m.PreKeep (x.val.map fpOf)) :
    c.keep x ⦃ r => Is r.2 (m.keep (x.val.map fpOf)).2 ∧ r.1.val = (m.keep (x.val.map fpOf)).1 ∧ Ext c r.2 ⦄ := by
  apply Vec.keep_spec
  all_goals assumption
theorem roots_spec (h : Is c m) {a : program.Wires} {v : Wv} (ha : IsW c a v) (e : v.listed = 0 ∧ v.step = 1 ∧ v.base + v.len ≤ m.signs)
    (hl : 0 < m.landed) : c.roots a ⦃ r => r.val = v.base ⦄ := by
  apply Vec.roots_spec
  all_goals assumption
theorem list_spec (h : Is c m) (l : Slice Wire) (pre : m.PreList (l.val.map (·.val))) :
    c.list l ⦃ r => Is r.2 (m.list (l.val.map (·.val))).2 ∧ IsW r.2 r.1 (m.list (l.val.map (·.val))).1 ∧ Ext c r.2 ⦄ := by
  apply Vec.list_spec
  all_goals assumption
theorem at_spec (h : Is c m) {w : program.Wires} {v : Wv} (hw : IsW c w v) (hm : m.Made v) (i : Usize) (hi : i.val < v.len) :
    c.at w i ⦃ r => r.val = v.get m.lists i.val ⦄ := by
  apply Vec.at_spec
  all_goals assumption
theorem concat_spec (h : Is c m) (parts : Slice program.Wires) (l : List Wv) (hp : List.Forall₂ (IsW c) parts.val l)
    (hm : ∀ v ∈ l, m.Made v) (pre : m.PreList (l.flatMap (·.all m.lists))) :
    c.concat parts ⦃ r => Is r.2 (m.concat l).2 ∧ IsW r.2 r.1 (m.concat l).1 ∧ Ext c r.2 ⦄ := by
  apply Vec.concat_spec
  all_goals assumption
theorem sum_spec (h : Is c m) (terms : Slice program.Term) (ht : terms.val.length < 2 ^ 32) (hc : ∀ z ∈ terms.val, FpOk z.2)
    (pre : m.PreSum (terms.val.map termOf)) :
    c.sum terms ⦃ r => Is r.2 (m.sum (terms.val.map termOf)).2 ∧ r.1.val = (m.sum (terms.val.map termOf)).1 ∧ Ext c r.2 ⦄ := by
  apply Node.sum_spec
  all_goals assumption
theorem lanes_spec (h : Is c m) (inputs : Slice (program.Wires × program.By)) (hi : inputs.val.length < 2 ^ 32) (l : List (Wv × By))
    (hl : List.Forall₂ (fun z y => IsW c z.1 y.1 ∧ IsBy z.2 y.2) inputs.val l) (pre : m.PreLanes l)
    (hk : ∀ z ∈ l, ∀ s f, z.2 = .kept s f → m.follows = false → f + z.1.len ≤ m.kept.length) :
    c.lanes inputs ⦃ r => Is r.2 (m.lanes l).2 ∧ IsW r.2 r.1 (m.lanes l).1 ∧ Ext c r.2 ⦄ := by
  apply Node.lanes_spec
  all_goals assumption
theorem combine_spec (h : Is c m) {x y : program.Wires} {vx vy : Wv} (hx : IsW c x vx) (hy : IsW c y vy) (a b : field.Fp)
    (ha : FpOk a) (hb : FpOk b) (pre : m.PreLanes [(vx, .num (fpOf a)), (vy, .num (fpOf b))]) :
    c.combine x a y b ⦃ r => Is r.2 (m.combine vx (fpOf a) vy (fpOf b)).2 ∧ IsW r.2 r.1 (m.combine vx (fpOf a) vy (fpOf b)).1 ∧ Ext c r.2 ⦄ := by
  apply Node.combine_spec
  all_goals assumption
theorem map_spec (h : Is c m) {x : program.Wires} {v : Wv} (hx : IsW c x v) (p : program.Mapping) (pre : m.PreMap v) :
    c.map x p ⦃ r => Is r.2 (m.map v (mapOf p)).2 ∧ IsW r.2 r.1 (m.map v (mapOf p)).1 ∧ Ext c r.2 ⦄ := by
  apply Node.map_spec
  all_goals assumption

theorem show_spec (h : Is c m) {v : program.Wires} {vv : Wv} (hv : IsW c v vv) (pre : m.PreClaim ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ vv)
    (hq : m.count + vv.len < 2 ^ 32 ∧ m.products + 0 < 2 ^ 32) :
    c.reveal v ⦃ r => Is r.2 (m.shows vv).2 ∧ Places r.1 (m.shows vv).1 ∧ Ext c r.2 ⦄ := by
  apply Claim.show_spec
  all_goals assumption
theorem show_less_spec (h : Is c m) (a : Array program.Wires 2#usize) {vx vy vm : Wv} (o : Option program.Wires) (ov : Option Wv)
    {masks : program.Wires} (hx : IsW c (a.val.getD 0 masks) vx) (hy : IsW c (a.val.getD 1 masks) vy) (hm : IsW c masks vm)
    (ho : Option.Rel (IsW c) o ov) (pre : m.PreShowLess vx vy vm) (hc : m.PreClaim vx vy vm)
    (hv : ∀ v ∈ ov, v.len = vm.len ∧ m.Made v ∧ ¬ m.Waits v) (hr : m.PreNode vm.len) (mk : Option (Bool × ℕ))
    (hq : m.count + vm.len < 2 ^ 32 ∧ m.products + vx.len < 2 ^ 32) :
    c.reveal_less a o masks ⦃ r => Is r.2 (m.showLess vx vy ov vm mk).2 ∧ Places r.1 (m.showLess vx vy ov vm mk).1 ∧ Ext c r.2 ⦄ := by
  apply Claim.show_less_spec
  all_goals assumption
theorem unmasked_spec (h : Is c m) {masks : program.Wires} {vm : Wv} (hm : IsW c masks vm) (s : core.ops.range.Range Usize)
    (pre : m.PreLanes [(vm, .one), (Wv.rep m.one vm.len, .shown s.start.val)]) (hs : s.start.val < 2 ^ 31) :
    c.unmasked masks s ⦃ r => Is r.2 (m.unmasked vm (s.start.val, s.end.val)).2 ∧
      IsW r.2 r.1 (m.unmasked vm (s.start.val, s.end.val)).1 ∧ Ext c r.2 ⦄ := by
  apply Claim.unmasked_spec
  all_goals assumption
theorem masked_spec (h : Is c m) (k : program.Dealt) (n : Usize) (a : Array program.Wires 2#usize) {vx vy : Wv}
    (o : Option program.Wires) (ov : Option Wv) {d : program.Wires} (hx : IsW c (a.val.getD 0 d) vx) (hy : IsW c (a.val.getD 1 d) vy)
    (ho : Option.Rel (IsW c) o ov) (pt : m.PreTake (dealtKind k) n.val)
    (pre : m.PreShowLess vx vy (m.take (dealtKind k) n.val).1) (hc : m.PreClaim vx vy ⟨0, 0, 1, 0⟩)
    (hv : ∀ v ∈ ov, v.len = n.val ∧ m.Made v ∧ ¬ m.Waits v) (hr : m.PreNode (2 * n.val)) (hs : m.count < 2 ^ 31)
    (hq : m.count + n.val < 2 ^ 32 ∧ m.products + vx.len < 2 ^ 32) :
    c.masked k n a o ⦃ r => Is r.2 (m.masked (dealtKind k) n.val vx vy ov).2 ∧ IsMasked r.2 r.1 (m.masked (dealtKind k) n.val vx vy ov).1 ∧
      Ext c r.2 ⦄ := by
  apply Claim.masked_spec
  all_goals assumption
theorem times_spec (h : Is c m) {x y : program.Wires} {vx vy : Wv} (hx : IsW c x vx) (hy : IsW c y vy)
    (pt : m.PreTake false vx.len) (hu : ∀ k < vx.len, m.first false + m.taken false + k ∉ m.used) (pre : vx.len = vy.len)
    (hc : m.PreClaim vx vy ⟨0, 0, 1, 0⟩) (hr : m.PreNode vx.len) (hs : m.count < 2 ^ 31)
    (hq : m.count + vx.len < 2 ^ 32 ∧ m.products + vx.len < 2 ^ 32) :
    c.times x y ⦃ r => Is r.2 (m.times vx vy).2 ∧ IsW r.2 r.1 (m.times vx vy).1 ∧ Ext c r.2 ⦄ := by
  apply Claim.times_spec
  all_goals assumption
theorem tie_spec (h : Is c m) {x : program.Wires} {vx : Wv} (hx : IsW c x vx) (pt : m.PreTake true vx.len)
    (hu : ∀ k < vx.len, m.first true + m.taken true + k ∉ m.used) (hv : m.Made vx ∧ ¬ m.Waits vx) (hr : m.PreNode (2 * vx.len)) (hs : m.count < 2 ^ 31)
    (hq : m.count + vx.len < 2 ^ 32 ∧ m.products + 0 < 2 ^ 32) :
    c.tie x ⦃ r => Is r.2 (m.tie vx).2 ∧ IsMasked r.2 r.1 (m.tie vx).1 ∧ Ext c r.2 ⦄ := by
  apply Claim.tie_spec
  all_goals assumption

theorem shown_spec (h : Is c m) (s : core.ops.range.Range Usize) (ab : s.start.val ≤ s.end.val)
    (hb : s.end.val ≤ m.values.length) :
    c.revealed s ⦃ r => r.val.map fpOf = (m.values.drop s.start.val).take (s.end.val - s.start.val) ∧ ∀ x ∈ r.val, FpOk x ⦄ := by
  apply Vec.shown_spec
  all_goals assumption
theorem waiting_spec (h : Is c m) (e : m.values.length ≤ m.count) : c.waiting ⦃ r => r.val = m.waiting ⦄ := by
  apply Vec.waiting_spec
  all_goals assumption
theorem boarding_spec (h : Is c m) :
    c.outbound ⦃ r => (m.follows = false → (∀ x ∈ (r : alloc.vec.Vec field.Fp).val, FpOk x) ∧
      ∀ v, (r : alloc.vec.Vec field.Fp).val.map fpOf = m.boarding (m.path v)) ∧
      (m.follows = true → (r : alloc.vec.Vec field.Fp).val = []) ⦄ := by
  apply Round.boarding_spec
  all_goals assumption
theorem land_spec (h : Is c m) (sums : Slice field.Fp) (hc : ∀ x ∈ sums.val, FpOk x) (pre : m.PreLand (sums.val.map fpOf)) :
    c.receive sums ⦃ c' => Is c' (m.land (sums.val.map fpOf)) ∧ Ext c c' ⦄ := by
  apply Round.land_spec
  all_goals assumption
theorem plain_spec (h : Is c m) :
    c.plain ⦃ r => (m.follows = false → ∀ v, r.val.map fpOf = (List.range (m.dealt false)).map fun n => m.val (m.path v) n) ∧
      (m.follows = true → r.val = []) ∧ ∀ x ∈ r.val, FpOk x ⦄ := by
  apply Vec.plain_spec
  all_goals assumption
theorem closed_spec (h : Is c m) (e : m.Closed) : c.closed ⦃ r => r.val = m.products ⦄ := by
  apply Vec.closed_spec
  all_goals assumption
theorem test_squares_spec (h : Is c m) (hk : m.kept = []) (hs : m.signs ≤ m.values.length) (hs' : m.signs < 2 ^ 31) :
    c.test_squares ⦃ r => (m.SquaresOk ∧ r.1 = .Ok () ∧ Is r.2 m.testSquares ∧ Ext c r.2) ∨
      (¬ m.SquaresOk ∧ r.1 = .Err (.Failed .SquareOrBit) ∧ r.2 = c) ⦄ := by
  apply Round.test_squares_spec
  all_goals assumption
theorem weigh_spec (h : Is c m) (hd : m.follows = false) (e : m.Closed) (r : Kp) (hr : KpOk r) (length : Usize)
    (hl : m.products ≤ length.val) :
    c.weigh r length ⦃ z => ∀ v, let w := m.weigh (m.path v) (kpOf r)
      (z.1 : alloc.vec.Vec Kp).val.length = length.val ∧ (z.2.1 : alloc.vec.Vec field.Fp).val.length = length.val ∧
      (z.2.2 : alloc.vec.Vec Kp).val.length = 1 ∧
      (∀ n < length.val, ∃ a b, (z.1 : alloc.vec.Vec Kp).val[n]? = some a ∧ KpOk a ∧ kpOf a = w.1 n ∧
        (z.2.1 : alloc.vec.Vec field.Fp).val[n]? = some b ∧ FpOk b ∧ fpOf b = w.2.1 n) ∧
      ∃ a, (z.2.2 : alloc.vec.Vec Kp).val[0]? = some a ∧ KpOk a ∧ kpOf a = w.2.2 ⦄ := by
  apply Round.weigh_spec
  all_goals assumption
end Prog
end Refine.MoulinMajorityFull
