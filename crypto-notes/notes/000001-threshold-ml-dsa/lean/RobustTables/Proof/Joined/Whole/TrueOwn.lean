import RobustTables.Proof.Joined.Whole.WiresLie
import RobustTables.Proof.Joined.Whole.TrueRows
import RobustTables.Proof.Both.Truth

/-! # The hand of one holder, as a world in which it alone is named -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open Holding' Wiring'
open RobustTables.Sworn.WideRow (phi_mem)
namespace Alone
section World
omit [Fintype F.R.Slot] [Fintype F.R.R₁]
variable (C' : Finset p.Party) (R : Y.firm.World) (m : Mine F) (j : p.Party) (o : Values F.R) (coin : Name → CoinKeys F.R) (kit : Name → KitKeys F.R)
/-- The points of j on the key. -/
def keyAt : Named F.R where
  s₁ := fun t _ l => F.R.ptsQ.fill (F.R.lanes.x t) C' (R.values.s₁ l) ((R.named none).s₁ t · l) j
  gram := fun i _ => F.R.ptsL.fill 0 C' (F.R.up (R.values.gram i)) ((R.named none).gram i) j
/-- The points of j as named points, with any values. -/
def alone : Y.firm.World where
  named := fun | none => keyAt C' R j | y => m y
  points n _ := keyPoints C' (R.points n) n (R.keys n) j
  side := { pair e _ := F.R.ptsK.fill 0 C' (R.pair e) (R.side.pair e) j
            mask d e := fun
              | none => fun _ => (F.R.ptsK.fill 0 C' (R.masks d e).1 (fun i => (R.side.mask d e none i).1) j,
                  F.R.ptsL.fill 0 C' (R.masks d e).2 (fun i => (R.side.mask d e none i).2) j)
              | some l => R.side.mask d e (some l) }
  values := o
  coin := coin
  kit := kit
  masks := R.masks
variable {ε : ℝ} (ok : F.R.Ok ε)
include ok
theorem keys_own (k k' : Y.firm.Keys) (n : Name) (u : p.Party → Y.firm.Keys) :
    keyPoints {j} (fun _ => keyPoints C' u n k j) n k' j = keyPoints C' u n k j := by
  funext x
  simp only [keyPoints, Points.fill_mem ok.zero.1 _ _ (mem_singleton_self j)]
  split_ifs <;> rfl
theorem alone_rest (c : Ring) (y : Y.firm.WireOf c) (h : ¬ OfItem c y) :
    (alone C' R m j o coin kit).hand {j} J.Y.away J.Y.toWords j c y = R.hand C' J.Y.away J.Y.toWords j c y := by
  have me := mem_singleton_self j
  cases c <;> cases y <;> try exact (h trivial).elim
  · exact congrFun (keys_own C' j ok _ _ _ _) _
  · exact Points.fill_mem ok.zero.1 _ _ me
  · rename_i l; cases l; exacts [Points.fill_mem ok.zero.1 _ _ me, rfl]
  · exact Points.fill_mem ok.zero.2.1 _ _ me
  · rename_i l; cases l; exacts [Points.fill_mem ok.zero.2.1 _ _ me, rfl]
  · exact congrArg Y.emb (Points.fill_mem (ok.lanes _) _ _ me)
end World
variable {X : Rules F C C'} {ε : ℝ}
/-- The hand of j on the wires of the first four statements. -/
theorem hand_alone (ok : F.R.Ok ε) (src : Sources Y) (W : World J.toJoint C) (j o coin kit) (c : Ring) (y : Y.firm.WireOf c) : hand X src W j c (.inl (J.old c y)) =
    (alone C'.1 W.rest.1 (holdings X src W j) j o coin kit).hand {j} J.Y.away J.Y.toWords j c y := by
  rw [hand_old, oldHand]
  split_ifs with h
  · rw [hand_own ok _ _ c y h, hand_own ok _ _ c y h]
    cases c <;> cases y <;> rfl
  · rw [alone_rest _ _ _ _ _ _ _ ok c y h]
    cases c <;> rfl
/-- A statement with no input on these wires reads this part of the larger hand. -/
theorem sound_wider {S : J.Y.Statement} (hS : ∀ r, (S r).inner = []) {h : (accounting J.toJoint C).Hand} {e}
    (z : Checks.Sound (G := (J.Y.accounting C).toChecks) S (fun c => (fun y => (h c).1 (.inl (J.old c y)), 0)) 0) :
    Checks.Sound (G := (accounting J.toJoint C).toChecks) (Whole.wider (Joint.wider S)) h e := fun c => by
  have := (Both.Bridge.holds_iff _ _).1 (z c)
  refine (Both.Bridge.holds_iff _ _).2 fun q hq => ?_
  simp only [Whole.wider, Joint.wider, hS, List.map_nil, List.mapIdx_nil, List.nil_append, List.mem_map, List.map_map] at this hq
  obtain ⟨y, hy, rfl⟩ := hq
  have := this y hy
  simp only [RobustTools.Claim.wires, Whole.wider, Joint.wider, hS, List.map_nil, List.length_nil, Nat.not_lt_zero, if_false, RobustTools.Quad.eval, List.map_map,
    comp_apply] at this ⊢
  exact this

/-- A statement with no shared factor has the rows of the plain one. -/
theorem sound_lone {S : Whole.Statement J.toJoint} {h : (accounting J.toJoint C).Hand} {e} (z : Checks.Sound (G := (accounting J.toJoint C).toChecks) S h e) :
    Checks.Sound (G := (accounting J.toJoint C).toChecks) (flat C fun r => Groups.lone (S r)) h e := by
  rwa [flat, (Groups.firstPart (accounting J.toJoint C).toChecks).2]

/-! ## Residues -/
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem point_mem (hx : ∀ j, F.R.ptsL.x j ∈ F.R.up.range) {u : Sets p.Party p.f → F.R.L} (h : ∀ U, u U ∈ F.R.up.range) (l) : F.R.ptsL.point 0 u l ∈ F.R.up.range :=
  sum_mem fun U _ => mul_mem (h U) (phi_mem hx (zero_mem _) (hx l) _)
theorem residues_owned (hx : ∀ j, F.R.ptsL.x j ∈ F.R.up.range) (d : Told F) (t : F.Streams) (l i y) : Residues (X := Y.firm) (owned (d.result X t l) i y) := by
  cases y with
  | kit n =>
    refine ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, fun _ => ?_⟩
    simp only [owned, Told.result]
    cases z : (d.order.program (X.layout d.order)).out .wide (i, none) with
    | none => exact zero_mem _
    | some u =>
      simp only [Option.map_some, Option.getD_some, Describing.wire_plain (Wiring.placed_out _ _ u z).1]
      exact add_mem (point_mem hx (fun U => u.wire.piece_mem ..) l) (u.wire.const_mem _)
  | _ => exact ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, fun _ => zero_mem _⟩
theorem residues_holdings (hx : ∀ j, F.R.ptsL.x j ∈ F.R.up.range) (src : Sources Y) (W : World J.toJoint C) (l y) : Residues (X := Y.firm) (holdings X src W l (some y)) := by
  have a : Residues (X := Y.firm) (learned X src W l (some y)) := by
    rcases learned_cases (J := J) X src y with ⟨-, h⟩ | ⟨d, n, -, _, h⟩ <;> rw [h]
    exacts [Sworn.Bridge.residues_empty, residues_owned hx d _ l _ y]
  rcases holdings_cases (J := J) X src y with ⟨-, h⟩ | ⟨x, -, -, h⟩ <;> rw [h]
  · exact a
  · exact ⟨a.1, fun _ _ => add_mem (point_mem hx (fun _ => ⟨_, rfl⟩) l) ⟨_, rfl⟩, a.2.2⟩
/-- Kits and coins have no second form. -/
theorem bare_other (src : Sources Y) (W : World J.toJoint C) (l) {y} (h : ∀ n, y ≠ .attempt n) : bare (holdings X src W l (some y)) = holdings X src W l (some y) := by
  rcases holdings_cases (J := J) X src y with ⟨-, e⟩ | ⟨x, -, c, -⟩
  · rw [e]
    rcases learned_cases (J := J) X src y with ⟨-, h⟩ | ⟨d, n, -, _, h⟩ <;> rw [h]
    exacts [rfl, bare_owned ..]
  · exact (h _ c).elim
end Alone

end RobustTables.Whole.Knit.Hop
