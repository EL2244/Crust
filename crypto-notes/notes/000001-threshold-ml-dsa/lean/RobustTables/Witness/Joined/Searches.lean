import RobustTables.Witness.Joined.Limits

/-! # Joined accounts: further free searches

Named points are rules on all disputes, bundles may read the name of a batch, a rule may keep other factors beside no shared factor, and shared factors beside no row are not tested. -/
noncomputable section
namespace RobustTables.Witness.Knitted
open Common Common.KeyOnly Finset Function Classical SeedEngine MoulinTables MoulinTables.Wire Firm Firm.Joint
open RobustTools (Claim Checks Quad)
open Groups (Grouped Row)
variable {p : Profile} {X : Firm p} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}

/-- **Limit: named points of masks are a rule on all disputes.** Game and simulator take any such rule, and the hand of each holder reads it at a dispute. -/
theorem points_are_rules {J : X.Knit} (U : Sets p.Party p.f) {Q : Type} {A : Q → Type} (E : Knit.Ports J C Q A) (B : J.Board) (strict : Prop) (r : X.Dispute → X.R.K) (k : J.Streams C) :
    Knit.deed U E B {} strict (.fix { mask := fun d _ _ _ => (r d, 0) } k) = pure ((), { fixed := some ({ mask := fun d _ _ _ => (r d, 0) }, k) }) ∧
    ∀ (W : J.World C) d e g, W.1.side = { mask := fun d _ _ _ => (r d, 0) } →
      Joint.hand U W g .key (.mask d e none) = X.R.ptsK.fill 0 U.1 (W.1.masks d e).1 (fun _ => r d) g := by
  refine ⟨rfl, fun W d e g h => ?_⟩
  show X.R.ptsK.fill 0 U.1 (W.1.masks d e).1 (fun i => (W.1.side.mask d e none i).1) g = _
  rw [h]
variable {J : X.Joint}
/-- Bundles that read a property of the name of the batch. -/
def byName (P : Name → Prop) (x : Fin J.R.most × Fin 256) : Name → List J.Bundle := fun b => if P b then [] else [[(1, x)]]
omit [Fintype X.R.R₁] in
/-- **Limit: the joined account of a run decides any property of the name of a batch, through its bundles.** It meets the premises, and after round 1 it has no row just if the property holds. -/
theorem bundles_decide {ε : ℝ} (hX : X.Ok ε) (ok : J.Ok C) (P : Name → Prop) (x : Fin J.R.most × Fin 256) :
    Knit.Ok ⟨J, joinedRun (byName P x)⟩ C ∧ ∀ b j g m, j ∈ X.crew b → x.1.val < J.R.width b →
      ((flat C (joinedRun (byName P x) b j ⟨⟨g, g, []⟩, [(⟨g, g, []⟩, m)], none⟩) .word).all = [] ↔ P b) := by
  refine ⟨(joinedRule p X J C ε hX ok).1 _, fun b j g m hj w => ?_⟩
  have : (univ.toList.filter fun x => decide (j ∈ ((⟨g, g, []⟩ : J.R.Sight).frame b (.inr x)).P)) = [] :=
    List.filter_eq_nil_iff.2 fun x _ => by rcases x with x | x <;> simp [Course.Sight.frame]
  by_cases h : P b
  · simp [flat, Groups.spread, joinedRun, Groups.Grouped.spread, Claim.all, onMessage, this, byName, h]
  · simp [flat, Groups.spread, joinedRun, Groups.Grouped.spread, Claim.all, onMessage, this, byName, h, sentOf, Course.Sight.frame, hj, w]
/-- A rule of no work, with one row in each ring whose other factors are all 1. -/
def tailRule (J : X.Joint) : X.Knit := ⟨J, fun _ _ _ _ => ⟨[], [], 0, [⟨⟨[], 0⟩, 1⟩], []⟩⟩
/-- **Limit: a rule of no work may keep other factors beside no shared factor.** It meets the premises and is allowed. -/
theorem tail_rule (ok : J.Ok C) : (tailRule J).Ok C ∧ ∀ b j r, Allowed C ((tailRule J).account b j r) ∧
    ((tailRule J).account b j r .word).shared = [] ∧ ((tailRule J).account b j r .word).rows.map (·.other 0) = [1] := by
  refine ⟨⟨ok, fun b j r h _ c y hy => ?_⟩, fun b j r => ⟨⟨fun c => ⟨?_, ?_⟩, fun c y hy => ?_, ?_, fun c => Nat.zero_le _⟩, rfl, rfl⟩⟩
  · obtain rfl : y = (⟨[], 0⟩, 0) := List.mem_singleton.1 hy
    simp [Quad.eval]
  · have := ok.ledger.room.1
    show 1 ≤ J.Y.cap
    omega
  · exact (if_pos rfl).mpr rfl
  · obtain rfl : y = (⟨[], 0⟩, 0) := List.mem_singleton.1 hy
    exact ⟨nofun, 0, Submodule.zero_mem _, 0, fun _ _ => by simp⟩
  · exact Finset.sup_le fun c _ => Nat.zero_le _
/-- A statement with no row and any lists of shared factors. -/
def idle (J : X.Joint) (l : (c : Ring) → List ((J.WireOf c → J.Y.carrier c) → J.Y.carrier c)) : J.Grouping := fun c => ⟨l c, [], 0, [], []⟩
/-- One shared factor that reads a property of the hand. -/
def probing (J : X.Joint) (P : (J.WireOf .key → X.R.K) → Prop) : J.Grouping :=
  idle J fun | .key => [fun u => if P u then (1 : X.R.K) else 0] | .wide => [] | .lane => [] | .word => []
omit [Fintype X.R.R₁] in
/-- **Limit: shared factors beside no row are tested for neither degree nor number.** Each list of functions of the hand is allowed at all caps. Two such statements have the same rows, and are
equal just if no hand has the property. -/
theorem idle_decides : (∀ l, Allowed C (idle J l)) ∧ ∀ P, flat C (probing J P) = flat C (probing J fun _ => False) ∧ (probing J P = probing J (fun _ => False) ↔ ∀ u, ¬ P u) := by
  refine ⟨fun l => ⟨fun c => ⟨Nat.zero_le _, (if_pos (show (idle J l c).spread.Plain from rfl)).mpr rfl⟩, fun c y hy => absurd hy List.not_mem_nil,
    Finset.sup_le fun _ _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, fun P => ⟨rfl, fun h u hu => ?_, fun h => ?_⟩⟩
  · have e := congrArg (fun T : J.Grouping => (T .key).shared.map (· u)) h
    simp [probing, idle, hu] at e
  · rw [show P = fun _ => False from funext fun n => propext ⟨h n, False.elim⟩]

end RobustTables.Witness.Knitted
