import Aggregate.Circuit.Proof.Fidelity.ModJointB
import Aggregate.Circuit.Proof.Fidelity.ModPinnedForced
import Aggregate.Circuit.Proof.Fidelity.ModPinnedSteps
import Aggregate.Circuit.Proof.Fidelity.PinnedAux
import Aggregate.Circuit.Proof.Fidelity.PinnedKind
import Aggregate.Inner.Proof.Tables.Pinned
open Aggregate.Iop.ClaimFold Aggregate.Iop.Fields

open Classical Finset
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Shown (System sorts Kind)
open Aggregate.Iop.Fidelity.PinsTie (Row ids₁)
open Aggregate.Iop.Fidelity.Pinned (tied_limbs first_call)
open Aggregate.Iop.InnerGame (Labels)

namespace Aggregate.Iop.Mod.Fidelity.End

open Aggregate.Iop.Fields (K E4)

theorem head_fits {x : Row} (hx : x ∈ classes) (bm : List K) (s : ℕ) (clear : List K) (ρ : MessageClaim.MsgList)
    (hs : s < 2 ^ (x.pins.n + 1)) : ((head (cls x) bm s clear).on ρ 0).Fits :=
  (pinned_tables _ (mem_pinned hx) ids₁ _ s (Scheme.word ρ) hs (filter_subset _ _)
    (class_all hx ⟨0, 0, 4⟩).1.1).1

theorem kind_follows (hL : Joint.LinksStmt) (hR : Joint.RowsStmt) (hFo : Joint.FollowsStmt)
    {x : Row} (hx : x ∈ classes) (bm s clear ρ) (hs : s < 2 ^ (x.pins.n + 1)) (Row : Type)
    [Inhabited Row] (wd : Row → ℕ → K) :
    FollowsQ (InnerGame.innerQ wd Ran.e4 ((head (cls x) bm s clear).on ρ 0)) (steps x) := by
  have has := has_head (x := x) bm s clear ρ 0
  have fits := head_fits hx bm s clear ρ hs
  have ids : ((head (cls x) bm s clear).on ρ 0).ids₁ = ids₁ := rfl
  have hM : Rows.machineSteps limbs embAlg ((head (cls x) bm s clear).on ρ 0).M =
      Rows.machineSteps limbs embAlg (x.tabs.rm β ∅ 0) := rfl
  generalize (head (cls x) bm s clear).on ρ 0 = Z at has fits ids hM
  obtain ⟨ag, -, -, ⟨-, hn, -⟩, -⟩ := agree_all hx ⟨0, 0, 4⟩ Z rfl has
  refine hFo Q limbs embAlg Q.limb _ (cls x) Z _ _ _ _ Row wd tied_limbs fits ag
    (fun t => ?_) (hL Q limbs embAlg Q.limb Z tied_limbs).1 (fun l₀ l₁ p₁ v₁ => ?_) fun a cs out => ?_
  · rw [← hM]; exact (hR Q limbs embAlg Q.limb Z tied_limbs fits).2 t
  · rw [hn]; exact BoolHalf.half_steps K Q E4 limbs embAlg tied_limbs.named _ _ _ _ _ _ _
  · exact Opening.open_follows Q limbs Q.limb embAlg _ _ _ _ tied_limbs
      ((schedule_all hx Z has ids).2 Q limbs fun _ _ => rfl) Row _ wd _ out a cs

theorem kind_ok (hL : Joint.LinksStmt) (hR : Joint.RowsStmt) (hFo : Joint.FollowsStmt) {x : Row}
    (hx : x ∈ classes) : KindOk doms (kind x) := by
  have c := class_all hx ⟨0, 0, 4⟩
  exact ⟨mem_pinned hx, c.1.1, c.2.2.1.1, c.2.2.1.2, rfl, rfl, rfl, rfl, rfl,
    steps_sound x hx, steps_lead x hx, fun bm s clear ρ hs => ⟨steps_rounds hx bm s clear ρ,
      steps_sites hx bm s clear ρ, fun Row _ wd => kind_follows hL hR hFo hx bm s clear ρ hs Row wd⟩⟩

theorem before_call {x : Row} (hx : x ∈ classes) {st} (h : (kind x).Admits st) :
    (cls x).before.map Fields.word <+: st.msg.1.reverse.headD [] := by
  have l : ((cls x).before.map Fields.word).length = 16 := by
    rw [List.length_map]
    rcases mem_classes hx with rfl | rfl | rfl <;> rfl
  rw [← first_call (kind x) (show 17 ≤ _ + 10272 + 4 by omega), ← l]
  obtain ⟨t, ht⟩ := h.2.1
  rw [← ht]
  exact ⟨[], (List.append_nil _).trans List.take_left.symm⟩

theorem free_mem {nm y x r L} (k : Fin (y.S.mu + y.S.m + 6))
    (hk : zOf y.S.mu y.S.m y.cz k = none) : k ∈ (made nm y x r L).pinned.S :=
  (@mem_filter _ _ (fun a => (zOf y.S.mu y.S.m y.cz a).decidableEqNone) _ _).2 ⟨mem_univ k, hk⟩

theorem ok_of (hL : Joint.LinksStmt) (hR : Joint.RowsStmt) (hF : Joint.ForcesStmt)
    (hFo : Joint.FollowsStmt) : Last.OkStmt := by
  intro name file P hP inj
  have get : ∀ z ∈ systems name file, ∃ b ∈ bytes, ∃ y x r L, Got name file b y x r L ∧
      z = made (name b) y x r L := fun z hz => by
    obtain ⟨b, hb, e⟩ := List.mem_filterMap.1 hz
    obtain ⟨y, x, r, L, h⟩ := has_of name hP hb
    exact ⟨b, hb, y, x, r, L, h, Option.some.inj (e.symm.trans h.system)⟩
  refine ⟨⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun z hz z' hz' st a a' => ?_, doms_apart⟩,
    fun b hb => ?_⟩
  · obtain ⟨b, -, y, x, r, L, h, rfl⟩ := get z hz
    obtain ⟨hx, -, s₁, s₂, s₃, s₄, s₅, -, -, s₈, s₉, -⟩ := h.cls
    exact ⟨⟨s₁, s₂, s₃, s₄, h.key, fun k hk => free_mem k hk, s₉⟩, s₅, s₈.symm,
      kind_ok hL hR hFo hx, forced hL hR hF hx h.cls.2.1 h.cls.2.2 h.stacked⟩
  · obtain ⟨b, hb, y, x, r, L, h, rfl⟩ := get z hz
    obtain ⟨b', hb', y', x', r', L', h', rfl⟩ := get z' hz'
    obtain rfl : b = b' := inj hb hb' e
    exact congrArg System.pinned (Option.some.inj (h.system.symm.trans h'.system))
  · obtain ⟨b, hb, y, x, r, L, h, rfl⟩ := get z hz
    obtain ⟨b', hb', y', x', r', L', h', rfl⟩ := get z' hz'
    exact congrArg kind (apart_all h.cls.1 h'.cls.1 (before_call h.cls.1 a) (before_call h'.cls.1 a'))
  · obtain ⟨y, x, r, L, h⟩ := has_of name hP hb
    exact ⟨_, h.system, List.mem_filterMap.2 ⟨b, hb, h.system⟩, h.recording⟩

end Aggregate.Iop.Mod.Fidelity.End
