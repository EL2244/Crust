import Refine.MoulinMajorityFull.Proof.JoinTakeOrder
import Refine.MoulinMajorityFull.Proof.LinkSend
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (X : Tables)

def takeHeadOut (common : Bytes) (H : Here G) (x : Cut G) (ent : Bytes) (bad : Finset (Party G)) (L : Line) :
    Except Halt (Landing G × Here G) × Line :=
  match x.listed H.l.party with
  | some y => if y.2 = ent then headOut X common H x bad L else (.error .fail, L)
  | none => headOut X common H x bad L

theorem takeHead_ends (common private' : Bytes) (H : Here G) (L : Line) (x : Cut G)
    (hx : cutAt H.bare H.l common private' = some x) (ent : Bytes)
    (hent : ∀ y, x.listed H.l.party = some y → Yields X (H.entry H.l.last y.1) ent)
    (bad : Finset (Party G)) (hbad : Yields X (if H.bare then pure ∅ else H.spoiled x) bad) :
    EndsR X (Here.takeHead common private') H L (takeHeadOut X common H x ent bad L).1
      (takeHeadOut X common H x ent bad L).2 := by
  rw [takeHead_eq]
  unfold lTests
  refine endsR_bind_ok (endsR_get H L) ?_
  simp only [hx]
  have rest : EndsR X ((lift (if H.bare then pure ∅ else H.spoiled x) : Run G (Finset (Party G))) >>= fun bad =>
      headRest common H x bad) H L (headOut X common H x bad L).1 (headOut X common H x bad L).2 :=
    endsR_bind_ok (endsR_lift (hbad L)) (headRest_ends X common H x bad L)
  unfold takeHeadOut
  rcases hl : x.listed H.l.party with _ | y
  · exact rest
  · refine endsR_bind_ok (endsR_lift (hent y hl L)) ?_
    by_cases he : y.2 = ent
    · simp only [he, if_true]
      refine endsR_bind_ok (a := ()) (endsR_lift ?_) rest
      have := endsP_need (X := X) True .fail L
      rwa [if_pos trivial] at this
    · simp only [he, if_false]
      refine endsR_bind_err (endsR_lift_err ?_)
      have := endsP_need (X := X) False .fail L
      rwa [if_neg (fun h => h)] at this

theorem takeHeadOut_pass (common : Bytes) (H : Here G) (x : Cut G) (ent : Bytes) (bad : Finset (Party G)) (L : Line)
    (h : ∀ y, x.listed H.l.party = some y → y.2 = ent) :
    takeHeadOut X common H x ent bad L = headOut X common H x bad L := by
  unfold takeHeadOut
  rcases hl : x.listed H.l.party with _ | y
  · rfl
  · simp only [h y hl, if_true]

theorem takeHeadOut_fail (common : Bytes) (H : Here G) (x : Cut G) (ent : Bytes) (bad : Finset (Party G)) (L : Line)
    (y : MoulinMajority.Field G × Bytes) (hl : x.listed H.l.party = some y) (hne : y.2 ≠ ent) :
    takeHeadOut X common H x ent bad L = (.error .fail, L) := by
  unfold takeHeadOut
  simp only [hl, hne, if_false]

theorem takeHead_cut_none (common private' : Bytes) (H : Here G) (L : Line)
    (hx : cutAt H.bare H.l common private' = none) :
    EndsR X (Here.takeHead common private') H L (.error .fail) L := by
  rw [takeHead_eq]
  unfold lTests
  refine endsR_bind_ok (endsR_get H L) ?_
  simp only [hx]
  exact endsR_lift_err (endsP_halt _ _)
end Refine.MoulinMajorityFull
