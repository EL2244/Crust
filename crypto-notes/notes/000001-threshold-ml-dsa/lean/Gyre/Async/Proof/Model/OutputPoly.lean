import Gyre.Async.Proof.Model.OpeningPoly
import Gyre.Async.Proof.Model.OutputRead

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Output

open Gyre.Async.Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

variable (c : Ctx K A P) {f : ℕ} {X : ℕ → Wire → A}

theorem isPoly_ev {ι : Type} (φ : Form K A ι) {Y : ℕ → ι → A} (h : IsPoly K f Y) : IsPoly K f (fun i => φ.ev (Y i)) :=
  (h.map φ.lin).add (isPoly_const _ _)

theorem isPoly_onFirst (h : IsPoly K f X) : IsPoly K f (fun i => onFirst (X i)) := by
  refine isPoly_pi fun w => ?_
  cases w with
  | a b r g => exact isPoly_ite _ (isPoly_apply h _) (isPoly_zero _)
  | key k => exact isPoly_apply h _
  | pk k ps => exact isPoly_ite _ (isPoly_apply h _) (isPoly_zero _)

theorem isPoly_keys (h : IsPoly K f X) : IsPoly K f (fun i => fun k => X i (.key k)) :=
  isPoly_pi fun _ => isPoly_apply h _

variable (s : Sid P A) (η : Shape) (vals : List (Step × List A))

theorem isPoly_shareWires (F : Faults) (h : IsPoly K f X) : IsPoly K f (fun i => c.shareWires F s η (X i)) := by
  unfold Ctx.shareWires
  split_ifs
  · exact isPoly_pi fun w => isPoly_ite _ (isPoly_zero _) (isPoly_apply h w)
  · exact h

theorem isPoly_newVal (h : IsPoly K f X) (k : ℕ) : IsPoly K f (fun i => c.newVal s η vals (X i) k) :=
  isPoly_ite _ (isPoly_ev _ (isPoly_onFirst h)) (isPoly_apply h _)

theorem isPoly_newChunk_pt (h : IsPoly K f X) (k j : ℕ) :
    IsPoly K f (fun i => (c.newChunk s η vals (X i) k j).1) ∧
      IsPoly K f (fun i => (c.newChunk s η vals (X i) k j).2) :=
  ⟨(isPoly_newVal c s η vals h k).add (isPoly_list_sum _ _ fun _ _ => isPoly_mulLeft _ (isPoly_apply h _)),
    isPoly_ev _ (isPoly_onFirst h)⟩

theorem polyList_newShare (h : IsPoly K f X) (j : ℕ) : PolyList K f (fun i => flat (c.newShare s η vals (X i) j)) := by
  simp only [flat, Ctx.newShare, List.flatMap_map]
  exact polyList_flatMap _ fun k _ =>
    polyList_pair (isPoly_newChunk_pt c s η vals h k j).1 (isPoly_newChunk_pt c s η vals h k j).2

theorem polyList_newComs (h : IsPoly K f X) (j : ℕ) :
    PolyList K f (fun i => flat ((c.newShare s η vals (X i) j).map c.com)) := by
  simp only [flat, Ctx.newShare, List.flatMap_map, Ctx.com]
  exact polyList_flatMap _ fun k _ => polyList_pair ((isPoly_newChunk_pt c s η vals h k j).2.map c.b1)
    (((isPoly_newChunk_pt c s η vals h k j).2.map c.b2).add (isPoly_newChunk_pt c s η vals h k j).1)

theorem polyList_reshareVals (F : Faults) (pub : Pub P A) (st : Step) (h : IsPoly K f X) :
    PolyList K f (fun i => c.reshareVals F s η pub st (X i)) := by
  cases st
  case coms =>
    simp only [Ctx.reshareVals, Ctx.comsVals]
    have h' := isPoly_shareWires c s η F h
    refine polyList_append (polyList_append (polyList_flatMap _ fun j _ => polyList_newComs c s η _ h' j)
      (polyList_flatMap _ fun j _ => polyList_newShare c s η _ h' j)) ?_
    split_ifs
    · exact polyList_ofMap _ fun k _ => isPoly_newVal c s η _ h k
    · exact polyList_nil f
  case rho => exact polyList_ofMap _ fun φ _ => isPoly_ev φ (isPoly_keys h)
  case pub => exact polyList_ofMap _ fun φ _ => isPoly_ev φ (isPoly_keys h)
  all_goals exact polyList_nil f

theorem reshareVals_length (F : Faults) (pub : Pub P A) (st : Step) (x y : Wire → A) :
    (c.reshareVals F s η pub st x).length = (c.reshareVals F s η pub st y).length := by
  cases st
  case coms =>
    simp only [Ctx.reshareVals, Ctx.comsVals, List.length_append, List.length_flatMap, flat_length, List.length_map,
      newShare_length]
    split_ifs <;> simp
  all_goals simp [Ctx.reshareVals, Ctx.omegaOn, Ctx.teeOn]

theorem pairsAt_newShare (x : Wire → A) (j : ℕ) :
    pairsAt (flat (c.newShare s η vals x j)) 0 s.chunks' = c.newShare s η vals x j := by
  simpa only [newShare_length] using pairsAt_flat (c.newShare s η vals x j)

end Output

end Gyre.Async
