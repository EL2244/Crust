import Gyre.Async.Proof.Model.OutputPoly
import Gyre.Async.Statement.Model.Knowledge
open Gyre.Async.Output

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem wires_isPoly (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A)
    {pt : ℕ → ℕ → Header P A → Val → A} (hP : ∀ i H v, IsPoly K s.f (fun x => pt x i H v)) :
    IsPoly K s.f (fun x => c.wires F s pub (pt x)) :=
  isPoly_pi fun w => Values.wire_isPoly c s _ _ hP w

theorem stepVals_polyList (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step)
    (hm : c.modeOn F s pub st ≠ .mul)
    {pt : ℕ → ℕ → Header P A → Val → A} (hP : ∀ i H v, IsPoly K s.f (fun x => pt x i H v)) :
    PolyList K s.f (fun x => c.stepVals F s pub st (pt x)) := by
  have hW := wires_isPoly c F s pub hP
  cases st
  case pre k =>
    have hm' : ¬ c.circ.mode s (c.shapeOn F s pub) k = .mul := hm
    simp only [Ctx.stepVals, Ctx.preVals, if_neg hm']
    exact polyList_ofMap _ fun φ _ => Output.isPoly_ev φ (Output.isPoly_onFirst hW)
  case give => exact polyList_nil s.f
  case coms => exact polyList_reshareVals c s (c.shapeOn F s pub) F pub .coms hW
  case rho => exact polyList_reshareVals c s (c.shapeOn F s pub) F pub .rho hW
  case pub => exact polyList_reshareVals c s (c.shapeOn F s pub) F pub .pub hW
  all_goals exact polyList_ofMap _ fun φ _ => Output.isPoly_ev φ hW

theorem pre_of_mul {c : Ctx K A P} {s : Sid P A} {η : Shape} {st : Step} (h : c.mode s η st = .mul) :
    ∃ k, st = .pre k := by
  cases st
  case pre k => exact ⟨k, rfl⟩
  all_goals cases h

theorem stepVals_polyList_two (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step)
    {pt : ℕ → ℕ → Header P A → Val → A} (hP : ∀ i H v, IsPoly K s.f (fun x => pt x i H v)) :
    PolyList K (s.f + s.f) (fun x => c.stepVals F s pub st (pt x)) := by
  by_cases hm : c.modeOn F s pub st = .mul
  · obtain ⟨k, rfl⟩ := pre_of_mul hm
    have hW := Output.isPoly_onFirst (wires_isPoly c F s pub hP)
    have hm' : c.circ.mode s (c.shapeOn F s pub) k = .mul := hm
    simp only [Ctx.stepVals, Ctx.preVals, if_pos hm']
    exact polyList_ofMap _ fun p _ => (isPoly_mul (Output.isPoly_ev p.1 hW) (Output.isPoly_ev p.2.1 hW)).sub
      ((Output.isPoly_ev p.2.2 hW).mono (Nat.le_add_right _ _))
  · exact polyList_mono (stepVals_polyList c F s pub st hm hP) (Nat.le_add_right _ _)

theorem stepVals_length (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step)
    (pt pt' : ℕ → Header P A → Val → A) :
    (c.stepVals F s pub st pt).length = (c.stepVals F s pub st pt').length := by
  cases st
  case pre k =>
    simp only [Ctx.stepVals, Ctx.preVals]
    split_ifs <;> simp
  case coms =>
    exact reshareVals_length c s (c.shapeOn F s pub) F pub .coms (c.wires F s pub pt) (c.wires F s pub pt')
  case rho =>
    exact reshareVals_length c s (c.shapeOn F s pub) F pub .rho (c.wires F s pub pt) (c.wires F s pub pt')
  case pub =>
    exact reshareVals_length c s (c.shapeOn F s pub) F pub .pub (c.wires F s pub pt) (c.wires F s pub pt')
  all_goals simp [Ctx.stepVals]

theorem truePt_isPoly (c : Ctx K A P) (s : Sid P A) (i : ℕ) (H : Header P A) (v : Val) :
    IsPoly K s.f (fun x => c.truePt s x i H v) :=
  (interp_isPoly c.I _ _).mono (by simp only [List.length_take]; omega)

theorem trueVec_polyList (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step)
    (hm : c.modeOn F s pub st ≠ .mul) (k : ℕ) :
    PolyList K s.f (fun h => kingVec s.f (c.stepVals F s pub st (c.truePt s h)) k) :=
  polyList_kingVec (stepVals_polyList c F s pub st hm fun i H v => truePt_isPoly c s i H v) k

theorem ends_polyList (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (run j : ℕ)
    (pf : Proof P A) : PolyList K s.f (fun h => c.endsOn F s pub st run j pf (c.truePt s h)) := by
  have hW := wires_isPoly c F s pub fun i H v => truePt_isPoly c s i H v
  unfold Ctx.endsOn
  split_ifs
  all_goals exact polyList_ofMap _ fun _ _ => Output.isPoly_ev _ hW

theorem weighted_eq (w : ℕ → A) (xs : List A) :
    weighted w xs = ((List.range xs.length).map fun i => w i * xs.getD i 0).sum := by
  unfold weighted
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < xs.length := by simpa using h1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem positionSum_zero (f : ℕ) (z : ℕ → A) : ((List.range' 1 f).map fun i => ((0 : ℕ) : A) ^ i * z i).sum = 0 := by
  rw [List.map_congr_left (g := fun _ => (0 : A)) fun i hi => by
    rw [Nat.cast_zero, zero_pow (by have := (List.mem_range'_1.1 hi).1; omega), zero_mul]]
  simp

theorem positionSum_isPoly {f : ℕ} {z : ℕ → ℕ → A} (h : ∀ i, IsPoly K f (fun j => z j i)) :
    IsPoly K (f + f) (fun j : ℕ => ((List.range' 1 f).map fun i => (j : A) ^ i * z j i).sum) := by
  refine isPoly_list_sum _ (fun i (j : ℕ) => (j : A) ^ i * z j i) fun i hi => (isPoly_positionPow_mul (h i) i).mono ?_
  have := (List.mem_range'_1.1 hi).2
  omega

theorem chk_isPoly (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (dg : Digest P A) :
    IsPoly K (s.f + s.f) (fun j => c.chkOn F s pub st j dg (c.truePt s j)) := by
  have hP : ∀ i H v, IsPoly K s.f (fun x => c.truePt s x i H v) := fun i H v => truePt_isPoly c s i H v
  have hV := stepVals_polyList_two c F s pub st hP
  have hlen : ∀ j, (c.stepVals F s pub st (c.truePt s j)).length = (c.stepVals F s pub st (c.truePt s 0)).length :=
    fun j => stepVals_length c F s pub st _ _
  simp only [Ctx.chkOn, Ctx.chkPoint, weighted_eq, hlen]
  exact (isPoly_list_sum _ _ fun i _ => isPoly_mulLeft _ (polyList_getD hV i)).add
    (positionSum_isPoly fun i => isPoly_apply (wires_isPoly c F s pub hP) _)

theorem chk_zero (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (dg : Digest P A)
    (pt : ℕ → Header P A → Val → A) :
    c.chkOn F s pub st 0 dg pt = weighted (c.digestW dg) (c.stepVals F s pub st pt) := by
  rw [Ctx.chkOn, Ctx.chkPoint, positionSum_zero, add_zero]

theorem mulCols_eq (c : Ctx K A P) (s : Sid P A) (ys : List Shape) (st : Step) (j : ℕ) (xs : List A) (x : Wire → A) :
    c.mulCols s ys st j xs x = (List.range ((xs.length + s.f) / (s.f + 1))).map fun cc =>
      (List.range (s.f + 1)).map fun g => if g = 0 then xs.getD (cc * (s.f + 1) + g) 0 else
        xs.getD (cc * (s.f + 1) + g) 0 + ((List.range' 1 s.f).map fun i =>
          (j : A) ^ i * x (c.circ.zero s ys st cc g i)).sum := by
  simp only [Ctx.mulCols, colsOf, zipIdx_map_range, List.map_map, Function.comp_def]

theorem mulCols_zero (c : Ctx K A P) (s : Sid P A) (ys : List Shape) (st : Step) (xs : List A) (x : Wire → A) :
    c.mulCols s ys st 0 xs x = colsOf s.f xs := by
  rw [mulCols_eq]
  refine List.map_congr_left fun cc _ => List.map_congr_left fun g _ => ?_
  split_ifs
  · rfl
  · rw [positionSum_zero, add_zero]

theorem mulCols_polyList (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (k : ℕ) :
    PolyList K (s.f + s.f) (fun j => (c.colsOn F s pub st j (c.truePt s j)).map fun col => evalCol col k) := by
  have hP : ∀ i H v, IsPoly K s.f (fun x => c.truePt s x i H v) := fun i H v => truePt_isPoly c s i H v
  have hV := stepVals_polyList_two c F s pub st hP
  have hW := wires_isPoly c F s pub hP
  have hlen : ∀ j, (c.stepVals F s pub st (c.truePt s j)).length = (c.stepVals F s pub st (c.truePt s 0)).length :=
    fun j => stepVals_length c F s pub st _ _
  simp only [Ctx.colsOn, mulCols_eq, hlen, List.map_map, Function.comp_def, evalCol_eq (K := K), List.length_map,
    List.length_range]
  refine polyList_ofMap _ fun cc _ => isPoly_finset_sum _ _ fun g hg => ?_
  simp only [getD_map_range _ _ (Finset.mem_range.1 hg)]
  exact IsPoly.smul _ (isPoly_ite _ (polyList_getD hV _)
    ((polyList_getD hV _).add (positionSum_isPoly fun i => isPoly_apply hW _)))

theorem mulVals_zero (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (k : ℕ)
    (pt : ℕ → Header P A → Val → A) :
    (c.colsOn F s pub st 0 pt).map (fun col => evalCol col k) = kingVec s.f (c.stepVals F s pub st pt) k := by
  rw [Ctx.colsOn, mulCols_zero]
  rfl

theorem mulVals_length (c : Ctx K A P) (F : Faults) (s : Sid P A) (pub : Pub P A) (st : Step) (j j' k : ℕ)
    (pt pt' : ℕ → Header P A → Val → A) :
    (c.mulVals F s pub st j k pt).length = (c.mulVals F s pub st j' k pt').length := by
  simp [Ctx.mulVals, Ctx.vecFor, Ctx.colsOn, mulCols_eq, stepVals_length c F s pub st pt pt']

variable {c : Ctx K A P} {F : Faults} {s : Sid P A} {pub : Pub P A} {pt pt' : ℕ → Header P A → Val → A}

theorem shapeOn_eq (h : pub.deals ≠ []) : c.shapeOn F s pub = c.shape F s 1 pub.deal := by
  obtain ⟨ds, ms, acks, vals⟩ := pub
  cases ds with
  | nil => exact absurd rfl h
  | cons D ds => rfl

theorem shapeOn_first : c.shapeOn F s pub.first = c.shapeOn F s pub := by
  obtain ⟨ds, ms, acks, vals⟩ := pub
  cases ds <;> rfl

theorem deal_first : pub.first.deal = pub.deal := by
  obtain ⟨ds, ms, acks, vals⟩ := pub
  cases ds <;> rfl

theorem stepVals_first (k : ℕ) : c.stepVals F s pub.first (.pre k) pt = c.stepVals F s pub (.pre k) pt := by
  have e : onFirst (c.wires F s pub.first pt) = onFirst (c.wires F s pub pt) := by
    obtain ⟨ds, ms, acks, vals⟩ := pub
    simp only [Ctx.wires, Values.wire_first]
    cases ds <;> rfl
  simp only [Ctx.stepVals, Ctx.preVals, shapeOn_first, e]
  rfl

variable (c F s pub) in
abbrev Agree (pt pt' : ℕ → Header P A → Val → A) : Prop :=
  Values.AgreeOn c s (c.shapes F s pub.deals) (Ctx.countedAll F s pub.deals) pt pt'

theorem wires_congr (h : Agree c F s pub pt pt') : c.wires F s pub pt = c.wires F s pub pt' := Values.wire_congr h

theorem stepVals_congr (h : Agree c F s pub pt pt') (st : Step) :
    c.stepVals F s pub st pt = c.stepVals F s pub st pt' := by
  cases st
  all_goals simp only [Ctx.stepVals, wires_congr h]

theorem giveVals_congr (h : Agree c F s pub pt pt') (j : ℕ) : c.giveVals F s pub j pt = c.giveVals F s pub j pt' := by
  unfold Ctx.giveVals
  rw [wires_congr h]

theorem checkOn_congr (h : Agree c F s pub pt pt') (st : Step) (j : ℕ) (dg : Digest P A) :
    c.checkOn F s pub st j dg pt = c.checkOn F s pub st j dg pt' := by
  unfold Ctx.checkOn Ctx.chkOn
  rw [stepVals_congr h, wires_congr h]

theorem mulVals_congr (h : Agree c F s pub pt pt') (st : Step) (j k : ℕ) :
    c.mulVals F s pub st j k pt = c.mulVals F s pub st j k pt' := by
  unfold Ctx.mulVals Ctx.colsOn Ctx.masksOn
  rw [stepVals_congr h, wires_congr h]

theorem proofOn_congr (h : Agree c F s pub pt pt') (st : Step) (j : ℕ) (salts : List ℕ) :
    c.proofOn F s pub st j pt salts = c.proofOn F s pub st j pt' salts := by
  unfold Ctx.proofOn Ctx.colsOn Ctx.masksOn
  rw [stepVals_congr h, wires_congr h]

theorem endsOn_congr (h : Agree c F s pub pt pt') (st : Step) (run j : ℕ) (pf : Proof P A) :
    c.endsOn F s pub st run j pf pt = c.endsOn F s pub st run j pf pt' := by
  unfold Ctx.endsOn
  rw [wires_congr h]

end Opening

end Gyre.Async
