import Gyre.Async.Proof.Digests.Vals
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename.Calc
open Classical Gyre.Async.Rename.Mv
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A}

theorem circ_eq (R : Rel m c') : c'.circ = m.c.circ := by rw [R.same]; rfl
theorem I_eq (R : Rel m c') : c'.I = m.c.I := by rw [R.same]; rfl
theorem layout_eq (R : Rel m c') : c'.layout = m.c.layout := by rw [R.same]; rfl
theorem digestW_eq (R : Rel m c') (dg : Digest P A) : c'.digestW (onDigest m.leaf dg) = m.c.digestW dg := R.digestW dg

theorem pub_deals (y : Pub P A) : (m.pub y).deals = y.deals.map (onSts m.leaf) := rfl
theorem pub_deal (y : Pub P A) : (m.pub y).deal = onSts m.leaf y.deal := by
  simp only [Pub.deal, pub_deals]
  cases y.deals <;> rfl

theorem myPt_proc (R : Rel m c') (s : Sid P A) (i : ℕ) (H : Header P A) (v : Val) :
    c'.myPt (m.proc x) s i (onHd m.leaf H) v = m.c.myPt x s i H v := by
  simp only [Ctx.myPt, ptsOn_proc, layout_eq R]
  rfl

theorem shapeOn_key (R : Rel m c') (s : Sid P A) (y : Pub P A) : c'.shapeOn .none s (m.pub y) = m.c.shapeOn .none s y := by
  simp only [Ctx.shapeOn, pub_deals, shapes_key R]

theorem modeOn_key (R : Rel m c') (s : Sid P A) (y : Pub P A) (st : Step) :
    c'.modeOn .none s (m.pub y) st = m.c.modeOn .none s y st := by
  simp only [Ctx.modeOn, Ctx.mode, shapeOn_key R, circ_eq R]

theorem dealersOn_key (s : Sid P A) (y : Pub P A) : Ctx.dealersOn .none s (m.pub y) = Ctx.dealersOn .none s y := by
  simp only [Ctx.dealersOn, pub_deal, counted_key, List.map_map]
  rfl

theorem stepVals_myPt (R : Rel m c') (s : Sid P A) (y : Pub P A) (st : Step) :
    c'.stepVals .none s (m.pub y) st (c'.myPt (m.proc x) s) = m.c.stepVals .none s y st (m.c.myPt x s) :=
  stepVals_key R s y st fun i H => funext fun v => myPt_proc R s i H v

theorem listLen_key (R : Rel m c') (s : Sid P A) (y : Pub P A) (st : Step) :
    c'.listLen .none (m.proc x) s (m.pub y) st = m.c.listLen .none x s y st := by
  simp only [Ctx.listLen, stepVals_myPt R]

theorem wires_key (R : Rel m c') (s : Sid P A) (y : Pub P A) {pt pt' : ℕ → Header P A → Val → A}
    (h : ∀ i H, pt' i (onHd m.leaf H) = pt i H) : c'.wires .none s (m.pub y) pt' = m.c.wires .none s y pt :=
  Rename.wires_key R s y h

theorem wires_myPt (R : Rel m c') (s : Sid P A) (y : Pub P A) :
    c'.wires .none s (m.pub y) (c'.myPt (m.proc x) s) = m.c.wires .none s y (m.c.myPt x s) :=
  wires_key R s y fun i H => funext fun v => myPt_proc R s i H v

theorem checkOn_key (R : Rel m c') (s : Sid P A) (y : Pub P A) (st : Step) (j : ℕ) (dg : Digest P A) :
    c'.checkOn .none s (m.pub y) st j (onDigest m.leaf dg) (c'.myPt (m.proc x) s) =
      onProof m.leaf (m.c.checkOn .none s y st j dg (m.c.myPt x s)) := by
  simp only [Ctx.checkOn, Ctx.mkCheck, Ctx.chkOn, Ctx.chkPoint, shapeOn_key R, stepVals_myPt R, wires_myPt R,
    digestW_eq R, circ_eq R, R.chkMasked]
  rfl

theorem endsOn_key (R : Rel m c') (s : Sid P A) (y : Pub P A) (st : Step) (run j : ℕ) (pf : Proof P A) :
    c'.endsOn .none s (m.pub y) st run j (onProof m.leaf pf) (c'.myPt (m.proc x) s) =
      m.c.endsOn .none s y st run j pf (m.c.myPt x s) := by
  simp only [Ctx.endsOn, Ctx.chkEnds, Ctx.endVals, shapeOn_key R, wires_myPt R, R.chkForms, R.mulForms, pub_deals,
    shapes_key R]

theorem colsOn_key (R : Rel m c') (s : Sid P A) (y : Pub P A) (st : Step) (j : ℕ) :
    c'.colsOn .none s (m.pub y) st j (c'.myPt (m.proc x) s) = m.c.colsOn .none s y st j (m.c.myPt x s) := by
  simp only [Ctx.colsOn, Ctx.mulCols, pub_deals, shapes_key R, stepVals_myPt R, wires_myPt R, circ_eq R]

theorem masksOn_key (R : Rel m c') (s : Sid P A) (y : Pub P A) (st : Step) (j : ℕ) :
    c'.masksOn .none s (m.pub y) st j (c'.myPt (m.proc x) s) = m.c.masksOn .none s y st j (m.c.myPt x s) := by
  simp only [Ctx.masksOn, Ctx.mulMasks, pub_deals, shapes_key R, wires_myPt R, circ_eq R]

theorem mkProof_key (R : Rel m c') (s : Sid P A) (ys : List Shape) (y : Pub P A) (st : Step) (j : ℕ) (cols ms w salts) :
    c'.mkProof s ys (m.pub y) st j cols ms w salts = onProof m.leaf (m.c.mkProof s ys y st j cols ms w salts) := by
  simp only [Ctx.mkProof, pub_deals, R.weight, R.mulMasked]
  rfl
end Gyre.Async.Rename.Calc
