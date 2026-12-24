import Freshet.Dealing.Proof.LazyViews.Procs
/-! # Draws of lots and writes of the own tables

A lot that the lazy game has not drawn is a fresh uniform value, since its oracle point is unread. Drawing it on both
sides, with equal openings and, but at a target, equal bits, keeps the relation. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m : Marks G} {σ : Joint G} {κ : Fin G.U} {i : Party G} {b : Lot G}

/-- The state with a lot recorded. -/
def setLot (κ : Fin G.U) (i : Party G) (b : Lot G) (y : G.Bits × Op) (st : LState G) : LState G :=
  { st with lots := update st.lots κ (update (st.lots κ) i (update (st.lots κ i) b (some y))) }
/-- The state with a value written in the own table. -/
def writeOwn (z : Point G) (v : z.Ans) (st : LState G) : LState G :=
  { st with own := update st.own z (some v), clash := st.clash || (st.own z).isSome }
theorem lWrite_eq (z : Point G) (v : z.Ans) : lWrite z v = modify (writeOwn z v) := rfl
theorem ownWrite_eq (z : Point G) (v : z.Ans) : ownWrite z v = modifyL (writeOwn z v) := rfl
/-- The commitment that a drawn lot gets: the digest sent, and the body less the content. -/
def sealedAs (A : Mat) (snt : Sent G) (b : Lot G) (bits : G.Bits) : Dig × RangeKeys.Cover G.toSetting :=
  (snt.cm b, snt.bodies b - RangeKeys.content (G := G.toSetting) A b (G.shape b bits))

theorem setLot_self (y : G.Bits × Op) (st : LState G) : (setLot κ i b y st).lots κ i b = some y := by simp [setLot]
theorem setLot_ne {κ' : Fin G.U} {i' : Party G} {b' : Lot G} (h : (κ', i', b') ≠ (κ, i, b)) (y : G.Bits × Op)
    (st : LState G) : (setLot κ i b y st).lots κ' i' b' = st.lots κ' i' b' := by
  by_cases h1 : κ' = κ
  · subst h1
    by_cases h2 : i' = i
    · subst h2
      have h3 : b' ≠ b := fun e => h (by rw [e])
      simp [setLot, update_of_ne h3]
    · simp [setLot, update_of_ne h2]
  · simp [setLot, update_of_ne h1]
theorem writeOwn_self (z : Point G) (v : z.Ans) (st : LState G) : (writeOwn z v st).own z = some v := by
  simp only [writeOwn, update_self]
theorem writeOwn_ne {z z' : Point G} (h : z' ≠ z) (v : z.Ans) (st : LState G) : (writeOwn z v st).own z' = st.own z' := by
  simp only [writeOwn, update_of_ne h]
/-- A hidden value is read at its oracle point. -/
theorem runL_hid {L : LState G} (TL : TabL G) (j : HidIdx G) (hp : L.pre j = none) :
    runL (hid j) L TL = (lawWith roL (hidRead j) TL).map fun r => ((r.1, L), r.2) := by
  have e : (hid j).run L = (·, L) <$> hidRead j := by
    show (match L.pre j with | some v => pure (v, L) | none => (·, L) <$> hidRead j) = _
    rw [hp]
  unfold runL; rw [e, lawWith_map]
/-- A read at an unread point. -/
theorem lawWith_read_new {TL : TabL G} {z : Point G} (h : TL z = none) :
    lawWith roL (read z) TL = (Point.law z).map fun v => (v, update TL z (some v)) := by
  unfold read; rw [lawWith_call]; exact ro_none _ h
theorem runL_hid_lot {L : LState G} {TL : TabL G} (hF : Fresh L TL) (hl : L.lots κ i b = none) :
    runL (hid (.lot κ i b)) L TL = (unif (G.Bits × Op)).map fun y => ((y, L), update TL (.draw (κ, i, b) 0) (some y)) := by
  rw [runL_hid _ _ (hF.pre _)]
  show (lawWith roL (read (.draw (κ, i, b) 0)) TL).map _ = _
  rw [lawWith_read_new (hF.lot κ i b hl), PMF.map_comp]; rfl

theorem runL_ensureLot_new {L : LState G} {TL : TabL G} (hF : Fresh L TL) {snt : Sent G} (hs : L.sent κ i = some snt)
    (hl : L.lots κ i b = none) (A : Mat) : runL (ensureLot κ A i b) L TL = (unif (G.Bits × Op)).map fun y =>
      (((), writeOwn (.commit (κ, i, b) y.2) (sealedAs A snt b y.1) (setLot κ i b y L)),
        update TL (.draw (κ, i, b) 0) (some y)) := by
  unfold ensureLot
  rw [runL_get_bind]
  simp only [hs, hl]
  rw [runL_bind, runL_hid_lot hF hl, PMF.bind_map]; rfl
theorem runL_ensureLot_old {L : LState G} (TL : TabL G) (h : L.sent κ i = none ∨ L.lots κ i b ≠ none) (A : Mat) :
    runL (ensureLot κ A i b) L TL = PMF.pure (((), L), TL) := by
  unfold ensureLot
  rw [runL_get_bind]
  rcases h1 : L.sent κ i with _ | snt
  · rfl
  · rcases h2 : L.lots κ i b with _ | y
    · rcases h with h | h
      · rw [h1] at h; exact absurd h (by simp)
      · exact absurd h2 h
    · rfl
theorem runR_ensureLotV_new {R : Sim G} (w : World G) {snt : Sent G} (hs : R.l.sent κ i = some snt)
    (hl : R.l.lots κ i b = none) (A : Mat) : runR a (ensureLotV κ A i b) R w = (unif (G.Bits × Op)).map fun y =>
      (((), { R with l := writeOwn (.commit (κ, i, b) y.2) (sealedAs A snt b y.1) (setLot κ i b y R.l) }), w) := by
  unfold ensureLotV
  rw [runR_getL_bind]
  simp only [hs, hl]
  rw [runR_bind]
  show (runR a (draw (unif (G.Bits × Op))) R w).bind _ = _
  rw [runR_draw, PMF.bind_map]; rfl
theorem runR_ensureLotV_old {R : Sim G} (w : World G) (h : R.l.sent κ i = none ∨ R.l.lots κ i b ≠ none) (A : Mat) :
    runR a (ensureLotV κ A i b) R w = PMF.pure (((), R), w) := by
  unfold ensureLotV
  rw [runR_getL_bind]
  rcases h1 : R.l.sent κ i with _ | snt
  · rfl
  · rcases h2 : R.l.lots κ i b with _ | y
    · rcases h with h | h
      · rw [h1] at h; exact absurd h (by simp)
      · exact absurd h2 h
    · rfl
theorem runR_markTarget (R : Sim G) (w : World G) (e : Party G × Lot G) : runR a (markTarget κ e) R w =
    (unif (G.Bits × Op)).map fun y => ((y.2, { R with l := setLot κ e.1 e.2 y R.l }), w) := by
  unfold markTarget
  rw [runR_bind]
  show (runR a (draw (unif (G.Bits × Op))) R w).bind _ = _
  rw [runR_draw, PMF.bind_map]; rfl

/-- **A change of lots, seeds, masters and tables** that keeps the processes, the rows, the views game's state, the drawn
lots and the commitments of drawn and of corrupt lots. -/
theorem Link.frame {σ' : Joint G} {ex : Point G → Prop} (h : Link κ m σ) (tabs : Tabs ex σ') (fresh : Fresh σ'.L σ'.TL)
    (draws : Draws σ') (sL : σ'.L.s = σ.L.s) (sR : σ'.R.l.s = σ.R.l.s) (VS : σ'.VS = σ.VS) (sent : σ'.L.sent = σ.L.sent)
    (rowsL : σ'.L.rows = σ.L.rows) (rowsR : σ'.R.l.rows = σ.R.l.rows) (cK : σ'.R.coinsK = σ.R.coinsK)
    (cN : σ'.R.coinsN = σ.R.coinsN) (tb : σ'.R.tabled = σ.R.tabled) (late : σ'.L.lateHit = σ.L.lateHit)
    (grow : ∀ i b y, σ.L.lots κ i b = some y → σ'.L.lots κ i b = some y)
    (own : ∀ i b op, (i ∈ G.C ∨ σ.L.lots κ i b ≠ none) →
      σ'.L.own (.commit (κ, i, b) op) = σ.L.own (.commit (κ, i, b) op))
    (kf : ∀ k, m.kf k → ∀ i b, σ'.L.lots κ i b ≠ none → ∃ d, heldDeal σ.L.s κ = some d ∧ b ≠ d.key i k)
    (lf : m.lf → ∀ i b, σ'.L.lots κ i b ≠ none → ∃ d, heldDeal σ.L.s κ = some d ∧ ∀ n < G.ny, b ≠ d.kept i n)
    (others : ∀ τ, τ ≠ κ → Away τ σ σ' := by intro τ e; (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)) :
    Link κ { m with ex := ex } σ' := by
  have grow' : ∀ i b, σ.L.lots κ i b ≠ none → σ'.L.lots κ i b ≠ none := fun i b e => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 e
    rw [grow i b y hy]; simp
  have drawn : ∀ π w, Drawn σ κ π w → Drawn σ' κ π w := fun π w e j hj => grow' _ _ (e j hj)
  refine ⟨tabs, fresh, draws, by rw [sL, sR]; exact h.same, fun τ e => (h.others τ e).away (others τ e), ?_, ?_, fun k e => ?_,
    fun k e => ?_, fun v e => ?_, fun v e => ?_, fun k e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := h.inv
    rw [← sL] at i1 i2 i3 i4 i5 i6; rw [← sent] at i1 i2
    exact ⟨i1, i2, i3, i4, i5, i6⟩
  · obtain ⟨i1, i2, i3, i4, i5⟩ := h.votes
    rw [← sL] at i1 i2 i3 i4 i5; rw [← VS] at i1 i2 i3 i4; rw [← tb] at i5
    exact ⟨i1, i2, i3, i4, i5⟩
  · obtain ⟨π, i0, y, key, e1, e2, e3, e4, e5, e6, e7, e8, pads, e9, e10⟩ := h.kd k e
    refine ⟨π, i0, y, key, sL ▸ e1, e2, grow _ _ _ e3, VS ▸ e4, e5, e6, cK ▸ e7, drawn _ _ e8, pads, e9, fun j => ?_⟩
    have settled : (π.place (.inl k) j).1 ∈ G.C ∨ σ.L.lots κ (π.place (.inl k) j).1 (π.place (.inl k) j).2 ≠ none := by
      by_cases hc : (π.place (.inl k) j).1 ∈ G.C
      · exact .inl hc
      · exact .inr (e8 j hc)
    rcases e10 j with ⟨op, e⟩ | e | ⟨hc, e⟩
    · exact .inl ⟨op, (own _ _ op settled).trans e⟩
    · exact .inr (.inl (late.trans e))
    · exact .inr (.inr ⟨hc, fun op pad' e' => e op pad' ((own _ _ op settled).symm.trans e')⟩)
  · exact ⟨VS ▸ (h.kf k e).1, sL ▸ kf k e⟩
  · obtain ⟨π, nn, e1, e2, e3, e4⟩ := h.nd v e
    refine ⟨π, nn, sL ▸ e1, VS ▸ e2, cN ▸ e3, fun hv => ?_⟩
    obtain ⟨i0, y, f1, f2, f3⟩ := e4 hv
    exact ⟨i0, y, f1, grow _ _ _ f2, f3⟩
  · obtain ⟨π, e1, e2⟩ := h.pd v e
    exact ⟨π, sL ▸ e1, fun hv => drawn _ _ (e2 hv)⟩
  · intro n; rw [VS]; exact h.tf k e n
  · unfold KeptFree; rw [sL]; exact lf e
  · obtain ⟨d, φ, ρ, w1, w2, w3, w4, w5, w6⟩ := h.sd e
    rw [← sL] at w1 w4 w5 w6; rw [← VS] at w2; rw [← rowsL, ← rowsR] at w3; rw [← sR] at w5 w6
    exact ⟨d, φ, ρ, w1, w2, w3, w4, w5, w6⟩
  · obtain ⟨w1, w2, w3, w4⟩ := h.sf e
    rw [← sL] at w3 w4; rw [← VS] at w1; rw [← rowsL] at w2
    exact ⟨w1, w2, w3, w4⟩
theorem not_rest_of_own {z : Point G} (h : z.Own) : ¬ Rest z := by
  cases z <;> simp_all [Point.Own, Rest]

/-- The marks with one more point at which the own tables may differ. -/
def Marks.except (m : Marks G) (z : Point G) : Marks G := { m with ex := fun z' => m.ex z' ∨ z' = z }
/-- **A lot drawn on both sides**, with the lazy game's write of its commitment and before the reduction's. -/
theorem Link.drawLot (hG : G.Valid) (h : Link κ m σ) (hi : i ∉ G.C) (hl : σ.L.lots κ i b = none) (y y' : G.Bits × Op)
    (hy : y'.2 = y.2) (ht : y' = y ∨ Target σ.L.s κ (i, b))
    (hkf : ∀ k, m.kf k → ∃ d, heldDeal σ.L.s κ = some d ∧ b ≠ d.key i k)
    (hlf : m.lf → ∃ d, heldDeal σ.L.s κ = some d ∧ ∀ n < G.ny, b ≠ d.kept i n)
    (v : Dig × RangeKeys.Cover G.toSetting) :
    Link κ (m.except (.commit (κ, i, b) y.2))
      { σ with L := writeOwn (.commit (κ, i, b) y.2) v (setLot κ i b y σ.L), TL := update σ.TL (.draw (κ, i, b) 0) (some y),
               R := { σ.R with l := setLot κ i b y' σ.R.l } } := by
  have grow : ∀ i' b' y0, σ.L.lots κ i' b' = some y0 → (setLot κ i b y σ.L).lots κ i' b' = some y0 := by
    intro i' b' y0 e
    rw [setLot_ne (fun e' => by cases e'; rw [hl] at e; cases e)]; exact e
  refine h.frame ⟨fun x => ?_, fun z => ?_, fun z hz e => ?_, fun z hz => ?_⟩
    ⟨h.fresh.pre, fun κ' i' b' e => ?_, fun κ' i' b' e => ?_, fun κ' i' hΛ e => ?_, fun κ' i' e => ?_⟩
    ⟨h.draws.sent, h.draws.seeds, h.draws.masters, fun κ' i' b' => ?_, fun κ' i' b' e => ?_, h.draws.rows,
      h.draws.pre⟩
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl grow (fun i' b' op e => ?_) (fun k e i' b' e' => ?_) (fun e i' b' e' => ?_)
    (fun τ e => by
      (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)
      exact writeOwn_ne (z := .commit (κ, i, b) y.2) (fun c => e (by cases c; rfl)) v (setLot κ i b y σ.L))
  · exact (update_of_ne (by simp) _ _).trans (h.tabs.h x)
  · exact (update_of_ne (by simp) _ _).trans (h.tabs.g z)
  · have e1 : z ≠ .commit (κ, i, b) y.2 := fun e' => e (.inr e')
    exact (update_of_ne e1 _ _).trans (h.tabs.own z hz fun e' => e (.inl e'))
  · exact (update_of_ne (fun e => by subst e; exact hz) _ _).trans (h.tabs.rest z hz)
  · by_cases e1 : (κ', i', b') = (κ, i, b)
    · cases e1; exact absurd ((setLot_self y σ.L).symm.trans e) (by simp)
    · exact (update_of_ne (by simpa using e1) _ _).trans (h.fresh.lot _ _ _ ((setLot_ne e1 y σ.L).symm.trans e))
  · exact (update_of_ne (by simp) _ _).trans (h.fresh.seed _ _ _ e)
  · exact (update_of_ne (by simp) _ _).trans (h.fresh.master _ _ hΛ e)
  · exact (update_of_ne (by simp) _ _).trans (h.fresh.rows _ _ e)
  · show ((setLot κ i b y σ.L).lots κ' i' b').map _ = ((setLot κ i b y' σ.R.l).lots κ' i' b').map _
    by_cases e1 : (κ', i', b') = (κ, i, b)
    · cases e1; simp [setLot_self, hy]
    · rw [setLot_ne e1, setLot_ne e1]; exact h.draws.lotOp _ _ _
  · show (setLot κ i b y σ.L).lots κ' i' b' = (setLot κ i b y' σ.R.l).lots κ' i' b'
    by_cases e1 : (κ', i', b') = (κ, i, b)
    · cases e1
      rcases ht with ht | ht
      · rw [setLot_self, setLot_self, ht]
      · exact absurd ht e
    · rw [setLot_ne e1, setLot_ne e1]; exact h.draws.lotEq _ _ _ e
  · refine writeOwn_ne (z := .commit (κ, i, b) y.2) (fun e' => ?_) v (setLot κ i b y σ.L)
    cases e'
    rcases e with e | e
    · exact hi e
    · exact e hl
  · by_cases e1 : (κ, i', b') = (κ, i, b)
    · cases e1; exact hkf k e
    · exact (h.kf k e).2 i' b' fun e2 => e' ((setLot_ne e1 y σ.L).trans e2)
  · by_cases e1 : (κ, i', b') = (κ, i, b)
    · cases e1; exact hlf e
    · exact h.lf e i' b' fun e2 => e' ((setLot_ne e1 y σ.L).trans e2)
/-- The reduction writes the value that the lazy game's table holds. -/
theorem Link.writeR {z : Point G} (h : Link κ (m.except z) σ) (hz : z.Own) {v : z.Ans} (hv : σ.L.own z = some v) :
    Link κ m { σ with R := { σ.R with l := writeOwn z v σ.R.l } } := by
  refine h.frame (ex := m.ex) ⟨h.tabs.h, h.tabs.g, fun z' hz' e => ?_, fun z' hz' => ?_⟩ h.fresh
    ⟨h.draws.sent, h.draws.seeds, h.draws.masters, h.draws.lotOp, h.draws.lotEq, h.draws.rows, h.draws.pre⟩
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ e => e) (fun _ _ _ _ => rfl)
    (fun k e => (h.kf k e).2) h.lf
  · show σ.L.own z' = update σ.R.l.own z (some v) z'
    by_cases e1 : z' = z
    · subst e1; rw [update_self, hv]
    · rw [update_of_ne e1]; exact h.tabs.own z' hz' fun e' => e'.elim e e1
  · show σ.TL z' = update σ.R.l.own z (some v) z'
    rw [update_of_ne (fun e : z' = z => not_rest_of_own hz (e ▸ hz'))]; exact h.tabs.rest z' hz'
/-- Both sides write one value at a point of `G_draw` or `G(master, a)`. -/
theorem Link.writeBoth (h : Link κ m σ) {z : Point G} (hz : z.Own) (hc : ∀ e op, z ≠ .commit e op) (v : z.Ans) :
    Link κ m { σ with L := writeOwn z v σ.L, R := { σ.R with l := writeOwn z v σ.R.l } } := by
  refine h.frame (ex := m.ex) ⟨h.tabs.h, h.tabs.g, fun z' hz' e => ?_, fun z' hz' => ?_⟩
    ⟨h.fresh.pre, h.fresh.lot, h.fresh.seed, h.fresh.master, h.fresh.rows⟩
    ⟨h.draws.sent, h.draws.seeds, h.draws.masters, h.draws.lotOp, h.draws.lotEq, h.draws.rows, h.draws.pre⟩
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ _ e => e) (fun _ _ _ _ => update_of_ne (hc _ _).symm _ _)
    (fun k e => (h.kf k e).2) h.lf (fun τ e => by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip); exact update_of_ne (hc _ _).symm _ _)
  · show update σ.L.own z (some v) z' = update σ.R.l.own z (some v) z'
    by_cases e1 : z' = z
    · subst e1; rw [update_self, update_self]
    · rw [update_of_ne e1, update_of_ne e1]; exact h.tabs.own z' hz' e
  · show σ.TL z' = update σ.R.l.own z (some v) z'
    rw [update_of_ne (fun e : z' = z => not_rest_of_own hz (e ▸ hz'))]; exact h.tabs.rest z' hz'

/-- What the draw of lot `b` of dealer `i` changes: that lot, the own tables at its label, the flags of clashes and the
lot's oracle point. -/
structure LotStep (κ : Fin G.U) (i : Party G) (b : Lot G) (σ σ' : Joint G) : Prop where
  L : σ'.L = { σ.L with own := σ'.L.own, lots := σ'.L.lots, clash := σ'.L.clash }
  R : σ'.R = { σ.R with l := { σ.R.l with own := σ'.R.l.own, lots := σ'.R.l.lots, clash := σ'.R.l.clash } }
  VS : σ'.VS = σ.VS
  TV : σ'.TV = σ.TV
  other : ∀ κ' i' b', (κ', i', b') ≠ (κ, i, b) → σ'.L.lots κ' i' b' = σ.L.lots κ' i' b'
  old : σ.L.lots κ i b ≠ none → σ' = σ
  drawn : σ.L.sent κ i ≠ none → σ'.L.lots κ i b ≠ none
  entry : σ.L.lots κ i b = none → ∀ snt y, σ.L.sent κ i = some snt → σ'.L.lots κ i b = some y →
    ∃ pad, σ'.L.own (.commit (κ, i, b) y.2) = some (snt.cm b, pad)
  ownL : ∀ z, (∀ op, z ≠ .commit (κ, i, b) op) → σ'.L.own z = σ.L.own z
  ownR : ∀ z, (∀ op, z ≠ .commit (κ, i, b) op) → σ'.R.l.own z = σ.R.l.own z
theorem LotStep.kept {σ' : Joint G} (h : LotStep κ i b σ σ') : Kept σ σ' :=
  ⟨by rw [h.L], fun _ _ e => by rw [h.R]; exact e, fun _ e => by rw [h.R]; exact e, fun _ e => by rw [h.R]; exact e⟩
/-- **The draw of a lot on both sides.** -/
theorem both_ensureLot (hG : G.Valid) (h : Link κ m σ) (hi : i ∉ G.C)
    (hkf : ∀ k, m.kf k → ∃ d, heldDeal σ.L.s κ = some d ∧ b ≠ d.key i k)
    (hlf : m.lf → ∃ d, heldDeal σ.L.s κ = some d ∧ ∀ n < G.ny, b ≠ d.kept i n) :
    Both a σ (ensureLot κ a.2 i b) (ensureLotV κ a.2 i b) fun _ _ σ' => Link κ m σ' ∧ LotStep κ i b σ σ' := by
  have lotsR : σ.R.l.lots κ i b = none ↔ σ.L.lots κ i b = none := by
    have := h.draws.lotOp κ i b
    constructor <;> intro e <;> rw [e] at this <;> simpa using this
  by_cases hn : σ.L.sent κ i = none ∨ σ.L.lots κ i b ≠ none
  · have hn' : σ.R.l.sent κ i = none ∨ σ.R.l.lots κ i b ≠ none :=
      hn.imp (fun e => h.draws.sent ▸ e) fun e e' => e (lotsR.1 e')
    unfold Both
    rw [runL_ensureLot_old _ hn, runR_ensureLotV_old _ hn']
    refine Cpl.pure ⟨h, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun e => hn.resolve_left e,
      fun e snt y e1 e2 => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [show σ.L.lots κ i b = some y from e2] at e; cases e
  · push Not at hn
    obtain ⟨h1, hl⟩ := hn
    obtain ⟨snt, hs⟩ := Option.ne_none_iff_exists'.1 h1
    unfold Both
    rw [runL_ensureLot_new h.fresh hs hl, runR_ensureLotV_new _ (h.draws.sent ▸ hs) (lotsR.2 hl)]
    refine Cpl.map (Cpl.mono (Coupled.refl _) fun y y' e => ?_)
    subst e
    refine ⟨(h.drawLot hG hi hl y y rfl (.inl rfl) hkf hlf (sealedAs a.2 snt b y.1)).writeR trivial (writeOwn_self ..),
      rfl, rfl, rfl, rfl, fun κ' i' b' e => setLot_ne e y σ.L, fun e => absurd hl e, fun _ => ?_,
      fun _ snt' y' e1 e2 => ?_, fun z hz => update_of_ne (hz _) _ _, fun z hz => update_of_ne (hz _) _ _⟩
    · show (setLot κ i b y σ.L).lots κ i b ≠ none
      rw [setLot_self]; simp
    · obtain rfl : snt = snt' := Option.some.inj (hs.symm.trans e1)
      obtain rfl : y = y' := Option.some.inj ((setLot_self y σ.L).symm.trans e2)
      exact ⟨_, writeOwn_self (.commit (κ, i, b) y.2) (sealedAs a.2 snt b y.1) (setLot κ i b y σ.L)⟩
end Freshet.Dealing.LazyViews
