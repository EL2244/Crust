import RobustTables.Witness.Controls.Frame

/-! # Controls: showings, points of a response and disputes under fixed oracles -/
noncomputable section
namespace RobustTables.Witness.Controls
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Witness.Controls (oracles drawn fixed_each)
variable {p : Profile} {X : Firm p} {β : Type}

/-- The accept seed of `j` in the kit `κ`. -/
def acceptOf (G : Fix X) (C' : Finset p.Party) (W : Desk X.R) (κ : Name) (j : p.Party) : X.R.K := (W.at' (some (.kit κ))).accept C' (G.table (.kitKeys κ)) j
/-- The value `μ + c s₁` of an attempt. -/
def answer (key : Key) (V : Vault p) (a : Name) (c : Chal) : Vec 5 Fq := (V.nonces a).mask + modq (scale c key.2.1)
/-- The pads of all pairs under a label. -/
def padsOf (G : Fix X) (C : Finset p.Party) (l : Label p) : Sym2 p.Party → l.Msg X.R :=
  fun e => if Meets C e then (G.late (.inl (.known l)) : Sym2 p.Party → l.Msg X.R) e else (G.table (.pads l) : Sym2 p.Party → l.Msg X.R) e
/-- The pads of `j` toward each party, at all places up to the view `v`. -/
def pairOf (G : Fix X) (C : Finset p.Party) (j : p.Party) (v : View p) : p.Party → X.Opens :=
  ((trail v).map fun l i => spread l (l.gather j fun _ => padsOf G C l s(j, i))).sum
/-- The sketches that `j` sends in the dispute `d`. -/
def sketchesOf (r : Rules X) (G : Fix X) (C : Finset p.Party) (d : X.Dispute) (j : p.Party) : p.Party → X.Both := fun l =>
  if l ∈ d.view.list.signers.erase j then sketch d (G.late (.inl (.weights (r.label d)))) (pairOf G C j d.view l)
    ((G.late (.inr (r.label d)) : Sym2 p.Party → X.Both) s(j, l)) else 0
/-- The open elements of `j` in the dispute `d`. -/
def opensOf (G : Fix X) (C C' : Finset p.Party) (key : Key) (W : Desk X.R) (V : Vault p) (d : X.Dispute) (j : p.Party) : X.Opens :=
  below d.height (terms C' W (values key V) (drawn G.table d.view) d.view d.chals j + ∑ l ∈ d.view.list.signers.erase j, signed j l (pairOf G C j d.view l))

variable {r : Rules X} {C C' : Finset p.Party} {Q : ℕ} {G : Fix X} {key : Key} {P : β → X.State → Prop} {F : X.Front} {W : X.Held} {V : Vault p} {j : p.Party}
  {n : Name} {o : Open p}
theorem fixed_secrets (v : View p) : fixed G.rear (secrets v) = .pure (drawn G.table v) := by
  simp only [secrets, rear_lift, secretsOf, fixed_bind]
  rw [show fixed (oracles G.table G.H) (look (.coinKeys v.list.coin)) = .pure (G.table (.coinKeys v.list.coin)) from rfl, PMF.pure_bind,
    fixed_each (a := (drawn G.table v).2) _ fun i => rfl, PMF.pure_bind]
  rfl
theorem fixed_padsAt (l : Label p) : fixed G.rear (padsAt C l) = .pure (padsOf G C l) := rfl
theorem fixed_mapM {Z α γ : Type} {Y : Z → Type} (g : (z : Z) → Y z) {f : α → Prog Z Y γ} {a : α → γ} (h : ∀ x, fixed g (f x) = .pure (a x)) (l : List α) :
    fixed g (l.mapM f) = .pure (l.map a) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.mapM_cons, fixed_bind, h, PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl
theorem fixed_pairPads (v : View p) : fixed G.rear (pairPads C j v) = .pure (pairOf G C j v) := by
  rw [pairPads, fixed_map, fixed_mapM (a := fun l i => spread l (l.gather j fun _ => padsOf G C l s(j, i))) _ fun l => rfl, PMF.pure_map]; rfl
/-- The answer to a dispute that is not refused. -/
theorem dispute_gives {h dl ch} (ho : W.seen j n = some o) (can : (j, n) ∈ W.holds ∧ W.answered j n = none ∧ h ≤ o.sent)
    (hc : r.chain → h = 0 ∨ ch = (W.desk.setting o.chals).chain C' (bodyView o.view (h - 1)) (drawn G.table o.view) (.ofNat 16 (h - 1)) j) :
    let d : X.Dispute := ⟨o.view, o.chals, h, dl⟩
    fixed G.rear (stepBy r C C' Q key (.dispute j n h dl ch) (W, V)) = .pure (some (opensOf G C C' key W.desk V d j, sketchesOf r G C d j), { W with
      desk := { W.desk with book := W.desk.book.leave j n fun _ => False }
      answered := update W.answered j (update (W.answered j) n (some (r.label d, sketchesOf r G C d j)))
      told := update W.told j (insert (.row d (opensOf G C C' key W.desk V d j) (sketchesOf r G C d j)) (W.told j)) }, V) := by
  simp only [stepBy, ho, Option.elim_some, if_pos can, fixed_bind, fixed_secrets, PMF.pure_bind, if_pos hc, fixed_pairPads]
  exact (PMF.pure_bind _ _).trans (PMF.pure_bind _ _)
/-- A dispute above the height 0 with another value than the chain is refused. -/
theorem dispute_refused {h dl ch} (ho : W.seen j n = some o) (keep : r.chain) (pos : h ≠ 0)
    (ne : ch ≠ (W.desk.setting o.chals).chain C' (bodyView o.view (h - 1)) (drawn G.table o.view) (.ofNat 16 (h - 1)) j) :
    fixed G.rear (stepBy r C C' Q key (.dispute j n h dl ch) (W, V)) = .pure (none, W, V) := by
  simp only [stepBy, ho, Option.elim_some]
  split_ifs
  · rw [fixed_bind, fixed_secrets, PMF.pure_bind, if_neg fun x => (x keep).elim pos ne]; rfl
  · rfl

/-- The book after Reclaim at position `i`. -/
def reclaimed (B : Book p) (j : p.Party) (n i : ℕ) (o : Open p) : Book p :=
  B.leave j n fun y => B.mark j y = some (.listed n) ∧ ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt ∨ y = .kit x.kit
theorem show_open {i k} {D : Desk X.R} (hk : D.book.key = some key.pub) (ho : D.book.lists j n = some o) (hi : i < o.sent) :
    fixed (oracles G.table G.H) (Wire.move C C' Q key (.show j n i k) (D, V)) = .pure (if k = acceptOf G C' D (position o.view i).kit j then
      (True, { D with book := reclaimed D.book j n i o }, V) else (False, D, V)) := by
  have at' : D.kitAt j n i = some (position o.view i).kit := by simp [Desk.kitAt, ho, hi]
  simp only [Wire.move, at', Option.elim_some]
  change fixed _ (ite (k = acceptOf G C' D _ j) _ _) = _
  split_ifs
  · simp only [booked, Book.step, hk, Book.act, ho, hi, mem_univ, true_or, and_self, if_true]; rfl
  · rfl
theorem show_ended {i k} {D : Desk X.R} (ho : D.book.lists j n = none) :
    fixed (oracles G.table G.H) (Wire.move C C' Q key (.show j n i k) (D, V)) = .pure (False, D, V) := by
  simp only [Wire.move, Desk.kitAt, ho, Option.bind_none, Option.elim_none]; rfl
/-- Reclaim on an open list. -/
theorem on_show {i f} (hk : W.desk.book.key = some key.pub) (ho : W.desk.book.lists j n = some o) (hi : i < o.sent)
    (nx : Ends r C C' Q G key P (f True) (F, { W with desk := { W.desk with book := reclaimed W.desk.book j n i o } }, V)) :
    Ends r C C' Q G key P (late (.show j n i (acceptOf G C' W.desk (position o.view i).kit j)) >>= f) (F, W, V) := by
  refine late_gives trivial ?_ nx
  simp only [stepBy, ho, ne_eq, reduceCtorEq, not_false_eq_true, or_true, if_true, step, fixed_map, rear_lift, show_open hk ho hi, PMF.pure_map]
/-- The answer in (Z2), with the desk `D` after the showing. -/
theorem places_gives {i : Fin 16} {k t D V'} (ho : W.seen j n = some o) (can : (j, n) ∈ W.holds ∧ (r.sentBody → i.val < o.sent))
    (hk : r.showing → k = acceptOf G C' W.desk (position o.view i).kit j)
    (hD : fixed (oracles G.table G.H) (Wire.move C C' Q key (.show j n i k) (W.desk, V)) = .pure (t, D, V')) :
    fixed G.rear (stepBy r C C' Q key (.places j n i k) (W, V)) =
      .pure (some (placesAt C' key D V o.view i (o.chals.getD i 0) j), { W with desk := D }, V) := by
  simp only [stepBy, onShowingBy, ho, Option.elim_some, if_pos can]
  change fixed _ (ite (r.showing → k = acceptOf G C' W.desk _ j) _ _) = _
  rw [if_pos hk, fixed_bind, rear_lift, hD, PMF.pure_bind]; rfl
/-- (Z2) is refused on a false showing, and on a position whose body was not sent. -/
theorem places_refused {i : Fin 16} {k} (ho : W.seen j n = some o)
    (h : (r.sentBody ∧ o.sent ≤ i.val) ∨ (r.showing ∧ k ≠ acceptOf G C' W.desk (position o.view i).kit j)) :
    fixed G.rear (stepBy r C C' Q key (.places j n i k) (W, V)) = .pure (none, W, V) := by
  simp only [stepBy, onShowingBy, ho, Option.elim_some]
  split_ifs with c
  · change fixed _ (ite (r.showing → k = acceptOf G C' W.desk _ j) _ _) = _
    rw [if_neg fun x => h.elim (fun a => absurd (c.2 a.1) (by omega)) fun a => a.2 (x a.1)]; rfl
  · rfl
/-- With no named points, the points of a party are the value. -/
theorem placesAt_alone (hT : p.f < p.T) (D : Desk X.R) (v : View p) (i : ℕ) (c : Chal) :
    placesAt ∅ key D V v i c j = answer key V (position v i).attempt c := by
  funext t
  simp only [placesAt, places, Points.fill, Points.phi, prod_empty, sum_empty, mul_one, add_zero, answer, modq_scale]
  rw [sum_eq_single_of_mem ⟨t.val % (p.T - p.f), Nat.mod_lt _ (by omega)⟩ (by simp) fun s hs ne => absurd (Fin.ext (by simpa using hs)) ne]
  rfl

end RobustTables.Witness.Controls
