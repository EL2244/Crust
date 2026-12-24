import Freshet.Dealing.Proof.LazyViews.Steps
import Freshet.Dealing.Proof.LazyViews.Shift
/-! # The draw of rows and the views game's locks

At the first step of a session that may read a hidden value, once a deal is held, the lazy game draws each honest dealer's
rows through a uniform value at 0. The reduction draws rows in the same way and gives the views game the polynomials that
they deal, to which the views game adds a uniform free part `Z(X) Z(Y) φ(X)`. The free part may be drawn first. Given it,
each of the lazy game's values at 0 is the reduction's plus `Z(x_b) Z(0) φ(x_b)`, which is again uniform, and the lazy
game's rows then deal the views game's polynomials. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m : Marks G} {σ σ' σ'' : Joint G} {κ : Fin G.U} {i : Party G} {d : Deal G}

/-! ## One dealer's rows -/
/-- The state with a dealer's rows recorded. -/
def setRows (κ : Fin G.U) (i : Party G) (r : Fin G.V → Fin 4 → Row G) (st : LState G) : LState G :=
  { st with rows := update st.rows κ (update (st.rows κ) i (some r)) }
theorem setRows_self (r : Fin G.V → Fin 4 → Row G) (st : LState G) : (setRows κ i r st).rows κ i = some r := by
  simp [setRows]
theorem setRows_ne {κ' : Fin G.U} {i' : Party G} (h : ¬ (κ' = κ ∧ i' = i)) (r : Fin G.V → Fin 4 → Row G) (st : LState G) :
    (setRows κ i r st).rows κ' i' = st.rows κ' i' := by
  by_cases e : κ' = κ
  · subst e
    have : i' ≠ i := fun e => h ⟨rfl, e⟩
    simp [setRows, update_of_ne this]
  · simp [setRows, update_of_ne e]
/-- The rows through values at 0 and the dealer's points at the corrupt parties. -/
def rowsOf (snt : Sent G) (r0 : Fin G.V → Fin 4 → G.F) : Fin G.V → Fin 4 → Row G :=
  fun v k => rowThrough (r0 v k) fun c => (snt.held c).rows v k

theorem runL_ensureRows_new {L : LState G} {TL : TabL G} (hF : Fresh L TL) {snt : Sent G} (hs : L.sent κ i = some snt)
    (hl : L.rows κ i = none) : runL (ensureRows κ i) L TL = (Point.law (.coins κ i)).map fun c : Coins G =>
      (((), setRows κ i (rowsOf snt fun v k => c.rows v k 0) L), update TL (.coins κ i) (some c)) := by
  unfold ensureRows
  rw [runL_get_bind]
  simp only [hs, hl]
  rw [runL_bind]
  have e : runL (hid (.rows κ i)) L TL = (Point.law (.coins κ i)).map fun c : Coins G =>
      (((fun v k => c.rows v k 0), L), update TL (.coins κ i) (some c)) := by
    have e1 : (hid (.rows κ i) : LM G _).run L = (fun x => (x, L)) <$> hidRead (.rows κ i) := by
      show hid (.rows κ i) L = _
      simp only [hid, hF.pre]
    unfold runL
    rw [e1]
    show (roL (.coins κ i) TL).bind _ = _
    have e2 : roL (.coins κ i) TL = _ := ro_none Point.law (hF.rows κ i hl)
    rw [e2, PMF.bind_map]
    rfl
  rw [e, PMF.bind_map]
  rfl
theorem runL_ensureRows_old {L : LState G} (TL : TabL G) (h : L.sent κ i = none ∨ L.rows κ i ≠ none) :
    runL (ensureRows κ i) L TL = PMF.pure (((), L), TL) := by
  unfold ensureRows
  rw [runL_get_bind]
  rcases e1 : L.sent κ i with _ | snt
  · rfl
  · rcases e2 : L.rows κ i with _ | r
    · simp [e1, e2] at h
    · rfl
theorem runR_ensureRowsV_new {R : Sim G} (w : World G) {snt : Sent G} (hs : R.l.sent κ i = some snt)
    (hl : R.l.rows κ i = none) : runR a (ensureRowsV κ i) R w = (unif (Fin G.V → Fin 4 → G.F)).map fun r0 =>
      (((), { R with l := setRows κ i (rowsOf snt r0) R.l }), w) := by
  unfold ensureRowsV
  rw [runR_getL_bind]
  simp only [hs, hl]
  rw [runR_bind, hidV, runR_draw, PMF.bind_map]
  rfl
theorem runR_ensureRowsV_old {R : Sim G} (w : World G) (h : R.l.sent κ i = none ∨ R.l.rows κ i ≠ none) :
    runR a (ensureRowsV κ i) R w = PMF.pure (((), R), w) := by
  unfold ensureRowsV
  rw [runR_getL_bind]
  rcases e1 : R.l.sent κ i with _ | snt
  · rfl
  · rcases e2 : R.l.rows κ i with _ | r
    · simp [e1, e2] at h
    · rfl

/-- The values at 0 of uniform rows are uniform. -/
theorem unif_rows_zero : (unif (Fin G.V → Fin 4 → Row G)).map (fun r v k => r v k 0) = unif (Fin G.V → Fin 4 → G.F) := by
  let e : (Fin G.V → Fin 4 → G.F) × (Fin G.V → Fin 4 → Fin G.f → G.F) ≃ (Fin G.V → Fin 4 → Row G) :=
    { toFun := fun p v k => Fin.cons (p.1 v k) (p.2 v k)
      invFun := fun r => (fun v k => r v k 0, fun v k => Fin.tail (r v k))
      left_inv := fun p => by simp
      right_inv := fun r => by funext v k; simp }
  rw [← unif_map_equiv e, PMF.map_comp]
  refine ext_mean fun g => ?_
  rw [mean_map, mean_unif_prod]
  simp [e]
theorem coins_rows_zero : (Point.law (.coins κ i)).map (fun (c : Coins G) v k => c.rows v k 0) =
    unif (Fin G.V → Fin 4 → G.F) := by
  rw [← unif_rows_zero]
  refine ext_mean fun g => ?_
  simp only [Point.law, mean_map, mean_bind', mean_pure', mean_const]
/-- The values at 0 of the coins' rows, coupled with a uniform value plus a shift. -/
theorem cpl_coins (s : Fin G.V → Fin 4 → G.F) :
    Cpl (fun (c : Coins G) r0 => (fun v k => c.rows v k 0) = r0 + s) (Point.law (.coins κ i))
      (unif (Fin G.V → Fin 4 → G.F)) := by
  have e : (Point.law (.coins κ i)).map (fun (c : Coins G) => (fun v k => c.rows v k 0) - s) =
      unif (Fin G.V → Fin 4 → G.F) := by
    have := congrArg (PMF.map (· - s)) (coins_rows_zero (κ := κ) (i := i))
    rw [PMF.map_comp] at this
    exact this.trans (unif_map_equiv (Equiv.subRight s))
  rw [← e]
  exact (Cpl.of_map_left _ _).mono fun c r0 h => by rw [h, sub_add_cancel]

/-- A dealer's rows drawn on both sides. -/
theorem Link.setRows (h : Link κ m σ) (hl : σ.L.rows κ i = none) (hsf : ¬ m.sf) (r r' : Fin G.V → Fin 4 → Row G)
    (c : Coins G) : Link κ m { σ with L := setRows κ i r σ.L, TL := update σ.TL (.coins κ i) (some c),
                                      R := { σ.R with l := setRows κ i r' σ.R.l } } := by
  have ne : ∀ z : Point G, (∀ κ i, z ≠ .coins κ i) → update σ.TL (.coins κ i) (some c) z = σ.TL z :=
    fun z hz => update_of_ne (hz κ i) _ _
  refine ⟨⟨fun x => ?_, fun z => ?_, h.tabs.own, fun z hz => ?_⟩,
    ⟨h.fresh.pre, fun κ' i' b e => ?_, fun κ' i' b e => ?_, fun κ' i' hΛ e => ?_, fun κ' i' e => ?_⟩,
    ⟨h.draws.sent, h.draws.seeds, h.draws.masters, h.draws.lotOp, h.draws.lotEq, fun κ' i' => ?_,
      h.draws.pre⟩, h.same, fun τ e => (h.others τ e).away (by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)),
    ⟨h.inv.sentDealt, h.inv.gotH, h.inv.dealOk, h.inv.planOk, h.inv.tableOk, h.inv.v3Keys⟩,
    ⟨h.votes.v1, h.votes.v3, h.votes.tabs, h.votes.keys, h.votes.tabled⟩, h.kd, h.kf, h.nd, h.pd, h.tf, h.lf,
    fun e => ?_, fun e => absurd e hsf⟩
  · exact (ne _ (by simp)).trans (h.tabs.h x)
  · exact (ne _ (by simp)).trans (h.tabs.g z)
  · exact (ne _ (fun _ _ e => by subst e; exact hz)).trans (h.tabs.rest z hz)
  · exact (ne _ (by simp)).trans (h.fresh.lot κ' i' b e)
  · exact (ne _ (by simp)).trans (h.fresh.seed κ' i' b e)
  · exact (ne _ (by simp)).trans (h.fresh.master κ' i' hΛ e)
  · by_cases e' : κ' = κ ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e'
      exact absurd (e.symm.trans (setRows_self r σ.L)) (by simp)
    · have : (Point.coins κ' i' : Point G) ≠ .coins κ i := fun h => e' (by simpa using h)
      exact (update_of_ne this _ _).trans (h.fresh.rows κ' i' ((setRows_ne e' r σ.L).symm.trans e))
  · by_cases e' : κ' = κ ∧ i' = i
    · obtain ⟨rfl, rfl⟩ := e'
      show ((LazyViews.setRows κ' i' r σ.L).rows κ' i').isSome = ((LazyViews.setRows κ' i' r' σ.R.l).rows κ' i').isSome
      rw [setRows_self, setRows_self]; rfl
    · show ((LazyViews.setRows κ i r σ.L).rows κ' i').isSome = ((LazyViews.setRows κ i r' σ.R.l).rows κ' i').isSome
      rw [setRows_ne e', setRows_ne e']; exact h.draws.rows κ' i'
  · obtain ⟨d, φ, ρ, w⟩ := h.sd e
    refine ⟨d, φ, ρ, w.held, w.locks, fun b hb hC => ?_, w.corrupt, w.inbox, w.rows⟩
    obtain ⟨h1, r0, h2, h3⟩ := w.honest b hb hC
    have e' : ¬ (κ = κ ∧ b = i) := fun ⟨_, e2⟩ => by subst e2; simp [hl] at h1
    exact ⟨(setRows_ne e' r σ.L).trans h1, r0, (setRows_ne e' r' σ.R.l).trans h2, h3⟩

/-! ## The loop over dealers -/
/-- A step that draws rows changes the rows and the oracle of coins alone. -/
structure RowStep (σ σ' : Joint G) : Prop where
  L : σ'.L = { σ.L with rows := σ'.L.rows }
  R : σ'.R = { σ.R with l := { σ.R.l with rows := σ'.R.l.rows } }
  VS : σ'.VS = σ.VS
  TV : σ'.TV = σ.TV
theorem RowStep.refl (σ : Joint G) : RowStep σ σ := ⟨rfl, rfl, rfl, rfl⟩
theorem RowStep.trans (h : RowStep σ σ') (h' : RowStep σ' σ'') : RowStep σ σ'' :=
  ⟨by rw [h'.L, h.L], by rw [h'.R, h.R], h'.VS.trans h.VS, h'.TV.trans h.TV⟩
theorem RowStep.s (h : RowStep σ σ') : σ'.L.s = σ.L.s := by rw [h.L]
theorem RowStep.sent (h : RowStep σ σ') : σ'.L.sent = σ.L.sent := by rw [h.L]
theorem RowStep.dealtV (h : RowStep σ σ') : σ'.R.dealtV = σ.R.dealtV := by rw [h.R]
theorem RowStep.keyed (h : RowStep σ σ') : σ'.R.keyed = σ.R.keyed := by rw [h.R]
theorem RowStep.tabled (h : RowStep σ σ') : σ'.R.tabled = σ.R.tabled := by rw [h.R]
theorem RowStep.marks (h : RowStep σ σ') : marksOf κ σ'.R = marksOf κ σ.R := by rw [h.R]; rfl
/-- The lazy game's rows of dealer `b` are the reduction's plus the free part `φ`. -/
def Shifted (κ : Fin G.U) (φ : Free G) (σ : Joint G) (b : Party G) : Prop :=
  ∃ r r', σ.L.rows κ b = some r ∧ σ.R.l.rows κ b = some r' ∧
    ∀ v k y, Locks.evalRow (r v k) y = Locks.evalRow (r' v k) y + Locks.shift G.x G.C (φ v k) (G.x b) y
/-- **One dealer's rows on both sides**, shifted by the free part `φ`. -/
theorem both_ensureRows (hG : G.Valid) (h : Link κ m σ) (hsf : ¬ m.sf) (φ : Free G) (i : Party G) :
    Both a σ (ensureRows κ i) (ensureRowsV κ i) fun _ _ σ' => Link κ m σ' ∧ RowStep σ σ' ∧
      (∀ b, b ≠ i → σ'.L.rows κ b = σ.L.rows κ b ∧ σ'.R.l.rows κ b = σ.R.l.rows κ b) ∧
      (σ.L.rows κ i = none → σ.L.sent κ i ≠ none → Shifted κ φ σ' i) := by
  by_cases hn : σ.L.sent κ i = none ∨ σ.L.rows κ i ≠ none
  · have hn' : σ.R.l.sent κ i = none ∨ σ.R.l.rows κ i ≠ none := by
      rcases hn with e | e
      · exact .inl (h.draws.sent ▸ e)
      · right; intro e'; have := h.draws.rows κ i; rw [e'] at this; exact e (by simpa using this)
    unfold Both
    rw [runL_ensureRows_old _ hn, runR_ensureRowsV_old _ hn']
    exact Cpl.pure ⟨h, .refl _, fun _ _ => ⟨rfl, rfl⟩, fun e1 e2 => (hn.elim e2 fun e => e e1).elim⟩
  · push Not at hn
    obtain ⟨snt, hs⟩ := Option.ne_none_iff_exists'.1 hn.1
    have hs' : σ.R.l.sent κ i = some snt := h.draws.sent ▸ hs
    have hl' : σ.R.l.rows κ i = none := by
      have := h.draws.rows κ i; rw [hn.2] at this; simpa using this.symm
    unfold Both
    rw [runL_ensureRows_new h.fresh hs hn.2, runR_ensureRowsV_new _ hs' hl']
    refine Cpl.map ((cpl_coins fun v k => Locks.shift G.x G.C (φ v k) (G.x i) 0).mono fun c r0 e => ?_)
    refine ⟨h.setRows hn.2 hsf _ _ c, ⟨rfl, rfl, rfl, rfl⟩, fun b hb => ⟨setRows_ne (fun e => hb e.2) _ _,
      setRows_ne (fun e => hb e.2) _ _⟩, fun _ _ => ⟨_, _, setRows_self _ _, setRows_self _ _, fun v k y => ?_⟩⟩
    rw [e]
    exact rowThrough_shift hG (φ v k) (G.x i) (r0 v k) _ y
/-- **All dealers' rows on both sides.** Each honest dealer that dealt and had no rows gets them shifted by `φ`. -/
theorem both_ensureAllRows (hG : G.Valid) (h : Link κ m σ) (hsf : ¬ m.sf) (φ : Free G) :
    Both a σ (ensureAllRows κ) (ensureAllRowsV κ) fun _ _ σ' => Link κ m σ' ∧ RowStep σ σ' ∧
      ∀ b, b ∉ G.C → σ.L.rows κ b = none → σ.L.sent κ b ≠ none → Shifted κ φ σ' b := by
  let I : List (Party G) → Joint G → Prop := fun l σ' => Link κ m σ' ∧ RowStep σ σ' ∧ l.Nodup ∧
    (∀ b ∈ l, σ'.L.rows κ b = σ.L.rows κ b) ∧
    ∀ b, b ∉ l → b ∉ G.C → σ.L.rows κ b = none → σ.L.sent κ b ≠ none → Shifted κ φ σ' b
  have := Both.forM (a := a) (f := fun i => if i ∈ G.C then pure () else ensureRows κ i)
    (g := fun i => if i ∈ G.C then pure () else ensureRowsV κ i) I (fun i l σ' ⟨h1, h2, h3, h4, h5⟩ => ?_)
    (List.finRange G.N) σ ⟨h, .refl _, List.nodup_finRange _, fun _ _ => rfl, fun b hb => absurd (List.mem_finRange b) hb⟩
  · exact this.mono fun _ _ σ' ⟨h1, h2, _, _, h5⟩ => ⟨h1, h2, fun b => h5 b List.not_mem_nil⟩
  obtain ⟨hi, hl⟩ := List.nodup_cons.1 h3
  by_cases hC : i ∈ G.C
  · simp only [if_pos hC]
    refine Both.pure ⟨h1, h2, hl, fun b hb => h4 b (List.mem_cons_of_mem _ hb), fun b hb hb' => h5 b ?_ hb'⟩
    intro e
    rcases List.mem_cons.1 e with e | e
    · exact hb' (e ▸ hC)
    · exact hb e
  · simp only [if_neg hC]
    refine (both_ensureRows hG h1 hsf φ i).mono fun _ _ σ'' ⟨k1, k2, k3, k4⟩ => ⟨k1, h2.trans k2, hl, fun b hb => ?_,
      fun b hb hb' e1 e2 => ?_⟩
    · have : b ≠ i := fun e => hi (e ▸ hb)
      exact (k3 b this).1.trans (h4 b (List.mem_cons_of_mem _ hb))
    · by_cases e : b = i
      · subst e
        exact k4 ((h4 b List.mem_cons_self).trans e1) (h2.sent ▸ e2)
      · obtain ⟨r, r', q1, q2, q3⟩ := h5 b (by simp [e, hb]) hb' e1 e2
        exact ⟨r, r', (k3 b e).1.trans q1, (k3 b e).2.trans q2, q3⟩
/-- The reduction's loop over dealers changes its rows alone. -/
theorem mem_ensureAllRowsV (R : Sim G) (w : World G) : ∀ r ∈ (runR a (ensureAllRowsV κ) R w).support,
    r.1.2 = { R with l := { R.l with rows := r.1.2.l.rows } } ∧ r.2 = w := by
  unfold ensureAllRowsV
  generalize List.finRange G.N = l
  induction l generalizing R with
  | nil => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, rfl⟩
  | cons i l ih =>
    intro r hr
    have e : ((i :: l).forM fun i => if i ∈ G.C then pure () else ensureRowsV κ i : SM G Unit) =
        (if i ∈ G.C then pure () else ensureRowsV κ i) >>= fun _ =>
          l.forM fun i => if i ∈ G.C then pure () else ensureRowsV κ i := rfl
    rw [e, runR_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    have hu' : u.1.2 = { R with l := { R.l with rows := u.1.2.l.rows } } ∧ u.2 = w := by
      by_cases hC : i ∈ G.C
      · rw [if_pos hC] at hu; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; exact ⟨rfl, rfl⟩
      · rw [if_neg hC] at hu
        by_cases hn : R.l.sent κ i = none ∨ R.l.rows κ i ≠ none
        · rw [runR_ensureRowsV_old _ hn] at hu; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu; exact ⟨rfl, rfl⟩
        · push Not at hn
          obtain ⟨snt, hs⟩ := Option.ne_none_iff_exists'.1 hn.1
          rw [runR_ensureRowsV_new _ hs hn.2, PMF.mem_support_map_iff] at hu
          obtain ⟨r0, -, rfl⟩ := hu
          exact ⟨rfl, rfl⟩
    rw [hu'.2] at hr
    obtain ⟨q1, q2⟩ := ih u.1.2 r hr
    exact ⟨by rw [q1, hu'.1], q2⟩

/-! ## The loop over views -/
/-- The polynomials that the views game holds for view `v` with the free part `φ`. -/
def lockOf (st : LState G) (κ : Fin G.U) (d : Deal G) (v : Fin G.V) (φ : Fin 4 → Fin (G.N - 2 * G.f) → Fin 1 → G.F) :
    Fin 4 → G.F → G.F → G.F :=
  fun k x y => (show G.F from Views.poly2 (St := G.views) (dealtCoeffs st κ d v k) x y) + Locks.shift G.x G.C (φ k) x y
/-- View `v` goes to the views game with the free part `φ`. -/
def dealOne (κ : Fin G.U) (d : Deal G) (v : Fin G.V) (φ : Fin 4 → Fin (G.N - 2 * G.f) → Fin 1 → G.F)
    (u : Sim G × World G) : Sim G × World G :=
  ({ u.1 with dealtV := update u.1.dealtV κ (update (u.1.dealtV κ) v true) },
    { u.2.1 with locks := update u.2.1.locks (G.index κ v) (some (lockOf u.1.l κ d v φ)) }, u.2.2)
theorem runR_ensureDealtV {v : Fin G.V} {u : Sim G × World G} (h1 : u.1.dealtV κ v = false)
    (h2 : heldDeal u.1.l.s κ = some d) (h3 : u.2.1.locks (G.index κ v) = none) :
    (runR a (ensureDealtV κ v) u.1 u.2).map (fun r => (r.1.2, r.2)) =
      (unif (Fin 4 → Fin (G.N - 2 * G.f) → Fin 1 → G.F)).bind fun φ => PMF.pure (dealOne κ d v φ u) := by
  unfold ensureDealtV
  rw [runR_get_bind]
  simp only [h1, h2, Bool.false_eq_true, if_false]
  rw [runR_bind, runR_liftV, hV_eq]
  simp only [bareStep, Views.step, h3, if_true, lawWith_sample_seq, lawWith_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind, runR_modify]
  rfl
/-- The state after the views of a list went to the views game. -/
theorem loop_dealOne (φ : Free G) (l : List (Fin G.V)) (u : Sim G × World G) :
    ∃ D Lk, loopP (fun v u => PMF.pure (dealOne κ d v (φ v) u)) l u =
        PMF.pure ({ u.1 with dealtV := D }, { u.2.1 with locks := Lk }, u.2.2) ∧
      (∀ v ∈ l, D κ v = true) ∧ (∀ κ' v, κ' ≠ κ → D κ' v = u.1.dealtV κ' v) ∧
      (∀ κ' v, u.1.dealtV κ' v = true → D κ' v = true) ∧
      (∀ v ∈ l, Lk (G.index κ v) = some (lockOf u.1.l κ d v (φ v))) ∧
      ∀ w, (∀ v ∈ l, w ≠ G.index κ v) → Lk w = u.2.1.locks w := by
  induction l generalizing u with
  | nil => exact ⟨u.1.dealtV, u.2.1.locks, rfl, by simp, fun _ _ _ => rfl, fun _ _ e => e, by simp, fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨D, Lk, e, h1, h2, h3, h4, h5⟩ := ih (dealOne κ d i (φ i) u)
    have up : ∀ κ' v, u.1.dealtV κ' v = true → (dealOne κ d i (φ i) u).1.dealtV κ' v = true := by
      intro κ' v hv
      by_cases e1 : κ' = κ
      · subst e1
        by_cases e2 : v = i
        · subst e2; simp [dealOne]
        · simp [dealOne, update_of_ne e2, hv]
      · simp [dealOne, update_of_ne e1, hv]
    refine ⟨D, Lk, by rw [loopP, PMF.pure_bind, e]; rfl, fun v hv => ?_, fun κ' v hκ => ?_,
      fun κ' v hv => h3 κ' v (up κ' v hv), fun v hv => ?_, fun w hw => ?_⟩
    · rcases List.mem_cons.1 hv with rfl | hv
      · exact h3 κ v (by simp [dealOne])
      · exact h1 v hv
    · rw [h2 κ' v hκ]; simp [dealOne, update_of_ne hκ]
    · by_cases hl : v ∈ l
      · exact h4 v hl
      · obtain rfl : v = i := (List.mem_cons.1 hv).resolve_right hl
        rw [h5 (G.index κ v) fun v' hv' e => hl (index_inj e ▸ hv')]
        exact update_self _ _ _
    · rw [h5 w fun v hv => hw v (List.mem_cons_of_mem _ hv)]
      simp [dealOne, update_of_ne (hw i List.mem_cons_self)]
/-- **The views game's free parts may be drawn before the loop over views.** -/
theorem runR_dealLoop {R : Sim G} {w : World G} (h1 : ∀ v, R.dealtV κ v = false) (h2 : heldDeal R.l.s κ = some d)
    (h3 : ∀ v, w.1.locks (G.index κ v) = none) :
    runR a ((List.finRange G.V).forM fun v => ensureDealtV κ v) R w =
      (each G.V fun _ => unif (Fin 4 → Fin (G.N - 2 * G.f) → Fin 1 → G.F)).bind fun φ =>
        (loopP (fun v u => PMF.pure (dealOne κ d v (φ v) u)) (List.finRange G.V) (R, w)).map
          fun u => (((), u.1), u.2) := by
  rw [runR_forM, loopP_family (fun _ => unif (Fin 4 → Fin (G.N - 2 * G.f) → Fin 1 → G.F)) _
    (fun v φ u => PMF.pure (dealOne κ d v φ u))
    (fun l u => l.Nodup ∧ heldDeal u.1.l.s κ = some d ∧ ∀ v ∈ l, u.1.dealtV κ v = false ∧ u.2.1.locks (G.index κ v) = none)
    (fun i l u hu => runR_ensureDealtV (hu.2.2 i List.mem_cons_self).1 hu.2.1 (hu.2.2 i List.mem_cons_self).2)
    (fun i l u φ hu u' hu' => ?_) _ (List.nodup_finRange _) _
    ⟨List.nodup_finRange _, h2, fun v _ => ⟨h1 v, h3 v⟩⟩, PMF.map_bind]
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hu'
  obtain ⟨hi, hl⟩ := List.nodup_cons.1 hu.1
  refine ⟨hl, hu.2.1, fun v hv => ?_⟩
  have ne : v ≠ i := fun e => hi (e ▸ hv)
  have ne' : G.index κ v ≠ G.index κ i := fun e => ne (index_inj e)
  obtain ⟨q1, q2⟩ := hu.2.2 v (List.mem_cons_of_mem _ hv)
  exact ⟨by simpa [dealOne, update_of_ne ne] using q1, by simpa [dealOne, update_of_ne ne'] using q2⟩

/-! ## The step -/
/-- The rows of the base that the views game's polynomials hold: an honest dealer's as the lazy game drew them, and a
corrupt one's as the reduction interpolates them. -/
def baseOf (σ : Joint G) (κ : Fin G.U) (d : Deal G) (b : Party G) : Fin G.V → Fin 4 → Row G :=
  if b ∈ G.C then fun v k => baseRow σ.R.l κ d v k b else (σ.L.rows κ b).getD 0
/-- A corrupt base dealer's row, as the reduction interpolates it, fits its points at the honest parties that echoed. -/
theorem baseRow_fits (hG : G.Valid) (h : Link κ m σ) (hb : ¬ RowsBad σ.L.s) (hd : heldDeal σ.L.s κ = some d)
    {b : Party G} (hbase : b ∈ d.base) (hC : b ∈ G.C) {j : Party G} (hj : j ∈ σ.L.s.echoers κ d) (v : Fin G.V) (k : Fin 4) :
    (σ.L.s.proc κ j).pt b v k = Locks.evalRow (baseRow σ.R.l κ d v k b) (G.x j) := by
  obtain ⟨l, -, hl⟩ := (heldDeal_iff hG).1 hd
  have fit : ∃ p : Row G, ∀ j ∈ σ.L.s.echoers κ d, (σ.L.s.proc κ j).pt b v k = Locks.evalRow p (G.x j) := by
    by_contra hn
    refine hb ⟨κ, l, d, hl, b, hbase, hC, v, k, σ.L.s.echoers κ d, fun j hj => ?_, hn⟩
    obtain ⟨q1, q2⟩ := mem_echoers.1 hj
    obtain ⟨t, ht, -⟩ := (h.inv.dealOk j d q2).2 b (base_sub d hbase)
    exact ⟨q1, q2, by simp [ht]⟩
  obtain ⟨p, hp⟩ := fit
  have pt : ∀ j, (σ.R.l.s.proc κ j).pt b v k = (σ.L.s.proc κ j).pt b v k := fun j => by
    unfold Process.pt; rw [(h.same.proc κ j).gotC b hC]
  have e : baseRow σ.R.l κ d v k b = p := by
    unfold baseRow
    rw [if_pos hC, ← h.same.echoers κ d]
    exact interpolate_row hG (echoers_card hG hl) fun j hj => (pt j).trans (hp j hj)
  rw [e]; exact hp j hj
/-- **The session's locks go to the views game.** -/
theorem sessWith_dealt (hG : G.Valid) (h : Link κ m σ) (hb : ¬ RowsBad σ.L.s) (hd : heldDeal σ.L.s κ = some d) {φ : Free G}
    (hs : ∀ b ∈ d.base, b ∉ G.C → Shifted κ φ σ b) (hi : ∀ l j, (σ.L.s.proc κ l).inbox j = none)
    (hr : ∀ l, (σ.L.s.proc κ l).rows = none) {D : Fin G.U → Fin G.V → Bool} {Lk : ℕ → Option (Fin 4 → G.F → G.F → G.F)}
    (hL : ∀ v, Lk (G.index κ v) = some (lockOf σ.R.l κ d v (φ v))) :
    SessWith { σ with R := { σ.R with dealtV := D }, VS := { σ.VS with locks := Lk } } κ d φ (baseOf σ κ d) := by
  have ok : d.Ok := h.inv.deal_ok hG hd
  have row : ∀ b ∈ d.base, ∀ v k y, Locks.evalRow (baseOf σ κ d b v k) y =
      Locks.evalRow (baseRow σ.R.l κ d v k b) y + Locks.shift G.x G.C (φ v k) (G.x b) y := by
    intro b hbase v k y
    by_cases hC : b ∈ G.C
    · simp only [baseOf, if_pos hC, shift_left (φ v k) hC, add_zero]
    · obtain ⟨r, r', q1, q2, q3⟩ := hs b hbase hC
      simp only [baseOf, baseRow, if_neg hC, q1, q2, Option.getD_some, Option.map_some]
      exact q3 v k y
  refine ⟨hd, fun v => ⟨_, hL v, fun k x y => ?_⟩, fun b hbase hC => ?_, fun b hbase hC j hj v k => ?_,
    fun l j u u' e => ?_, fun l r r' e => ?_⟩
  · have e1 := poly2_dealtCoeffs hG ok σ.R.l κ v k x y
    show (show G.F from Views.poly2 (St := G.views) (dealtCoeffs σ.R.l κ d v k) x y) + Locks.shift G.x G.C (φ v k) x y = _
    rw [e1, ← sum_lag_shift hG ok (φ v k) x y]
    unfold Locks.dealt
    rw [← sum_add_distrib]
    exact sum_congr rfl fun b hbase => by rw [row b hbase, mul_add]
  · obtain ⟨r, r', q1, q2, q3⟩ := hs b hbase hC
    have e : baseOf σ κ d b = r := by simp only [baseOf, if_neg hC, q1, Option.getD_some]
    rw [e]; exact ⟨q1, r', q2, q3⟩
  · have e : baseOf σ κ d b v k = baseRow σ.R.l κ d v k b := by simp only [baseOf, if_pos hC]
    rw [e]; exact baseRow_fits hG h hb hd hbase hC hj v k
  · exact absurd (e.symm.trans (hi l j)) (by simp)
  · exact absurd (e.symm.trans (hr l)) (by simp)

/-- **Rows and locks.** -/
theorem sessionStep (hG : G.Fit) : SessionStep G := by
  intro a κ σ h hb
  have hV := hG.1
  unfold ensureSession ensureSessionV
  refine Both.get_left (Both.getL_right ?_)
  rw [← h.link.same.heldDeal κ]
  rcases hd : heldDeal σ.L.s κ with _ | d
  · exact Both.pure ⟨h, .refl _, fun e => by simp [hd] at e⟩
  simp only [Option.isSome_some, if_true]
  by_cases hall : ∀ v, σ.R.dealtV κ v = false
  swap
  · -- the session's views went before: new dealers get rows, and nothing goes to the views game
    have dealt : ∀ v, σ.R.dealtV κ v = true := by
      push Not at hall
      obtain ⟨v0, e⟩ := hall
      exact fun v => h.flags.dealt v0 v (by simpa using e)
    have := (both_ensureAllRows (a := a) hV h.link hall 0).bind (f := fun _ => (pure () : LM G Unit))
      (g := fun _ => (List.finRange G.V).forM fun v => ensureDealtV κ v)
      (S := fun _ _ σ' => Rel κ σ' ∧ Kept σ σ' ∧ SessReady κ σ') fun _ _ σ' ⟨k1, k2, _⟩ => by
        refine (Both.forM_right (fun _ σ'' => σ'' = σ') (fun v _ σ'' e => ?_) _ σ' rfl).mono fun _ _ σ'' e => ?_
        · subst e
          unfold ensureDealtV
          refine Both.get_right ?_
          rw [k2.dealtV, dealt v, if_pos rfl]
          exact Both.pure rfl
        · subst e
          exact ⟨⟨k2.marks ▸ k1, fun e => k2.keyed ▸ h.flags.keyed (k2.tabled ▸ e),
              fun v v' e => k2.dealtV ▸ h.flags.dealt v v' (k2.dealtV ▸ e)⟩,
            ⟨k2.s, fun κ v e => k2.dealtV ▸ e, fun κ e => k2.keyed ▸ e, fun κ e => k2.tabled ▸ e⟩,
            fun _ v => k2.dealtV ▸ dealt v⟩
    rwa [bind_pure_unit] at this
  -- the first such step of the session: the free parts are drawn first
  have free := h.link.sf hall
  let m0 : Marks G := { marksOf κ σ.R with sf := False }
  have link0 : Link κ m0 σ := h.link.weaken (fun _ e => e) (fun _ e => e) (fun _ e => e) (fun _ e => e)
    (fun _ e => e) (fun _ e => e) (fun e => e) (fun e => e) fun e => e.elim
  unfold Both
  rw [runR_bind, bind_draw_early _ (each G.V fun _ => unif (Fin 4 → Fin (G.N - 2 * G.f) → Fin 1 → G.F)) _
    (fun r φ => (loopP (fun v u => PMF.pure (dealOne κ d v (φ v) u)) (List.finRange G.V) (r.1.2, r.2)).map
      fun u => (((), u.1), u.2)) fun r hr => ?_]
  swap
  · obtain ⟨q1, q2⟩ := mem_ensureAllRowsV σ.R _ r hr
    refine runR_dealLoop (fun v => ?_) ?_ fun v => ?_
    · rw [q1]; exact hall v
    · rw [q1]; exact (h.link.same.heldDeal κ).symm.trans hd
    · rw [q2]; exact free.locks v
  refine Cpl.bind_right _ fun φ _ => ?_
  rw [← PMF.bind_pure (runL _ _ _)]
  refine Cpl.bind (both_ensureAllRows (a := a) hV link0 (fun e => e) φ) fun r r' ⟨k1, k2, k3⟩ => ?_
  obtain ⟨D, Lk, e, d1, d2, d3, l1, l2⟩ := loop_dealOne (κ := κ) (d := d) φ (List.finRange G.V) (r'.1.2, r'.2)
  rw [e, PMF.pure_map]
  refine Cpl.pure ?_
  set σ' : Joint G := Joint.after r r' with hσ'
  show Rel κ { σ' with R := { σ'.R with dealtV := D }, VS := { σ'.VS with locks := Lk } } ∧
    Kept σ { σ' with R := { σ'.R with dealtV := D }, VS := { σ'.VS with locks := Lk } } ∧
    SessReady κ { σ' with R := { σ'.R with dealtV := D }, VS := { σ'.VS with locks := Lk } }
  have dκ : ∀ v, D κ v = true := fun v => d1 v (List.mem_finRange v)
  have hd' : heldDeal σ'.L.s κ = some d := k2.s ▸ hd
  have ky : ∀ κ', σ'.R.keyed κ' = σ.R.keyed κ' := congrFun k2.keyed
  have tb : ∀ κ', σ'.R.tabled κ' = σ.R.tabled κ' := congrFun k2.tabled
  refine ⟨⟨⟨⟨k1.tabs.h, k1.tabs.g, k1.tabs.own, k1.tabs.rest⟩, k1.fresh,
      ⟨k1.draws.sent, k1.draws.seeds, k1.draws.masters, k1.draws.lotOp, k1.draws.lotEq, k1.draws.rows,
        k1.draws.pre⟩, k1.same, fun τ e => (k1.others τ e).away (by
          (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip)
          exacts [funext fun v => d2 τ v e, l2 _ fun _ _ => index_ne e]), k1.inv,
      ⟨k1.votes.v1, k1.votes.v3, k1.votes.tabs, k1.votes.keys, k1.votes.tabled⟩,
      fun k e => k1.kd k ((ky κ).symm.trans e), fun k e => k1.kf k ((ky κ).symm.trans e),
      fun v e => k1.nd v ((tb κ).symm.trans e), fun v e => k1.pd v ((tb κ).symm.trans e),
      fun k e => k1.tf k ((tb κ).symm.trans e), fun e => k1.lf ((tb κ).symm.trans e),
      fun _ => ?_, fun e => ?_⟩,
      fun e => (ky κ).trans (h.flags.keyed ((tb κ).symm.trans e)), fun _ v' _ => dκ v'⟩,
    ⟨k2.s, fun κ' v e => d3 κ' v ((congrFun₂ k2.dealtV κ' v).trans e), fun κ' e => (ky κ').trans e,
      fun κ' e => (tb κ').trans e⟩, fun _ => dκ⟩
  · refine ⟨d, φ, _, sessWith_dealt hV k1 (k2.s ▸ hb) hd' (fun b hbase hC => k3 b hC (free.rows b) ?_)
      (k2.s ▸ free.inbox) (k2.s ▸ free.decoded) fun v => l1 v (List.mem_finRange v)⟩
    obtain ⟨snt, hs, -⟩ := h.link.inv.counted_sent hV hd (base_sub d hbase) hC
    simp [hs]
  · have e0 : D κ ⟨0, views_pos hV⟩ = false := e _
    exact absurd ((dκ ⟨0, views_pos hV⟩).symm.trans e0) (by simp)
end Freshet.Dealing.LazyViews
