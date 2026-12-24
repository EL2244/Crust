import Freshet.Dealing.Proof.LazyViews.Held
import Common.Tools.Calls
/-! # Reads of the oracles on both sides

A program of the preparation's game that does not read the honest dealers' coins gives the same result under the lazy game
and under the reduction, and keeps the relation. A program with no draw that has run once runs again with no change
(`Eval`). A program on the views game's oracles is one of these, through `emb`. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {κ : Fin G.U} {m : Marks G} {σ σ' σ'' : Joint G} {α β : Type}

theorem Reads.refl (σ : Joint G) : Reads σ σ :=
  ⟨rfl, rfl, rfl, fun _ _ e => e, fun _ _ e => e, fun _ _ e => e, fun _ _ e => e, fun e => e⟩
theorem Reads.trans (h : Reads σ σ') (h' : Reads σ' σ'') : Reads σ σ'' :=
  ⟨h'.L.trans (by rw [h.L]), h'.R.trans (by rw [h.R]), h'.VS.trans h.VS, fun z v e => h'.ownL z v (h.ownL z v e),
    fun z v e => h'.ownR z v (h.ownR z v e), fun z v e => h'.TL z v (h.TL z v e), fun z v e => h'.TV z v (h.TV z v e),
    fun e => h'.late (h.late e)⟩
theorem Reads.kept (h : Reads σ σ') : Kept σ σ' :=
  ⟨by rw [h.L], fun κ v e => by rw [h.R]; exact e, fun κ e => by rw [h.R]; exact e, fun κ e => by rw [h.R]; exact e⟩
theorem Reads.marks (h : Reads σ σ') : marksOf κ σ'.R = marksOf κ σ.R := by rw [h.R]; rfl
theorem Reads.rel (h : Reads σ σ') (r : Rel κ σ) (k : Link κ (marksOf κ σ.R) σ') : Rel κ σ' :=
  ⟨h.marks ▸ k, by rw [h.R]; exact r.flags.keyed, by rw [h.R]; exact r.flags.dealt⟩
/-- What a step of reads leaves as it was, field by field. -/
theorem Reads.s (h : Reads σ σ') : σ'.L.s = σ.L.s := by rw [h.L]
theorem Reads.sR (h : Reads σ σ') : σ'.R.l.s = σ.R.l.s := by rw [h.R]
theorem Reads.sent (h : Reads σ σ') : σ'.L.sent = σ.L.sent := by rw [h.L]
theorem Reads.lots (h : Reads σ σ') : σ'.L.lots = σ.L.lots := by rw [h.L]

/-- The calls of the honest dealers' coins. -/
def isCoins : Point G → Bool | .coins .. => true | _ => false
/-- The table that the lazy game answers from: its own at its own points, and the base oracle elsewhere. -/
def Joint.tab (σ : Joint G) : TabL G := fun z => if z.Own then σ.L.own z else σ.TL z
theorem Reads.tab (h : Reads σ σ') : ∀ z v, σ.tab z = some v → σ'.tab z = some v := by
  intro z v e
  unfold Joint.tab at e ⊢
  split_ifs at e ⊢
  exacts [h.ownL z v e, h.TL z v e]
theorem tab_own {z : Point G} (hz : z.Own) : σ.tab z = σ.L.own z := if_pos hz
theorem tab_base {z : Point G} (hz : ¬ z.Own) : σ.tab z = σ.TL z := if_neg hz
/-- A program with no draw gives `x` on the values that the table holds. -/
def Eval {Z : Type} {V : Z → Type} (T : (z : Z) → Option (V z)) : Prog Z V α → α → Prop
  | .ret x, y => x = y
  | .draw .., _ => False
  | .ask z k, y => ∃ v, T z = some v ∧ Eval T (k v) y
section Eval
variable {Z : Type} {V : Z → Type} {T T' : (z : Z) → Option (V z)}
theorem Eval.mono {p : Prog Z V α} {x : α} (h : Eval T p x) (hT : ∀ z v, T z = some v → T' z = some v) : Eval T' p x := by
  induction p with
  | ret y => exact h
  | draw μ k ih => exact h
  | ask z k ih => obtain ⟨v, e, h⟩ := h; exact ⟨v, hT z v e, ih v h⟩
theorem eval_pure {x y : α} : Eval T (pure x : Prog Z V α) y ↔ x = y := Iff.rfl
theorem eval_call {z : Z} {v : V z} : Eval T (call z) v ↔ T z = some v :=
  ⟨fun ⟨_, e, h⟩ => by cases (show _ = _ from h); exact e, fun e => ⟨v, e, rfl⟩⟩
theorem eval_bind {p : Prog Z V α} {f : α → Prog Z V β} {y : β} :
    Eval T (p >>= f) y ↔ ∃ x, Eval T p x ∧ Eval T (f x) y := by
  induction p with
  | ret x => exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, e, h⟩ => by cases (show _ = _ from e); exact h⟩
  | draw μ k ih => exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => h.elim⟩
  | ask z k ih =>
    exact ⟨fun ⟨v, e, h⟩ => let ⟨x, h1, h2⟩ := (ih v).1 h; ⟨x, ⟨v, e, h1⟩, h2⟩,
      fun ⟨x, ⟨v, e, h1⟩, h2⟩ => ⟨v, e, (ih v).2 ⟨x, h1, h2⟩⟩⟩
theorem eval_each {n : ℕ} {f : Fin n → Prog Z V α} {x : Fin n → α} : Eval T (each n f) x ↔ ∀ i, Eval T (f i) (x i) := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | succ n ih =>
    simp only [each, eval_bind, eval_pure, ih]
    refine ⟨fun ⟨y, h1, v, h2, e⟩ i => ?_, fun h => ⟨x 0, h 0, Fin.tail x, fun i => h i.succ, Fin.cons_self_tail x⟩⟩
    subst e
    exact Fin.cases h1 h2 i
theorem Eval.unique {p : Prog Z V α} {x y : α} (h : Eval T p x) (h' : Eval T p y) : x = y := by
  induction p with
  | ret z => exact (show z = x from h).symm.trans h'
  | draw μ k ih => exact h.elim
  | ask z k ih =>
    obtain ⟨v, e, h⟩ := h; obtain ⟨v', e', h'⟩ := h'
    obtain rfl : v = v' := Option.some.inj (e.symm.trans e')
    exact ih v h h'
theorem Eval.run (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} {x : α} (h : Eval T p x) :
    lawWith (ro ν) p T = PMF.pure (x, T) := by
  induction p with
  | ret y => cases (show y = x from h); rfl
  | draw μ k ih => exact h.elim
  | ask z k ih =>
    obtain ⟨v, e, h⟩ := h
    show (ro ν z T).bind _ = _
    rw [ro_some ν e, PMF.pure_bind]; exact ih v h
theorem noDraw_bind {p : Prog Z V α} {f : α → Prog Z V β} (hp : NoDraw p) (hf : ∀ x, NoDraw (f x)) : NoDraw (p >>= f) := by
  induction p with
  | ret x => exact hf x
  | draw μ k ih => exact hp.elim
  | ask z k ih => exact fun v => ih v (hp v)
theorem noDraw_each {n : ℕ} {f : Fin n → Prog Z V α} (hf : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (hf 0) fun _ => noDraw_bind (ih fun i => hf i.succ) fun _ => trivial
end Eval

/-! ## One read on each side -/
theorem Rest.not_own {z : Point G} (h : Rest z) : ¬ z.Own := by
  cases z <;> first | exact h | exact id | exact h.elim
theorem roL_some {z : Point G} {T : TabL G} {v : z.Ans} (e : T z = some v) : roL z T = PMF.pure (v, T) := ro_some _ e
theorem roL_none {z : Point G} {T : TabL G} (e : T z = none) :
    roL z T = (Point.law z).map fun v => (v, update T z (some v)) := ro_none _ e
theorem roV_some {z : Views.Point G.views} {T : TabV G} {v : z.Ans} (e : T z = some v) : roV z T = PMF.pure (v, T) :=
  ro_some _ e
theorem roV_none {z : Views.Point G.views} {T : TabV G} (e : T z = none) :
    roV z T = (Views.Point.law z).map fun v => (v, update T z (some v)) := ro_none _ e
section One
variable (a) (L : LState G) (TL : TabL G) (R : Sim G) (VS : Views.State G.views) (TV : TabV G) (w : World G)
theorem runL_lRead_some {z : Point G} (hz : z.Own) {v : z.Ans} (e : L.own z = some v) :
    runL (lRead z) L TL = PMF.pure ((v, L), TL) := by
  simp only [runL, StateT.run, lRead, if_pos hz, e]; rfl
theorem runL_lRead_none {z : Point G} (hz : z.Own) (e : L.own z = none) : runL (lRead z) L TL = (Point.law z).map fun v =>
    ((v, { L with own := update L.own z (some v), lateHit := L.lateHit || lateAt L z v }), TL) := by
  simp only [runL, StateT.run, lRead, if_pos hz, e]; rfl
theorem runL_lRead_base {z : Point G} (hz : ¬ z.Own) :
    runL (lRead z) L TL = (roL z TL).map fun r => ((r.1, L), r.2) := by
  simp only [runL, StateT.run, lRead, if_neg hz]; rfl
theorem runR_ownRead_some {z : Point G} {v : z.Ans} (e : R.l.own z = some v) :
    runR a (ownRead z) R w = PMF.pure ((v, R), w) := by
  simp only [runR, StateT.run, ownRead, e]; rfl
theorem runR_ownRead_none {z : Point G} (e : R.l.own z = none) : runR a (ownRead z) R w = (Point.law z).map fun v =>
    ((v, { R with l := { R.l with own := update R.l.own z (some v) } }), w) := by
  simp only [runR, StateT.run, ownRead, e]; rfl
theorem hV_hash (x : Bytes) : hV a (.hash x) (VS, TV) = (roV (.h x) TV).map fun r => (r.1, VS, r.2) := by
  rw [hV_eq]
  show PMF.map _ ((roV (.h x) TV).bind fun r => PMF.pure ((r.1, VS), r.2)) = _
  rw [PMF.map_bind]; simp only [PMF.pure_map]; rfl
theorem hV_oracle (z : Views.GIn G.views) : hV a (.oracle z) (VS, TV) = (roV (.g z) TV).map fun r => (r.1, VS, r.2) := by
  rw [hV_eq]
  show PMF.map _ ((roV (.g z) TV).bind fun r => PMF.pure ((r.1, VS), r.2)) = _
  rw [PMF.map_bind]; simp only [PMF.pure_map]; rfl
theorem runR_ask_h (x : Bytes) :
    runR a (ask (.h x)) R (VS, TV) = (roV (.h x) TV).map fun r => ((r.1, R), VS, r.2) := by
  show runR a (liftV (.hash x)) R (VS, TV) = _
  rw [runR_liftV, hV_hash, PMF.map_comp]; rfl
theorem runR_ask_g (z : Views.GIn G.views) :
    runR a (ask (.g z)) R (VS, TV) = (roV (.g z) TV).map fun r => ((r.1, R), VS, r.2) := by
  show runR a (liftV (.oracle z)) R (VS, TV) = _
  rw [runR_liftV, hV_oracle, PMF.map_comp]; rfl
end One
/-- A point other than the coins is one of `H`, one of `G`, or one that the reduction answers from its own table. -/
theorem point_cases (z : Point G) (hz : isCoins z = false) :
    (∃ x, z = .h x) ∨ (∃ y, z = .g y) ∨ (ask z = ownRead z ∧ (z.Own ∨ Rest z)) := by
  cases z with
  | h x => exact .inl ⟨x, rfl⟩
  | g y => exact .inr (.inl ⟨y, rfl⟩)
  | coins κ i => simp [isCoins] at hz
  | root κ i l s h u => exact .inr (.inr ⟨rfl, Classical.em _⟩)
  | commit e op => exact .inr (.inr ⟨rfl, .inl trivial⟩)
  | draw e op => exact .inr (.inr ⟨rfl, .inl trivial⟩)
  | list κ i u b => exact .inr (.inr ⟨rfl, .inl trivial⟩)
  | salt κ i l => exact .inr (.inr ⟨rfl, .inr trivial⟩)
  | header κ i c b l r => exact .inr (.inr ⟨rfl, .inr trivial⟩)
  | weights κ i hd => exact .inr (.inr ⟨rfl, .inr trivial⟩)
  | tab κ π k => exact .inr (.inr ⟨rfl, .inr trivial⟩)
theorem update_keeps {Z : Type} {V : Z → Type} {T : (z : Z) → Option (V z)} {z : Z} (e : T z = none) (v : V z) :
    ∀ z' v', T z' = some v' → update T z (some v) z' = some v' := fun z' v' e' => by
  rw [update_of_ne (fun h => by subst h; simp [e] at e')]; exact e'
/-- A new value at a point of the base oracle that is no hidden value's leaves those unread. -/
theorem Fresh.update {L : LState G} {TL : TabL G} (h : Fresh L TL) {z : Point G} (hz : ¬ z.Own) (hc : isCoins z = false)
    (v : Option z.Ans) : Fresh L (update TL z v) :=
  ⟨h.pre, fun κ i b e => by rw [update_of_ne (by rintro rfl; exact hz trivial)]; exact h.lot κ i b e,
    fun κ i b e => by rw [update_of_ne (by rintro rfl; exact hz trivial)]; exact h.seed κ i b e,
    fun κ i p e => by rw [update_of_ne (by rintro rfl; exact hz trivial)]; exact h.master κ i p e,
    fun κ i e => by rw [update_of_ne (by rintro rfl; simp [isCoins] at hc)]; exact h.rows κ i e⟩

/-- The joint state with new tables. -/
def Joint.upd (σ : Joint G) (o : TabL G) (lh : Bool) (TL o' : TabL G) (TV : TabV G) : Joint G :=
  { σ with L := { σ.L with own := o, lateHit := lh }, TL := TL, R := { σ.R with l := { σ.R.l with own := o' } }, TV := TV }
theorem KeyOK.upd (hG : G.Valid) {k : Fin G.K} (inv : Inv κ σ.L) (e : KeyOK σ κ k) {o : TabL G} {lh : Bool} {TL o' : TabL G}
    {TV : TabV G} (grow : ∀ z v, σ.L.own z = some v → o z = some v) (late : σ.L.lateHit = true → lh = true)
    (hit : ∀ z v, σ.L.own z = none → o z = some v → lateAt σ.L z v = true → lh = true) :
    KeyOK (σ.upd o lh TL o' TV) κ k := by
  obtain ⟨π, i0, y, key, h1, h2, h3, h4, h5, h6, h7, h8, pads, ht, hp⟩ := e
  refine ⟨π, i0, y, key, h1, h2, h3, h4, h5, h6, h7, h8, pads, ht, fun i => ?_⟩
  rcases hp i with ⟨op, e1⟩ | e1 | ⟨hc, hn⟩
  · exact .inl ⟨op, grow _ _ e1⟩
  · exact .inr (.inl (late e1))
  · by_cases hx : ∃ op pad', o (.commit (κ, π.place (.inl k) i) op) =
        some (π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2, pad')
    · obtain ⟨op, pad', e1⟩ := hx
      refine .inr (.inl (hit _ _ ?_ e1 ?_))
      · rcases e0 : σ.L.own (.commit (κ, π.place (.inl k) i) op) with _ | v
        · rfl
        · exact absurd (e0.trans (congrArg some (Option.some.inj ((grow _ _ e0).symm.trans e1)))) (hn op pad')
      · obtain ⟨ok, okd, hd⟩ := inv.plan_facts hG h1
        obtain ⟨l, hl, t, e2, e3⟩ := inv.counted_got hG hd ((layout G hG π ok okd (.inl k) trivial).2 i).1
        exact decide_eq_true ⟨hc, l, hl, t, e2, by rw [e3]; rfl⟩
    · exact .inr (.inr ⟨hc, fun op pad' e1 => hx ⟨op, pad', e1⟩⟩)
theorem Own.upd (hG : G.Valid) (h : Own κ σ) {o : TabL G} {lh : Bool} {TL o' : TabL G}
    {TV : TabV G} (grow : ∀ z v, σ.L.own z = some v → o z = some v) (late : σ.L.lateHit = true → lh = true)
    (hit : ∀ z v, σ.L.own z = none → o z = some v → lateAt σ.L z v = true → lh = true) : Own κ (σ.upd o lh TL o' TV) :=
  ⟨⟨h.inv.sentDealt, h.inv.gotH, h.inv.dealOk, h.inv.planOk, h.inv.tableOk, h.inv.v3Keys⟩,
    ⟨h.votes.v1, h.votes.v3, h.votes.tabs, h.votes.keys, h.votes.tabled⟩, fun k e => (h.kd k e).upd hG h.inv grow late hit,
    h.kf, h.nd, h.pd, h.tf, h.lf, fun e => let ⟨d, φ, ρ, w⟩ := h.sd e; ⟨d, φ, ρ, w.held, w.locks, w.honest, w.corrupt, w.inbox, w.rows⟩,
    fun e => ⟨(h.sf e).locks, (h.sf e).rows, (h.sf e).inbox, (h.sf e).decoded⟩, ⟨h.flags.keyed, h.flags.dealt⟩⟩
/-- **Tables that grow keep the relation**, if each late hit among the new values is noted. -/
theorem Link.upd (hG : G.Valid) (h : Link κ m σ) {o : TabL G} {lh : Bool} {TL o' : TabL G} {TV : TabV G}
    (tabs : Tabs m.ex (σ.upd o lh TL o' TV)) (fresh : Fresh σ.L TL) (grow : ∀ z v, σ.L.own z = some v → o z = some v)
    (late : σ.L.lateHit = true → lh = true)
    (hit : ∀ z v, σ.L.own z = none → o z = some v → lateAt σ.L z v = true → lh = true) :
    Link κ m (σ.upd o lh TL o' TV) := by
  refine ⟨tabs, ⟨fresh.pre, fresh.lot, fresh.seed, fresh.master, fresh.rows⟩,
    ⟨h.draws.sent, h.draws.seeds, h.draws.masters, h.draws.lotOp, h.draws.lotEq, h.draws.rows, h.draws.pre⟩, h.same,
    fun τ e => (h.others τ e).upd hG grow late hit, ⟨h.inv.sentDealt, h.inv.gotH, h.inv.dealOk, h.inv.planOk, h.inv.tableOk, h.inv.v3Keys⟩,
    ⟨h.votes.v1, h.votes.v3, h.votes.tabs, h.votes.keys, h.votes.tabled⟩, fun k e => ?_, h.kf, h.nd, h.pd, h.tf, h.lf,
    fun e => ?_, fun e => ⟨(h.sf e).locks, (h.sf e).rows, (h.sf e).inbox, (h.sf e).decoded⟩⟩
  · obtain ⟨π, i0, y, key, h1, h2, h3, h4, h5, h6, h7, h8, pads, ht, hp⟩ := h.kd k e
    refine ⟨π, i0, y, key, h1, h2, h3, h4, h5, h6, h7, h8, pads, ht, fun i => ?_⟩
    rcases hp i with ⟨op, e1⟩ | e1 | ⟨hc, hn⟩
    · exact .inl ⟨op, grow _ _ e1⟩
    · exact .inr (.inl (late e1))
    · by_cases hx : ∃ op pad', o (.commit (κ, π.place (.inl k) i) op) =
          some (π.deal.cm (π.place (.inl k) i).1 (π.place (.inl k) i).2, pad')
      · obtain ⟨op, pad', e1⟩ := hx
        refine .inr (.inl (hit _ _ ?_ e1 ?_))
        · rcases e0 : σ.L.own (.commit (κ, π.place (.inl k) i) op) with _ | v
          · rfl
          · exact absurd (e0.trans (congrArg some (Option.some.inj ((grow _ _ e0).symm.trans e1)))) (hn op pad')
        · obtain ⟨ok, okd, hd⟩ := h.inv.plan_facts hG h1
          obtain ⟨l, hl, t, e2, e3⟩ := h.inv.counted_got hG hd ((layout G hG π ok okd (.inl k) trivial).2 i).1
          exact decide_eq_true ⟨hc, l, hl, t, e2, by rw [e3]; rfl⟩
      · exact .inr (.inr ⟨hc, fun op pad' e1 => hx ⟨op, pad', e1⟩⟩)
  · obtain ⟨d, φ, ρ, w⟩ := h.sd e
    exact ⟨d, φ, ρ, w.held, w.locks, w.honest, w.corrupt, w.inbox, w.rows⟩

/-- A value that the lazy game's table holds is the reduction's answer, with no change. -/
theorem runR_ask_some (h : Tabs m.ex σ) (hex : ∀ z, ¬ m.ex z) {z : Point G} (hz : isCoins z = false) {v : z.Ans}
    (e : σ.tab z = some v) : runR a (ask z) σ.R (σ.VS, σ.TV) = PMF.pure ((v, σ.R), σ.VS, σ.TV) := by
  rcases point_cases z hz with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨ea, ho | hr⟩
  · rw [tab_base id, h.h] at e
    rw [runR_ask_h, roV_some e, PMF.pure_map]
  · rw [tab_base id, h.g] at e
    rw [runR_ask_g, roV_some e, PMF.pure_map]
  · rw [tab_own ho, h.own z ho (hex z)] at e
    rw [ea, runR_ownRead_some _ _ _ e]
  · rw [tab_base hr.not_own, h.rest z hr] at e
    rw [ea, runR_ownRead_some _ _ _ e]
/-- A value that the lazy game's table holds is its answer, with no change. -/
theorem runL_lRead_tab {z : Point G} {v : z.Ans} (e : σ.tab z = some v) :
    runL (lRead z) σ.L σ.TL = PMF.pure ((v, σ.L), σ.TL) := by
  by_cases hz : z.Own
  · rw [tab_own hz] at e; exact runL_lRead_some _ _ hz e
  · rw [tab_base hz] at e; rw [runL_lRead_base _ _ hz, roL_some e, PMF.pure_map]

/-- **One read.** -/
theorem both_read (hG : G.Valid) (h : Link κ m σ) (hex : ∀ z, ¬ m.ex z) (z : Point G) (hz : isCoins z = false) :
    Both a σ (lRead z) (ask z) fun x y σ' => x = y ∧ Link κ m σ' ∧ Reads σ σ' ∧ σ'.tab z = some x := by
  unfold Both
  rcases e : σ.tab z with _ | v
  swap
  · rw [runL_lRead_tab e, runR_ask_some h.tabs hex hz e]
    exact Cpl.pure ⟨rfl, h, Reads.refl σ, e⟩
  rcases point_cases z hz with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨ea, ho | hr⟩
  · rw [tab_base id] at e
    have e' : σ.TV (.h x) = none := (h.tabs.h x).symm.trans e
    rw [runL_lRead_base _ _ id, runR_ask_h, roL_none e, roV_none e', PMF.map_comp, PMF.map_comp]
    refine Cpl.map (Cpl.mono (Coupled.refl _) ?_)
    rintro v _ rfl
    refine ⟨rfl, Link.upd (o := σ.L.own) (lh := σ.L.lateHit) (o' := σ.R.l.own) hG h ⟨fun x' => ?_, fun y => ?_, h.tabs.own,
      fun z' hz' => ?_⟩ (h.fresh.update id rfl _) (fun _ _ e => e) id (fun _ _ e1 e2 => by simp [e1] at e2),
      ⟨rfl, rfl, rfl, fun _ _ e => e, fun _ _ e => e, update_keeps e v, update_keeps e' v, id⟩, ?_⟩
    · show update σ.TL (.h x) (some v) (.h x') = update σ.TV (.h x) (some v) (.h x')
      by_cases hx : x' = x
      · subst hx; rw [update_self, update_self]
      · rw [update_of_ne (by simpa using hx), update_of_ne (by simpa using hx)]; exact h.tabs.h x'
    · show update σ.TL (.h x) (some v) (.g y) = update σ.TV (.h x) (some v) (.g y)
      rw [update_of_ne (by simp), update_of_ne (by simp)]; exact h.tabs.g y
    · show update σ.TL (.h x) (some v) z' = σ.R.l.own z'
      rw [update_of_ne (by rintro rfl; exact hz')]; exact h.tabs.rest z' hz'
    · rw [tab_base id]; exact update_self (Point.h x) (some v) σ.TL
  · rw [tab_base id] at e
    have e' : σ.TV (.g y) = none := (h.tabs.g y).symm.trans e
    rw [runL_lRead_base _ _ id, runR_ask_g, roL_none e, roV_none e', PMF.map_comp, PMF.map_comp]
    refine Cpl.map (Cpl.mono (Coupled.refl _) ?_)
    rintro v _ rfl
    refine ⟨rfl, Link.upd (o := σ.L.own) (lh := σ.L.lateHit) (o' := σ.R.l.own) hG h ⟨fun x' => ?_, fun y' => ?_, h.tabs.own,
      fun z' hz' => ?_⟩ (h.fresh.update id rfl _) (fun _ _ e => e) id (fun _ _ e1 e2 => by simp [e1] at e2),
      ⟨rfl, rfl, rfl, fun _ _ e => e, fun _ _ e => e, update_keeps e v, update_keeps e' v, id⟩, ?_⟩
    · show update σ.TL (.g y) (some v) (.h x') = update σ.TV (.g y) (some v) (.h x')
      rw [update_of_ne (by simp), update_of_ne (by simp)]; exact h.tabs.h x'
    · show update σ.TL (.g y) (some v) (.g y') = update σ.TV (.g y) (some v) (.g y')
      by_cases hy : y' = y
      · subst hy; rw [update_self, update_self]
      · rw [update_of_ne (by simpa using hy), update_of_ne (by simpa using hy)]; exact h.tabs.g y'
    · show update σ.TL (.g y) (some v) z' = σ.R.l.own z'
      rw [update_of_ne (by rintro rfl; exact hz')]; exact h.tabs.rest z' hz'
    · rw [tab_base id]; exact update_self (Point.g y) (some v) σ.TL
  · rw [tab_own ho] at e
    have e' : σ.R.l.own z = none := (h.tabs.own z ho (hex z)).symm.trans e
    rw [ea, runL_lRead_none _ _ ho e, runR_ownRead_none _ _ _ e']
    refine Cpl.map (Cpl.mono (Coupled.refl _) ?_)
    rintro v _ rfl
    refine ⟨rfl, Link.upd (TL := σ.TL) (TV := σ.TV) hG h ⟨h.tabs.h, h.tabs.g, fun z' hz' hx => ?_, fun z' hz' => ?_⟩ h.fresh
      (update_keeps e v) (fun e1 => by simp [e1]) (fun z' v' e1 e2 e3 => ?_),
      ⟨rfl, rfl, rfl, update_keeps e v, update_keeps e' v, fun _ _ e => e, fun _ _ e => e, fun e1 => by simp [e1]⟩, ?_⟩
    · show update σ.L.own z (some v) z' = update σ.R.l.own z (some v) z'
      by_cases hy : z' = z
      · subst hy; rw [update_self, update_self]
      · rw [update_of_ne hy, update_of_ne hy]; exact h.tabs.own z' hz' hx
    · show σ.TL z' = update σ.R.l.own z (some v) z'
      rw [update_of_ne (by rintro rfl; exact hz'.not_own ho)]; exact h.tabs.rest z' hz'
    · by_cases hy : z' = z
      · subst hy
        rw [update_self] at e2
        obtain rfl := Option.some.inj e2
        simp [e3]
      · rw [update_of_ne hy, e1] at e2; simp at e2
    · rw [tab_own ho]; exact update_self z (some v) σ.L.own
  · rw [tab_base hr.not_own] at e
    have e' : σ.R.l.own z = none := (h.tabs.rest z hr).symm.trans e
    rw [ea, runL_lRead_base _ _ hr.not_own, roL_none e, PMF.map_comp, runR_ownRead_none _ _ _ e']
    refine Cpl.map (Cpl.mono (Coupled.refl _) ?_)
    rintro v _ rfl
    refine ⟨rfl, Link.upd (o := σ.L.own) (lh := σ.L.lateHit) (TV := σ.TV) hG h ⟨fun x' => ?_, fun y' => ?_,
      fun z' hz' hx => ?_, fun z' hz' => ?_⟩ (h.fresh.update hr.not_own hz _) (fun _ _ e => e) id
      (fun _ _ e1 e2 => by simp [e1] at e2),
      ⟨rfl, rfl, rfl, fun _ _ e => e, update_keeps e' v, update_keeps e v, fun _ _ e => e, id⟩, ?_⟩
    · show update σ.TL z (some v) (.h x') = σ.TV (.h x')
      rw [update_of_ne (by rintro rfl; exact hr)]; exact h.tabs.h x'
    · show update σ.TL z (some v) (.g y') = σ.TV (.g y')
      rw [update_of_ne (by rintro rfl; exact hr)]; exact h.tabs.g y'
    · show σ.L.own z' = update σ.R.l.own z (some v) z'
      rw [update_of_ne (by rintro rfl; exact hr.not_own hz')]; exact h.tabs.own z' hz' hx
    · show update σ.TL z (some v) z' = update σ.R.l.own z (some v) z'
      by_cases hy : z' = z
      · subst hy; rw [update_self, update_self]
      · rw [update_of_ne hy, update_of_ne hy]; exact h.tabs.rest z' hz'
    · rw [tab_base hr.not_own]; exact update_self z (some v) σ.TL

/-! ## Programs -/
theorem lRun_bind (p : O G α) (f : α → O G β) : lRun (p >>= f) = lRun p >>= fun x => lRun (f x) :=
  funext fun st => serve_seq _ p f st
theorem lRun_pure (x : α) : lRun (pure x : O G α) = pure x := rfl
theorem lRun_read {z : Point G} (hz : isCoins z = false) : lRun (read z) = lRead z := by
  funext st
  refine (serve_call _ z st).trans ?_
  cases z <;> first | rfl | simp [isCoins] at hz
theorem runO_bind (p : O G α) (f : α → O G β) : runO (p >>= f) = runO p >>= fun x => runO (f x) :=
  funext fun st => serve_seq _ p f st
theorem runO_pure (x : α) : runO (pure x : O G α) = pure x := rfl
theorem runO_read (z : Point G) : runO (read z) = ask z := funext fun st => serve_call _ z st
theorem isCoins_of_calls {z : Point G} {k : z.Ans → O G α} (hp : (Prog.ask z k).Calls isCoins 0) :
    isCoins z = false ∧ ∀ v, (k v).Calls isCoins 0 := by
  obtain ⟨h1, h2⟩ := hp
  have hz : isCoins z = false := by revert h1; cases isCoins z <;> simp
  exact ⟨hz, fun v => by simpa using h2 v⟩
/-- **A program that does not read the coins.** -/
theorem both_run (hG : G.Valid) (h : Link κ m σ) (hex : ∀ z, ¬ m.ex z) (p : O G α) (hp : p.Calls isCoins 0) :
    Both a σ (lRun p) (runO p) fun x y σ' => x = y ∧ Link κ m σ' ∧ Reads σ σ' ∧ (NoDraw p → Eval σ'.tab p x) := by
  induction p generalizing σ with
  | ret x => exact Both.pure ⟨rfl, h, Reads.refl σ, fun _ => rfl⟩
  | draw μ k ih =>
    exact Cpl.bind_same μ fun b => Cpl.mono (ih b h (hp b)) fun _ _ r => ⟨r.1, r.2.1, r.2.2.1, fun e => e.elim⟩
  | ask z k ih =>
    obtain ⟨hz, hk⟩ := isCoins_of_calls hp
    show Both a σ (lRun (read z >>= k)) (runO (read z >>= k)) _
    rw [lRun_bind, runO_bind, lRun_read hz, runO_read]
    refine (both_read hG h hex z hz).bind ?_
    rintro x _ σ' ⟨rfl, h', r, e⟩
    exact (ih x h' (hk x)).mono fun y y' σ'' r' =>
      ⟨r'.1, r'.2.1, r.trans r'.2.2.1, fun nd => ⟨x, r'.2.2.1.tab z x e, r'.2.2.2 (nd x)⟩⟩
/-- A program that has run once runs again under the reduction with no change. -/
theorem runR_runO_eval (h : Link κ m σ) (hex : ∀ z, ¬ m.ex z) {p : O G α} (hp : p.Calls isCoins 0) {x : α}
    (he : Eval σ.tab p x) : runR a (runO p) σ.R (σ.VS, σ.TV) = PMF.pure ((x, σ.R), σ.VS, σ.TV) := by
  induction p with
  | ret y => cases (show y = x from he); rfl
  | draw μ k ih => exact he.elim
  | ask z k ih =>
    obtain ⟨hz, hk⟩ := isCoins_of_calls hp
    obtain ⟨v, e, he⟩ := he
    show runR a (runO (read z >>= k)) _ _ = _
    rw [runO_bind, runO_read, runR_bind, runR_ask_some h.tabs hex hz e, PMF.pure_bind]
    exact ih v (hk v) he

/-- The views game's oracles among the preparation's. -/
def emb : (z : Views.Point G.views) → O G z.Ans
  | .h x => read (.h x)
  | .g z => read (.g z)
theorem calls_emb (p : Views.O G.views α) : (p.via (emb (G := G))).Calls isCoins 0 := by
  induction p with
  | ret x => trivial
  | draw μ k ih => exact ih
  | ask z k ih => cases z <;> exact ⟨le_rfl, ih⟩
/-- Under the reduction, a program on the views game's oracles runs as it does in the views game. -/
theorem runR_runO_emb (p : Views.O G.views α) (R : Sim G) (VS : Views.State G.views) (TV : TabV G) :
    runR a (runO (p.via emb)) R (VS, TV) = (lawWith roV p TV).map fun r => ((r.1, R), VS, r.2) := by
  induction p generalizing TV with
  | ret x => exact (PMF.pure_map (fun r : α × TabV G => ((r.1, R), VS, r.2)) (x, TV)).symm
  | draw μ k ih =>
    show μ.bind (fun b => runR a (runO ((k b).via emb)) R (VS, TV)) = PMF.map _ (μ.bind fun b => lawWith roV (k b) TV)
    simp only [ih, PMF.map_bind]
  | ask z k ih =>
    cases z with
    | h x =>
      show runR a (runO (read (.h x) >>= fun r => (k r).via emb)) R (VS, TV) =
        PMF.map _ ((roV (.h x) TV).bind fun r => lawWith roV (k r.1) r.2)
      rw [runO_bind, runO_read, runR_bind, runR_ask_h, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2)
    | g y =>
      show runR a (runO (read (.g y) >>= fun r => (k r).via emb)) R (VS, TV) =
        PMF.map _ ((roV (.g y) TV).bind fun r => lawWith roV (k r.1) r.2)
      rw [runO_bind, runO_read, runR_bind, runR_ask_g, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih r.1 r.2)
end Freshet.Dealing.LazyViews
