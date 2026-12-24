import Seed.Proof.SessionDigestsTame
/-! # Outside Collide, signed posts and contexts are read back from their digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} {Dg : Type} [Fintype Pr]
  [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y]
  {c : Code w Dg} {h : In w Dg → Dg} {z : w.Draws Y} {L : Finset (In w Dg)} {J : Finset Dg} {σ : w.State}
  {π ρ : Pr} {N B : ℕ} {ε η : ℝ}

/-- All that the lemmas below ask of a state and of the final dictionary. -/
structure Lite (c : Code w Dg) (h : In w Dg → Dg) (z : w.Draws Y) (L : Finset (In w Dg)) (J : Finset Dg)
    (σ : w.State) : Prop where
  zero : ∀ s, (0 : F) ∉ p.committee s
  point : ∀ π, w.point π ∈ p.committee (w.attempt π)
  inv : Inv z σ
  mem : ∀ π, Covers c h z L J π (σ.mem π)
structure Scene (c : Code w Dg) (h : In w Dg → Dg) (z : w.Draws Y) (L : Finset (In w Dg)) (J : Finset Dg)
    (σ : w.State) : Prop extends Lite c h z L J σ where
  clear : Clear h L J
theorem Lite.rank3 (sc : Lite c h z L J σ) {i a} (e : (σ.mem π).held i = some a) : 3 ≤ (σ.mem π).rank :=
  by_contra fun hn => by rw [(sc.inv.good π).held0 (by omega)] at e; cases e
theorem Lite.neat (sc : Lite c h z L J σ) (π : Pr) : Neat (w.attempt π) (σ.mem π) := by
  have h1 : ∀ i d o, (σ.mem π).held i = some (d, o) → i ∈ p.committee (w.attempt π) ∧ d.1 0 = none := fun i d o e =>
    ⟨(mem_filter.1 ((sc.inv.good π).held i d o e).1).1, ((sc.mem π).held i d o e).1.zero (sc.zero _)⟩
  exact ⟨h1, fun i d e => (((sc.inv.good π).counted i d e).1).elim fun o e => h1 i d o e,
    fun j y e => (mem_filter.1 ((sc.inv.good π).files j y e).1).1⟩
variable (sc : Scene c h z L J σ)
include sc
theorem Scene.run_inj {r r' : w.τ.Run} (h1 : .run r ∈ L) (h2 : .run r' ∈ L) (e : h (.run r) = h (.run r')) : r = r' :=
  In.run.inj (sc.clear.1 h1 h2 e)
theorem Scene.up_id {s : S} {i d o} (e : (σ.mem π).held i = some (d, o)) :
    upId c h L s (dgId c h (σ.run π, i, d)) = (σ.run π, i, d) := by
  rw [dgId_neat ((sc.neat π).held i d o e).2]
  exact up_inId sc.zero sc.clear ((sc.mem π).run (by have := sc.rank3 e; omega)).1 ((sc.mem π).held i d o e).1
    ((sc.mem π).held i d o e).2
theorem Scene.held_inj {i d o d' o'} (e : (σ.mem π).held i = some (d, o)) (e' : (σ.mem ρ).held i = some (d', o'))
    (hs : w.attempt π = w.attempt ρ) (a : dgD c h (w.attempt π) d = dgD c h (w.attempt π) d') : d = d' := by
  have h1 := ((sc.mem π).held i d o e).1.up_dg sc.clear
  have h2 := ((sc.mem ρ).held i d' o' e').1.up_dg sc.clear
  rw [← hs, ← show dgHdr c h _ d.1 = dgHdr c h _ d'.1 from congrArg Prod.fst a, h1] at h2
  exact Prod.ext h2 (congrArg Prod.snd a :)
theorem Scene.counted_inj (h1 : 5 ≤ (σ.mem π).rank) (h2 : 5 ≤ (σ.mem ρ).rank)
    (e : h (inCounted c h (countedCtx w.plan (w.env z π) (σ.mem π))) =
      h (inCounted c h (countedCtx w.plan (w.env z ρ) (σ.mem ρ)))) :
    countedCtx w.plan (w.env z π) (σ.mem π) = countedCtx w.plan (w.env z ρ) (σ.mem ρ) := by
  have e := sc.clear.1 ((sc.mem π).counted h1) ((sc.mem ρ).counted h2) e
  injection e with e1 e2
  have er : σ.run π = σ.run ρ := sc.run_inj ((sc.mem π).run (by omega)).1 ((sc.mem ρ).run (by omega)).1 e1
  refine Prod.ext er (funext fun i => ?_)
  have back : ∀ π', ((if i ∈ p.committee (w.attempt π') then (((σ.mem π').counted i).map fun d => (σ.run π', i, d)).map
      (dgId c h) else none).map (upId c h L (w.attempt π))) = ((σ.mem π').counted i).map fun d => (σ.run π', i, d) :=
    fun π' => by
      cases hd : (σ.mem π').counted i with
      | none => simp
      | some d =>
        obtain ⟨o, ho⟩ := ((sc.inv.good π').counted i d hd).1
        rw [if_pos ((sc.neat π').counted i d hd).1]
        exact congrArg some (sc.up_id ho)
  exact (back π).symm.trans ((congrArg (Option.map _) (congrFun e2 i)).trans (back ρ))
theorem Scene.echoed_inj (h1 : 6 ≤ (σ.mem π).rank) (h2 : 6 ≤ (σ.mem ρ).rank)
    (e : dgEchoed c h (echoCtx w.plan (w.env z π) (σ.mem π)) = dgEchoed c h (echoCtx w.plan (w.env z ρ) (σ.mem ρ))) :
    echoCtx w.plan (w.env z π) (σ.mem π) = echoCtx w.plan (w.env z ρ) (σ.mem ρ) := by
  unfold dgEchoed at e
  split_ifs at e with a b b
  · exact Prod.ext (sc.counted_inj (by omega) (by omega) e) (a.trans b.symm)
  · cases sc.clear.1 ((sc.mem π).counted (by omega)) ((sc.mem ρ).echoed h2).1 e
  · cases sc.clear.1 ((sc.mem π).echoed h1).1 ((sc.mem ρ).counted (by omega)) e
  have e := sc.clear.1 ((sc.mem π).echoed h1).1 ((sc.mem ρ).echoed h2).1 e
  injection e with e1 e2
  have ec := sc.counted_inj (by omega) (by omega) e1
  refine Prod.ext ec (funext fun j => ?_)
  have val : ∀ π', (if j ∈ p.committee (w.attempt π') then (((σ.mem π').files j).map fun y =>
      (countedCtx w.plan (w.env z π') (σ.mem π'), j, y)).map fun y =>
        h (inFile c h (countedCtx w.plan (w.env z π') (σ.mem π')) j y.2.2) else none) =
      ((σ.mem π').files j).map fun y => h (inFile c h (countedCtx w.plan (w.env z π') (σ.mem π')) j y) := fun π' => by
    cases hd : (σ.mem π').files j with
    | none => simp
    | some y => rw [if_pos ((sc.neat π').files j y hd)]; rfl
  have e3 := (val π).symm.trans ((congrFun e2 j).trans (val ρ))
  change ((σ.mem π).files j).map _ = ((σ.mem ρ).files j).map _
  rw [ec]
  rcases h3 : (σ.mem π).files j with _ | y <;> rcases h4 : (σ.mem ρ).files j with _ | y' <;> rw [h3, h4] at e3
  · cases e3
  · cases e3
  · have := sc.clear.1 (((sc.mem π).echoed h1).2 j y h3) (((sc.mem ρ).echoed h2).2 j y' h4) (Option.some.inj e3)
    injection this with _ _ e4
    rw [e4]
omit sc in
/-- The contexts under which process π signs or reads. -/
def CtxOf (z : w.Draws Y) (σ : w.State) (π : Pr) (u : Ctx (S := S) w.τ) : Prop := u = .sid (w.attempt π) ∨
  (2 ≤ (σ.mem π).rank ∧ u = .run (σ.run π)) ∨
  (5 ≤ (σ.mem π).rank ∧ u = .counted (countedCtx w.plan (w.env z π) (σ.mem π))) ∨
  (6 ≤ (σ.mem π).rank ∧ u = .echoed (echoCtx w.plan (w.env z π) (σ.mem π)))
omit sc in
theorem ctxOf_context : CtxOf z σ π (context w.plan (w.env z π) (σ.mem π)) := by
  unfold CtxOf context Member.rank
  rcases (σ.mem π).last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> 
    simp [Step.rank, State.run, runOf, Frame.plan, Frame.env]
omit sc in
theorem Lite.ctxOf (sc : Lite c h z L J σ) {u b} (e : (ρ, u, b) ∈ σ.log) : CtxOf z σ ρ u := by
  have := sc.inv.log ρ u b e
  cases b with
  | join => exact .inl this.1
  | deal => exact .inr (.inl ⟨this.1, this.2.1⟩)
  | state => exact .inr (.inl ⟨le_trans (by decide) this.1, this.2.1⟩)
  | answer => exact .inr (.inl ⟨le_trans (by decide) this.1, this.2.1⟩)
  | file => exact .inr (.inr (.inl ⟨this.1, this.2.1⟩))
  | echo => exact .inr (.inr (.inr this))
  | coin => exact .inr (.inr (.inr ⟨le_trans (by decide) this.1, this.2.1⟩))
  | spread => exact .inr (.inr (.inr ⟨le_trans (by decide) this.1, this.2.1⟩))
  | gather => exact .inr (.inr (.inr ⟨le_trans (by decide) this.1, this.2.1⟩))
  | «show» => exact .inl this.2.1
theorem Scene.ctx_inj {u u'} (a : CtxOf z σ π u) (b : CtxOf z σ ρ u') (e : dgCtx c h u = dgCtx c h u') :
    u = u' ∧ w.attempt π = w.attempt ρ := by
  rcases a with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases b with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [dgCtx, reduceCtorEq, Ctx.sid.injEq, Ctx.run.injEq, Ctx.counted.injEq, Ctx.echoed.injEq] at e
  · exact ⟨congrArg _ e, e⟩
  · have := sc.run_inj ((sc.mem π).run a).1 ((sc.mem ρ).run b).1 e
    exact ⟨congrArg _ this, congrArg Prod.fst this⟩
  · have := sc.counted_inj a b e
    exact ⟨congrArg _ this, congrArg (·.1.1) this⟩
  · have := sc.echoed_inj a b e
    exact ⟨congrArg _ this, congrArg (·.1.1.1) this⟩
omit sc in
theorem up_dgSl {s : S} {y : F → w.τ.SliceD} (hc : Clear h L J) (h1 : ∀ j ∉ p.committee s, y j = none)
    (h2 : ∀ j ∈ p.committee s, .slice (y j) ∈ L) : upSl c h L s (dgSl c h s y) = y := by
  have val : ∀ j ∈ p.committee s, pick h L .slice (dgSl c h s y j) = some (y j) := fun j hj => by
    rw [dgSl, if_pos hj, h1 _ (c.free_out s j hj).1]
    exact pick_eq hc.1 (fun _ _ => In.slice.inj) (h2 j hj)
  funext j
  unfold upSl
  split_ifs with a b e
  · rw [val j a]; rfl
  · rw [val _ b.choose_spec.1] at e; cases e
  · exact (h1 j a).symm
  · exact (h1 j a).symm
/-- A signed body is read back from its digests. -/
theorem Scene.up_dg {u b} (e : (ρ, u, b) ∈ σ.log) (hb : ∀ t, b ≠ .show t) :
    upB c h L (w.attempt ρ) (dgB c h (w.attempt ρ) b) = b := by
  have := sc.inv.log ρ u b e
  cases b with
  | deal d =>
    obtain ⟨h1, -, rfl⟩ := this
    refine congrArg (fun t => Body.deal (t, _)) ((shaped_plain (J := J) (fun j hj => ?_)
      ((sc.mem ρ).run h1).2).up_dg sc.clear)
    exact if_neg fun a => hj (mem_filter.1 (mem_of_mem_erase a)).1
  | state x =>
    refine congrArg Body.state (funext fun i => ?_)
    rcases hx : x i with _ | ⟨b, id⟩
    · simp [hx]
    · obtain ⟨d, o, h1, rfl, -⟩ := this.2.2 i b id hx
      simp only [hx, if_pos ((sc.neat ρ).held i d o h1).1, Option.map_some, sc.up_id h1]
  | spread y =>
    obtain ⟨h1, -, g, h2, rfl⟩ := this
    split_ifs with hw
    · refine congrArg (fun t => Body.spread (some (t, _))) (up_dgSl sc.clear (fun j hj => ?_)
        ((sc.mem ρ).slices h1 g h2 hw))
      exact if_neg fun a => hj (mem_filter.1 a).1
    · rfl
  | «show» t => exact absurd rfl (hb t)
  | _ => rfl
omit sc in
theorem Lite.table (sc : Lite c h z L J σ) {t} (e : (σ.mem π).table = some t) :
    t.run = σ.run π ∧ t.s = w.attempt π ∧ .run t.run ∈ L := by
  obtain ⟨g, W, -, rfl, -⟩ := (sc.inv.good π).table t e
  have : 10 ≤ (σ.mem π).rank := (sc.inv.good π).table0.1 (by rw [e]; rfl)
  exact ⟨rfl, rfl, ((sc.mem π).run (by omega)).1⟩
end Seed.Session.Real
