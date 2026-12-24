import Stateless.Steps.Proof.Realizes.HopTied
/-! # Single steps of the ideal tables, and programs that call the oracles alone

The ideal tables only grow, so a dead state stays dead. A program that calls the oracles alone gets the same answers on both
sides, unless it names the salt of a hidden view or chain (`pub_tied`). -/
noncomputable section
namespace Stateless.Steps.Ops.Hop
open Classical Function Common
open scoped ENNReal
open Nunatak.Engine (B32 B64)
open Nunatak.Engine.Tools (replay Extends extends_refl extends_trans replayGrows replayRecords extends_ro)

variable {P : Setup} {α : Type} (Cl : Table P → B64 → Inst P → Prop)

/-! ## Single steps -/
/-- The tables after a step at `x` that gave `v` and left the main table `T`. -/
abbrev after (β : Tabs P) (x : Pt P) (v : Pt.Reply P x) (T : Table P) : Tabs P :=
  { β with T := T, bad := β.bad ∨ Dup β.T x v ∨ ¬ Safe Cl T }
theorem lawWith_pt (x : Pt P) (β : Tabs P) : lawWith (base Cl) (pt x) β =
    (lawWith (ro (Pt.law P)) x.step β.T).map fun r => (r.1, after Cl β x r.1 r.2) := lawWith_call ..
theorem lawWith_cell (x : Cell P) (β : Tabs P) : lawWith (base Cl) (cell x) β =
    (ro (Cell.law P) x β.C).map fun r => (r.1, { β with C := r.2 }) := lawWith_call ..
theorem pt_new {x : Pt P} (hx : x.step = call x) {β : Tabs P} (h : β.T x = none) : lawWith (base Cl) (pt x) β =
    (Pt.law P x).map fun v => (v, after Cl β x v (put β.T x v)) := by
  rw [lawWith_pt, hx, lawWith_call, ro_new _ h, PMF.map_comp]; rfl
theorem pt_old {x : Pt P} (hx : x.step = call x) {β : Tabs P} {v : Pt.Reply P x} (h : β.T x = some v) :
    lawWith (base Cl) (pt x) β = .pure (v, after Cl β x v β.T) := by
  rw [lawWith_pt, hx, lawWith_call, ro_some _ h, PMF.pure_map]
theorem cell_new {x : Cell P} {β : Tabs P} (h : β.C x = none) : lawWith (base Cl) (cell x) β =
    (Cell.law P x).map fun v => (v, { β with C := put β.C x v }) := by
  rw [lawWith_cell, ro_new _ h, PMF.map_comp]; rfl
theorem cell_old {x : Cell P} {β : Tabs P} {v : Cell.Reply P x} (h : β.C x = some v) :
    lawWith (base Cl) (cell x) β = .pure (v, β) := by
  rw [lawWith_cell, ro_some _ h, PMF.pure_map]
theorem noDraw_along {Q : Type} {R : Q → Type} {k : (x : Call P) → Prog Q R (Call.Reply P x)} (hk : ∀ x, NoDraw (k x)) (x : Call P) :
    NoDraw (along k x) := by
  cases x
  case start => exact noDraw_bind (hk _) fun _ => noDraw_bind (hk _) fun _ => trivial
  case chain => exact noDraw_bind (hk _) fun _ => noDraw_bind (hk _) fun _ => trivial
  all_goals exact hk _
theorem replay_along {Q : Type} {R : Q → Type} {k : (x : Call P) → Prog Q R (Call.Reply P x)} {T : Tab R} {x : Call P}
    {v : Call.Reply P x} (h : replay T (along k x) = some v) : replay T (k x) = some v := by
  cases x
  case start | chain =>
    obtain ⟨a, ha, h⟩ := replay_bind_some.1 h
    obtain ⟨b, -, h⟩ := replay_bind_some.1 h
    exact ha.trans h
  all_goals exact h
/-- After a step the main table holds its value. -/
theorem step_at {x : Pt P} {T : Table P} {r} (hr : r ∈ (lawWith (ro (Pt.law P)) x.step T).support) : r.2 x = some r.1 := by
  cases x
  case pub x =>
    have := replayRecords _ (along (fun x => call (R := Pt.Reply P) (.pub x)) x) T
      (noDraw_along (fun x => noDraw_call (Pt.pub x)) x) r hr
    simpa using replay_along this
  case hs VP i =>
    obtain ⟨a, ha, h⟩ := replay_bind_some.1 (replayRecords _ _ T (noDraw_bind (noDraw_call _) fun _ => by
      split_ifs <;> exact noDraw_bind (noDraw_call _) fun _ => trivial) r hr)
    rw [replay_call] at ha
    split_ifs at h <;> obtain ⟨b, -, h⟩ := replay_bind_some.1 h <;> exact ha.trans h
  all_goals exact ro_at (Pt.law P) (by rwa [Pt.step, lawWith_call] at hr; all_goals simp)
theorem pt_at {x : Pt P} {β : Tabs P} {r} (hr : r ∈ (lawWith (base Cl) (pt x) β).support) : r.2.T x = some r.1 := by
  rw [lawWith_pt, PMF.mem_support_map_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  exact step_at ha

/-! ## Growth -/
/-- The tables grow, and a mark stays. -/
structure TabsLe (β β' : Tabs P) : Prop where (T : Extends β.T β'.T) (C : Extends β.C β'.C) (bad : β.bad → β'.bad)
theorem TabsLe.refl (β : Tabs P) : TabsLe β β := ⟨extends_refl _, extends_refl _, id⟩
theorem TabsLe.trans {β β' β'' : Tabs P} (a : TabsLe β β') (b : TabsLe β' β'') : TabsLe β β'' :=
  ⟨extends_trans a.T b.T, extends_trans a.C b.C, b.bad ∘ a.bad⟩
theorem base_le (p : OnBase P α) (β : Tabs P) : ∀ r ∈ (lawWith (base Cl) p β).support, TabsLe β r.2 := by
  refine lawWith_inv (Inv := TabsLe β) (fun x β' h r hr => h.trans ?_) p (.refl β)
  rcases x with x | V | x <;> obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exacts [⟨replayGrows _ _ _ a ha, extends_refl _, .inl⟩, ⟨extends_refl _, extends_refl _, id⟩, ⟨extends_refl _, extends_ro _ ha, id⟩]
/-- What the ideal answers keep grows. -/
structure Mem.Le (g g' : Mem P) : Prop where
  clash : g.2.clash → g'.2.clash
  names : Salts.Le g.1.names g'.1.names
  etas : ∀ V η, g.1.etas V = some η → g'.1.etas V = some η
  tests : ∀ x ∈ g.1.tests, x ∈ g'.1.tests
  etaTests : ∀ x ∈ g.1.etaTests, x ∈ g'.1.etaTests
theorem Mem.Le.refl (g : Mem P) : g.Le g := ⟨id, fun _ _ => id, fun _ _ => id, fun _ => id, fun _ => id⟩
theorem Mem.Le.trans {g g' g'' : Mem P} (a : g.Le g') (b : g'.Le g'') : g.Le g'' :=
  ⟨b.clash ∘ a.clash, fun n m => b.names n m ∘ a.names n m, fun V η => b.etas V η ∘ a.etas V η, fun x => b.tests x ∘ a.tests x,
    fun x => b.etaTests x ∘ a.etaTests x⟩
theorem hit_mono {L L' : Log P} {T T' : Table P} {C C' : Tab (Cell.Reply P)} (h : Hit L T C) (hN : Salts.Le L.names L'.names)
    (hT : Extends T T') (hC : Extends C C') : Hit L' T' C' := by
  obtain ⟨s, nm, hs, ⟨y, V, sh, e, h⟩ | ⟨VP, e, h⟩ | ⟨h', m, VP, i, e, h₁, h⟩⟩ := h
  exacts [⟨s, nm, hC _ _ hs, .inl ⟨y, V, sh, ne_none_of_extends hT e, hN _ _ h⟩⟩,
    ⟨s, nm, hC _ _ hs, .inr (.inl ⟨VP, ne_none_of_extends hT e, hN _ _ h⟩)⟩,
    ⟨s, nm, hC _ _ hs, .inr (.inr ⟨h', m, VP, i, ne_none_of_extends hT e, hT _ _ h₁, hN _ _ h⟩)⟩]
/-- **A dead state stays dead.** -/
theorem dead_mono {g g' : Mem P} {β β' : Tabs P} (a : g.Le g') (b : TabsLe β β') (h : St.Dead (g, β)) : St.Dead (g', β') := by
  rcases h with h | h | h | ⟨x, hx, h⟩ | ⟨x, hx, η, t, Δ, h₁, h₂, h₃, h₄⟩
  exacts [.inl (a.clash h), .inr (.inl (b.bad h)), .inr (.inr (.inl (hit_mono h a.names b.T b.C))),
    .inr (.inr (.inr (.inl ⟨x, a.tests x hx, b.C _ _ h⟩))),
    .inr (.inr (.inr (.inr ⟨x, a.etaTests x hx, η, t, Δ, a.etas _ _ h₁, b.T _ _ h₂, b.C _ _ h₃, h₄⟩)))]

/-! ## Programs on the oracles alone -/
/-- A program that calls the oracles alone. -/
abbrev OnCalls (P : Setup) := Prog (Call P) (Call.Reply P)
/-- The oracles, with the coins of a chain drawn along with its hashes. -/
def pubHost (x : Call P) (U : CTab P) : PMF (Call.Reply P x × CTab P) := lawWith (ro (Call.law P)) (along call x) U
theorem along_via {Q : Type} {R : Q → Type} (k : (x : Call P) → Prog Q R (Call.Reply P x)) (x : Call P) :
    (along call x).via k = along k x := by cases x <;> simp [along]
theorem pubOf_call (T : PTab P) (x : Call P) (v : Call.Reply P x) : pubOf (put T (.inl x) v) = put (pubOf T) x v := by
  funext y
  by_cases e : y = x
  · subst e; simp [pubOf]
  · rw [put_ne _ e]; exact put_ne _ (by simpa using e) _
theorem pubOf_draw (T : PTab P) (d : Draw P) (v : Draw.Reply P d) : pubOf (put T (.inr d) v) = pubOf T :=
  funext fun _ => put_ne _ (by simp) _
/-- Under `ahead`, such a program reads and writes the oracles' part of the table alone. -/
theorem plain_pub (q : OnCalls P α) (T : PTab P) :
    (lawWith (ro (Plain.law P)) (q.via (along plainRo)) T).map (fun r => (r.1, pubOf r.2)) = lawWith pubHost q (pubOf T) := by
  have one (q : OnCalls P α) : (lawWith (ro (Plain.law P)) (q.via plainRo) T).map (fun r => (r.1, pubOf r.2)) =
      lawWith (ro (Call.law P)) q (pubOf T) := by
    rw [lawWith_via]
    refine lawWith_abs pubOf (fun x T => ?_) q T
    rw [plainRo, lawWith_call]
    cases e : T (.inl x) with
    | none => rw [ro_new _ e, ro_new (T := pubOf T) _ e, PMF.map_comp]; simp only [← pubOf_call]; rfl
    | some v => rw [ro_some _ e, ro_some (T := pubOf T) _ e, PMF.pure_map]
  have := one (q.via (along call))
  rwa [via_via, lawWith_via (g := ro (Call.law P)), funext (along_via plainRo)] at this
theorem plain_in {A : Rec P → Prop} (q : OnCalls P α) (T : PTab P) :
    ∀ r ∈ (lawWith (ro (Plain.law P)) (q.via (along plainRo)) T).support, InPlain A T r.2 := by
  rw [← funext (along_via plainRo), ← via_via, lawWith_via]
  refine lawWith_inv (Inv := InPlain A T) (fun x T' h r hr => h.trans ?_) _ (.refl T)
  rw [plainRo, lawWith_call] at hr
  exact ⟨extends_ro _ hr, fun d _ => ro_off _ hr (by simp)⟩
theorem pub_in {A : Rec P → Prop} (q : OnCalls P α) (β : Tabs P) :
    ∀ r ∈ (lawWith (base Cl) (q.via pub) β).support, InTabs A β r.2 := by
  rw [lawWith_via]
  refine lawWith_inv (Inv := InTabs A β) (fun x β' h r hr => h.trans ?_) _ (.refl β)
  rw [pub, lawWith_pt, PMF.mem_support_map_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  refine ⟨replayGrows _ _ _ a ha, extends_refl _, fun y _ e _ => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [Pt.step, ← along_via, lawWith_via] at ha
  refine lawWith_inv (Inv := fun T : Table P => T y = β'.T y) (fun z T h r hr => Eq.trans ?_ h) _ rfl a ha
  rw [lawWith_call] at hr
  exact ro_off _ hr (by rintro rfl; exact nomatch e)
/-- One call that is not covered. -/
theorem ro_pub {N : Salts} {U : CTab P} {T : Table P} {C : Tab (Cell.Reply P)} (h : Pub N U T C) {x : Call P}
    (hx : ¬ Covered N T C x) :
    Cp (fun r r' => r.1 = r'.1 ∧ Pub N r.2 r'.2 C) (ro (Call.law P) x U) (ro (Pt.law P) (.pub x) T) := by
  cases e : T (.pub x) with
  | some v => rw [ro_some _ e, ro_some _ ((h x hx).trans e)]; exact Coupled.pure ⟨rfl, h⟩
  | none =>
    rw [ro_new _ e, ro_new _ ((h x hx).trans e)]
    refine Cp.maps _ fun v => ⟨rfl, fun y hy => ?_⟩
    by_cases c : y = x
    · subst c; simp
    · show put U x v y = put T (.pub x) v (.pub y)
      rw [put_ne _ c, put_ne _ (by simpa using c)]
      exact h y fun k => hy (k.mono (fun _ _ => id) (extends_put e v) (extends_refl _))
theorem not_covered_weights {N : Salts} {T : Table P} {C : Tab (Cell.Reply P)} (VP h : B64) : ¬ Covered N T C (.weights VP h) := by
  simp [Covered]
theorem not_covered_point {N : Salts} {T : Table P} {C : Tab (Cell.Reply P)} (h : B64) : ¬ Covered N T C (.point h) := by
  simp [Covered]
theorem step_pub {N : Salts} {U : CTab P} {T : Table P} {C : Tab (Cell.Reply P)} (h : Pub N U T C) {x : Call P}
    (hx : ¬ Covered N T C x) :
    Cp (fun r r' => r.1 = r'.1 ∧ Pub N r.2 r'.2 C) (pubHost x U) (lawWith (ro (Pt.law P)) (Pt.pub x).step T) := by
  unfold pubHost Pt.step
  cases x
  case start s VP =>
    refine (ro_pub h hx).bind fun r _ r' _ e => ?_
    rw [e.1]
    exact (ro_pub e.2 (not_covered_weights _ _)).bind fun _ _ _ _ e' => Coupled.pure ⟨rfl, e'.2⟩
  case chain s h' m =>
    refine (ro_pub h hx).bind fun r _ r' _ e => ?_
    rw [e.1]
    exact (ro_pub e.2 (not_covered_point _)).bind fun _ _ _ _ e' => Coupled.pure ⟨rfl, e'.2⟩
  all_goals simpa only [along, lawWith_call] using ro_pub h hx
/-- **Equal answers until a hidden salt is named.** -/
theorem pub_run (L : Log P) (q : OnCalls P α) {U : CTab P} {β : Tabs P} (h : Pub L.names U β.T β.C) :
    Cp (fun r r' => Hit L r'.2.T r'.2.C ∨ (r.1 = r'.1 ∧ Pub L.names r.2 r'.2.T r'.2.C)) (lawWith pubHost q U)
      (lawWith (base Cl) (q.via pub) β) := by
  rw [lawWith_via]
  refine Cp.untilDead (Inv := fun U (β : Tabs P) => Pub L.names U β.T β.C) (Dead := fun β => Hit L β.T β.C)
    (fun x β h r hr => hit_mono h (fun _ _ => id) (base_le Cl _ β r hr).T (base_le Cl _ β r hr).C) (fun x U β h => ?_) q h
  by_cases hx : Covered L.names β.T β.C x
  · refine Cp.right _ fun r hr _ => .inl (hit_of_covered
      (hx.mono (fun _ _ => id) (base_le Cl _ β r hr).T (base_le Cl _ β r hr).C) ?_)
    rw [pt_at Cl hr]; simp
  · rw [pub, lawWith_pt]
    exact Cp.map_right ((step_pub h hx).imp fun _ _ e => .inr e)
/-- The same under `ahead`. -/
theorem pub_plain (L : Log P) (q : OnCalls P α) {T : PTab P} {β : Tabs P} (h : Pub L.names (pubOf T) β.T β.C) :
    Cp (fun r r' => Hit L r'.2.T r'.2.C ∨ (r.1 = r'.1 ∧ Pub L.names (pubOf r.2) r'.2.T r'.2.C))
      (lawWith (ro (Plain.law P)) (q.via (along plainRo)) T) (lawWith (base Cl) (q.via pub) β) := by
  have := pub_run Cl L q h
  rw [← plain_pub] at this
  exact this.of_map_left
theorem pub_tied {J : Party} {held : Held P} (q : OnCalls P α) {T : PTab P} {g : Mem P} {β : Tabs P} (h : Tied J held T (g, β)) :
    Cp (fun r r' => St.Dead (g, r'.2) ∨ (r.1 = r'.1 ∧ Tied J held r.2 (g, r'.2)))
      (lawWith (ro (Plain.law P)) (q.via (along plainRo)) T) (lawWith (base Cl) (q.via pub) β) :=
  (pub_plain Cl g.1 q h.pub).weaken fun r hr r' hr' e => e.imp (fun e => .inr (.inr (.inl e))) fun e =>
    ⟨e.1, h.step (A := fun _ => False) (plain_in q T r hr) (pub_in Cl q β r' hr') (.refl g) e.2 fun _ => False.elim⟩
end Stateless.Steps.Ops.Hop
