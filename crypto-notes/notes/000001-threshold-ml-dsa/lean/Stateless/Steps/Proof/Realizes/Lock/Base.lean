import Stateless.Steps.Proof.Realizes.Lock.Rules
/-! # Two runs in step: the steps of the ideal answers

`RepS`, `BothS` and `SyncS` are the judgements of `Lock.State` for steps of the ideal answers, and `Sync.core` lifts them to
operations. A program on the main table and the cells with no draw (`Tabled`) runs alike from twin states, and runs again. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine.Tools (Extends extends_refl extends_trans extends_ro)
open Stateless.Sessions (Book)

variable {P : Setup} {α β γ δ : Type}

/-! ## Programs on the main table and the cells -/
/-- The program reads no stream and draws nothing. -/
def Tabled : OnBase P α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask z k => (∀ V, z ≠ .inr (.inl V)) ∧ ∀ v, Tabled (k v)
namespace Tabled
theorem pure (a : α) : Tabled (Pure.pure a : OnBase P α) := trivial
theorem bind {p : OnBase P α} {f : α → OnBase P β} (h : Tabled p) (k : ∀ a, Tabled (f a)) : Tabled (p >>= f) := by
  induction p with
  | ret a => exact k a
  | draw => exact h.elim
  | ask z c ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem map {p : OnBase P α} (h : Tabled p) (f : α → β) : Tabled (f <$> p) := h.bind fun _ => trivial
theorem pt (x : Pt P) : Tabled (Ops.pt x) := ⟨fun _ => nofun, fun _ => trivial⟩
theorem pub (x : Call P) : Tabled (Ops.pub x) := pt _
theorem cell (x : Cell P) : Tabled (Ops.cell x) := ⟨fun _ => nofun, fun _ => trivial⟩
theorem each {n : ℕ} {f : Fin n → OnBase P α} (h : ∀ i, Tabled (f i)) : Tabled (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem foldlM {f : β → α → OnBase P β} (h : ∀ b a, Tabled (f b a)) (l : List α) (b : β) : Tabled (l.foldlM f b) := by
  induction l generalizing b with
  | nil => trivial
  | cons a l ih => exact (h b a).bind ih
end Tabled

section Runs
variable {Cl : Table P → Nunatak.Engine.B64 → Inst P → Prop} {q : OnBase P α} {u u' : Tabs P} {r : α × Tabs P}
theorem mem_base_cell {x : Cell P} {r : Cell.Reply P x × Tabs P} (a : r ∈ (base Cl (.inr (.inr x)) u).support) :
    r.2.S = u.S ∧ Extends u.C r.2.C ∧ r.2.C x = some r.1 := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 a
  exact ⟨rfl, extends_ro _ hv, by simp [(mem_ro _ hv).1]⟩
/-- The cells keep their values. -/
theorem run_cells (a : r ∈ (lawWith (base Cl) q u).support) : Extends u.C r.2.C := by
  refine lawWith_inv (Inv := fun v : Tabs P => Extends u.C v.C) (fun z v l r k => extends_trans l ?_) q (extends_refl _) r a
  rcases z with x | V | x
  · rw [(mem_base_pt k).2.2.1]; exact extends_refl _
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 k; exact extends_refl _
  · exact (mem_base_cell k).2.1
theorem Tabled.keeps (h : Tabled q) (a : r ∈ (lawWith (base Cl) q u).support) : r.2.S = u.S := by
  induction q generalizing u with
  | ret v => rw [mem_lawWith_pure.1 a]
  | draw => exact h.elim
  | ask z k ih =>
    obtain ⟨y, hy, a⟩ := (PMF.mem_support_bind_iff _ _ _).1 a
    rw [ih y.1 (h.2 _) a]
    rcases z with x | V | x
    exacts [(mem_base_pt hy).2.1, absurd rfl (h.1 V), (mem_base_cell hy).1]
/-- The run does not depend on the streams. -/
theorem Tabled.streams (h : Tabled q) (u : Tabs P) (S : Nunatak.Engine.B64 → Option Planes) :
    lawWith (base Cl) q { u with S } = (lawWith (base Cl) q u).map fun r => (r.1, { r.2 with S }) := by
  induction q generalizing u with
  | ret v => simp only [lawWith, PMF.pure_map]
  | draw => exact h.elim
  | ask z k ih =>
    have e : base Cl z { u with S } = (base Cl z u).map fun r => (r.1, { r.2 with S }) := by
      rcases z with x | V | x
      · simp only [base, PMF.map_comp]; rfl
      · exact absurd rfl (h.1 V)
      · simp only [base, PMF.map_comp]; rfl
    simp only [lawWith, e, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun y => ih y.1 (h.2 _) y.2)
/-- From tables that hold those after a run, the program gives the value of that run and changes nothing. -/
theorem Tabled.again (h : Tabled q) (a : r ∈ (lawWith (base Cl) q u).support) (eT : Extends r.2.T u'.T) (eC : Extends r.2.C u'.C)
    (c : Closed u'.T) (s : Safe Cl u'.T) : lawWith (base Cl) q u' = .pure (r.1, u') := by
  induction q generalizing u with
  | ret v => rw [mem_lawWith_pure.1 a]; rfl
  | draw => exact h.elim
  | ask z k ih =>
    obtain ⟨y, hy, a⟩ := (PMF.mem_support_bind_iff _ _ _).1 a
    have e : base Cl z u' = .pure (y.1, u') := by
      rcases z with x | V | x
      · exact base_held c s (eT _ _ ((run_later a).1 _ _ (step_holds (mem_base_pt hy).1)))
      · exact absurd rfl (h.1 V)
      · simp only [base, ro_some _ (eC _ _ (run_cells a _ _ (mem_base_cell hy).2.2)), PMF.pure_map]
    simp only [lawWith, e, PMF.pure_bind]
    exact ih y.1 (h.2 _) a
end Runs

namespace Fix
variable (X : Fix P)
/-- A run of a step of the ideal answers. -/
def runS (p : Step P α) (σ : St P) : PMF (α × St P) :=
  (lawWith (base X.stated) (p.run σ.1) σ.2).map fun r => (r.1.1, r.1.2, r.2)
/-- The step gives `v` and changes nothing, from each later live state. -/
def RepS (σ : St P) (p : Step P α) (v : α) : Prop := ∀ σ', Later σ σ' → X.Live σ' → X.runS p σ' = .pure (v, σ')
/-- Two steps from two states end related by `Q`, or the second run is marked bad. -/
def BothS (a b : St P) (p : Step P α) (p' : Step P β) (Q : α → β → St P → St P → Prop) : Prop :=
  Coupled (fun r r' => r'.2.2.bad ∨ Q r.1 r'.1 r.2 r'.2) 1 0 (X.runS p a) (X.runS p' b)
/-- Two steps in step: they move by `M`, end as twins, can be run again, and their values meet `Q`. -/
def SyncS (M : St P → St P → Prop) (a b : St P) (p : Step P α) (p' : Step P β) (Q : α → β → St P → St P → Prop) : Prop :=
  X.BothS a b p p' fun v v' a' b' => M a a' ∧ M b b' ∧ X.Twins a' b' ∧ X.RepS a' p v ∧ X.RepS b' p' v' ∧ Q v v' a' b'

variable {X} {σ σ' a b : St P} {κ : Option Key} {N : Set (Mac P)}
theorem runS_pure (v : α) (σ : St P) : X.runS (pure v) σ = .pure (v, σ) := PMF.pure_map ..
theorem runS_bind (p : Step P α) (f : α → Step P β) (σ : St P) :
    X.runS (p >>= f) σ = (X.runS p σ).bind fun r => X.runS (f r.1) r.2 := by
  simp only [runS, st_bind, lawWith_seq, PMF.map_bind, PMF.bind_map]; rfl
theorem runS_get (f : Log P × Kept P → Step P β) (σ : St P) : X.runS (get >>= f) σ = X.runS (f σ.1) σ := rfl
theorem runS_set (g : Log P × Kept P) (σ : St P) : X.runS (set g) σ = .pure ((), (g, σ.2)) := PMF.pure_map ..
theorem runS_modify (f : Log P × Kept P → Log P × Kept P) (σ : St P) : X.runS (modify f) σ = .pure ((), (f σ.1, σ.2)) :=
  PMF.pure_map ..
theorem runS_lift (q : OnBase P α) (σ : St P) :
    X.runS (liftM q) σ = (lawWith (base X.stated) q σ.2).map fun r => (r.1, σ.1, r.2) := by
  simp only [runS, st_lift, lawWith_map, PMF.map_comp]; rfl
theorem runS_bad {p : Step P α} (hb : σ.2.bad) : ∀ r ∈ (X.runS p σ).support, r.2.2.bad := fun r hr => by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  by_contra k; exact ((run_later hu).2 k).1 hb
theorem law_core {Memo τ : Type} (e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)) (x : Core P) (σ : St P) (t : τ) :
    lawWith (world X.answers e) (core x) (σ, t) = (X.runS (answer X.J X.held x) σ).map fun r => (r.1, (r.2, t)) :=
  lawWith_call ..

/-! ## Runs again -/
section Rep
variable {p : Step P α} {v : α}
theorem RepS.mono (h : X.RepS σ p v) (l : Later σ σ') : X.RepS σ' p v := fun s k => h s (l.trans k)
theorem RepS.pure (v : α) : X.RepS σ (Pure.pure v) v := fun _ _ _ => runS_pure ..
theorem RepS.bind {f : α → Step P β} {w : β} (h : X.RepS σ p v) (k : X.RepS σ (f v) w) : X.RepS σ (p >>= f) w := fun s l i => by
  rw [runS_bind, h s l i, PMF.pure_bind]; exact k s l i
theorem RepS.map (h : X.RepS σ p v) (f : α → β) : X.RepS σ (f <$> p) (f v) := by
  rw [← bind_pure_comp]; exact h.bind (.pure _)
theorem RepS.get {f : Log P × Kept P → Step P α} (h : ∀ s, Later σ s → X.Live s → X.RepS s (f s.1) v) : X.RepS σ (get >>= f) v :=
  fun s l i => h s l i s .rfl i
theorem RepS.core {Memo τ : Type} {e : (x : Ext P Memo) → τ → PMF (Ext.Reply P x × τ)} {x : Core P} {v : Core.Reply P x}
    (h : X.RepS σ (answer X.J X.held x) v) : X.Rep e σ (core x) v := fun s l i t => by rw [law_core, h s l i, PMF.pure_map]
/-- A program whose run ended in the tables of `σ`. -/
theorem RepS.tabled {q : OnBase P α} {u : Tabs P} (h : Tabled q) (m : (v, σ.2) ∈ (lawWith (base X.stated) q u).support) :
    X.RepS σ (liftM q) v := fun s l i => by rw [runS_lift, h.again m l.T l.C i.closed i.safe, PMF.pure_map]
theorem RepS.pt {x : Pt P} {v : Pt.Reply P x} (e : σ.T x = some v) : X.RepS σ (liftM (pt x)) v := fun s l i => by
  rw [runS_lift, Ops.pt, lawWith_call, base_held i.closed i.safe (l.T _ _ e), PMF.pure_map]
theorem RepS.cell {x : Cell P} {v : Cell.Reply P x} (e : σ.2.C x = some v) : X.RepS σ (liftM (cell x)) v := fun s l i => by
  rw [runS_lift, Ops.cell, lawWith_call]
  simp only [base, ro_some _ (l.C _ _ e), PMF.pure_map]
theorem RepS.modify {f : Log P × Kept P → Log P × Kept P} (h : ∀ s, Later σ s → f s.1 = s.1) : X.RepS σ (modify f) () :=
  fun s l _ => by rw [runS_modify, h s l]
end Rep

/-! ## Two steps -/
variable {p : Step P α} {p' : Step P β}
section Both
variable {Q Q' : α → β → St P → St P → Prop}
theorem BothS.mono (h : X.BothS a b p p' Q) (i : ∀ v v' a' b', Q v v' a' b' → Q' v v' a' b') : X.BothS a b p p' Q' :=
  Coupled.mono h (fun _ _ r => r.imp_right (i _ _ _ _)) le_rfl le_rfl
/-- Two steps that give one result each. -/
theorem BothS.of_pure {v : α} {v' : β} {a' b' : St P} (e : X.runS p a = .pure (v, a')) (e' : X.runS p' b = .pure (v', b'))
    (h : Q v v' a' b') : X.BothS a b p p' Q := by
  unfold BothS; rw [e, e']; exact Coupled.pure (.inr h)
theorem BothS.pure {v : α} {v' : β} (h : Q v v' a b) : X.BothS a b (Pure.pure v) (Pure.pure v') Q :=
  .of_pure (runS_pure ..) (runS_pure ..) h
theorem BothS.bind {R : γ → δ → St P → St P → Prop} {f : α → Step P γ} {f' : β → Step P δ} (h : X.BothS a b p p' Q)
    (k : ∀ v v' a' b', Q v v' a' b' → X.BothS a' b' (f v) (f' v') R) : X.BothS a b (p >>= f) (p' >>= f') R := by
  unfold BothS
  rw [runS_bind, runS_bind]
  have := Coupled.bind (Rel₂ := fun (r : γ × St P) (r' : δ × St P) => r'.2.2.bad ∨ R r.1 r'.1 r.2 r'.2)
    (f := fun r => X.runS (f r.1) r.2) (f' := fun r => X.runS (f' r.1) r.2) (k₂ := 1) (ε₂ := 0) h fun r r' hr => by
      rcases hr with hb | hq
      · exact Coupled.of_forall _ fun u hu _ => .inl (runS_bad hb u hu)
      · exact k _ _ _ _ hq
  simpa using this
theorem BothS.map {Q : γ → δ → St P → St P → Prop} {f : α → γ} {f' : β → δ} (h : X.BothS a b p p' fun v v' => Q (f v) (f' v')) :
    X.BothS a b (f <$> p) (f' <$> p') Q := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ _ _ _ k => .pure k
theorem BothS.get {f : Log P × Kept P → Step P α} {f' : Log P × Kept P → Step P β} (h : X.BothS a b (f a.1) (f' b.1) Q) :
    X.BothS a b (get >>= f) (get >>= f') Q := h
theorem BothS.modify {f f' : Log P × Kept P → Log P × Kept P} {Q : Unit → Unit → St P → St P → Prop}
    (h : Q () () (f a.1, a.2) (f' b.1, b.2)) : X.BothS a b (modify f) (modify f') Q := .of_pure (runS_modify ..) (runS_modify ..) h
theorem BothS.set {g g' : Log P × Kept P} {Q : Unit → Unit → St P → St P → Prop} (h : Q () () (g, a.2) (g', b.2)) :
    X.BothS a b (set g) (set g') Q := .of_pure (runS_set ..) (runS_set ..) h
theorem BothS.core {b : St P × Book} {x x' : Core P} {Q : Core.Reply P x → Core.Reply P x' → St P → St P × Book → Prop}
    (h : X.BothS a b.1 (answer X.J X.held x) (answer X.J X.held x') fun v v' a' b' => Q v v' a' (b', b.2)) :
    X.Both a b (core x) (core x') Q := by
  unfold Both
  rw [law_core, show b = (b.1, b.2) from rfl, law_core]
  exact Coupled.map h
end Both

/-! ## In step -/
section Sync
variable {M M' : St P → St P → Prop} {Q Q' : α → β → St P → St P → Prop}
theorem SyncS.mono (h : X.SyncS M a b p p' Q) (hM : ∀ s s', M s s' → M' s s')
    (i : ∀ v v' a' b', M a a' → M b b' → X.Twins a' b' → Q v v' a' b' → Q' v v' a' b') : X.SyncS M' a b p p' Q' :=
  BothS.mono h fun _ _ _ _ ⟨m, m', t, r, r', q⟩ => ⟨hM _ _ m, hM _ _ m', t, r, r', i _ _ _ _ m m' t q⟩
theorem SyncS.imp (h : X.SyncS M a b p p' Q) (i : ∀ v v' a' b', M a a' → M b b' → X.Twins a' b' → Q v v' a' b' → Q' v v' a' b') :
    X.SyncS M a b p p' Q' := h.mono (fun _ _ k => k) i
theorem SyncS.moves (h : X.SyncS Calm a b p p' Q) : X.SyncS (Moves κ N) a b p p' Q :=
  h.mono (fun _ _ => Calm.moves) fun _ _ _ _ _ _ _ q => q
/-- Two steps that run again. -/
theorem SyncS.again {v : α} {v' : β} (t : X.Twins a b) (h : X.RepS a p v) (h' : X.RepS b p' v') (q : Q v v' a b) :
    X.SyncS (Moves κ N) a b p p' Q := BothS.of_pure (h a .rfl t.liveA) (h' b .rfl t.liveB) ⟨.rfl, .rfl, t, h, h', q⟩
theorem SyncS.pure {v : α} {v' : β} (t : X.Twins a b) (q : Q v v' a b) : X.SyncS (Moves κ N) a b (Pure.pure v) (Pure.pure v') Q :=
  .again t (.pure _) (.pure _) q
theorem SyncS.bind {R : γ → δ → St P → St P → Prop} {f : α → Step P γ} {f' : β → Step P δ} (h : X.SyncS (Moves κ N) a b p p' Q)
    (k : ∀ v v' a' b', Moves κ N a a' → Moves κ N b b' → X.Twins a' b' → Q v v' a' b' →
      X.SyncS (Moves κ N) a' b' (f v) (f' v') R) : X.SyncS (Moves κ N) a b (p >>= f) (p' >>= f') R :=
  BothS.bind h fun v v' a' b' ⟨m, m', t, r, r', q⟩ => BothS.mono (k v v' a' b' m m' t q) fun _ _ _ _ ⟨n, n', t', s, s', q'⟩ =>
    ⟨m.trans n, m'.trans n', t', (r.mono n.later).bind s, (r'.mono n'.later).bind s', q'⟩
theorem SyncS.map {Q : γ → δ → St P → St P → Prop} {f : α → γ} {f' : β → δ}
    (h : X.SyncS M a b p p' fun v v' => Q (f v) (f' v')) : X.SyncS M a b (f <$> p) (f' <$> p') Q :=
  BothS.map (BothS.mono h fun _ _ _ _ ⟨m, m', t, r, r', q⟩ => ⟨m, m', t, r.map _, r'.map _, q⟩)
/-- From steps to operations. -/
theorem Sync.core {b : St P × Book} {x x' : Core P} {Q : Core.Reply P x → Core.Reply P x' → St P → St P → Prop}
    (h : X.SyncS M a b.1 (answer X.J X.held x) (answer X.J X.held x') Q) : X.Sync M a b (core x) (core x') Q :=
  BothS.core (BothS.mono h fun _ _ _ _ ⟨m, m', t, r, r', q⟩ => ⟨⟨m, m', rfl, t⟩, r.core, r'.core, q⟩)
/-- A run on the tables that ends not bad. -/
theorem Live.run {q : OnBase P α} {r : α × Tabs P} (i : X.Live σ) (m : r ∈ (lawWith (base X.stated) q σ.2).support) (g : ¬ r.2.bad)
    (s : Log P × Kept P) : X.Live (s, r.2) :=
  have k := run_good m ⟨i.closed, fun _ => ⟨i.inj, i.safe⟩⟩
  ⟨g, (k.2 g).1, k.1, (k.2 g).2⟩
/-- A change of the tables alone. -/
theorem calm_tabs {u : Tabs P} (g : Grow σ.T u.T) (s : u.S = σ.2.S) (c : Extends σ.2.C u.C) : Calm σ (σ.1, u) :=
  { (Moves.rfl : Calm σ σ) with
    later := { (Later.rfl : Later σ σ) with T := g.extends, S := by rw [s]; exact .rfl, C := c }
    grow := g, S := s, prf := fun _ => .inl ⟨rfl, rfl⟩ }
/-- **A program on the main table and the cells runs alike from twin states.** -/
theorem SyncS.tabled {q : OnBase P α} (t : X.Twins a b) (h : Tabled q) : X.SyncS Calm a b (liftM q) (liftM q)
    fun v v' a' b' => v = v' ∧ a'.1 = a.1 ∧ b'.1 = b.1 ∧ (v, a'.2) ∈ (lawWith (base X.stated) q a.2).support := by
  have e : b.2 = { a.2 with S := b.2.S } := by
    obtain ⟨_, T, bad, S, C⟩ := b
    simp only [Tabs.mk.injEq, true_and]
    exact ⟨t.T.symm, propext (iff_of_false t.liveB.good t.liveA.good), t.C.symm⟩
  have law := h.streams (Cl := X.stated) a.2 b.2.S
  rw [← e] at law
  unfold SyncS BothS
  rw [runS_lift, runS_lift, law, PMF.map_comp]
  refine Coupled.map (Coupled.of_joint ((lawWith (base X.stated) q a.2).map fun r => (r, r)) ?_ ?_ fun c hc => ?_)
  · rw [PMF.map_comp]; exact PMF.map_id _
  · rw [PMF.map_comp]; exact PMF.map_id _
  obtain ⟨r, m, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  have m' : (r.1, { r.2 with S := b.2.S }) ∈ (lawWith (base X.stated) q b.2).support :=
    law ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨r, m, rfl⟩
  refine or_iff_not_imp_left.2 fun g => ⟨calm_tabs ((run_later m).2 g).2 (h.keeps m) (run_cells m),
    calm_tabs ((run_later m').2 g).2 rfl (run_cells m'), ?_, .tabled h m, .tabled h m', rfl, rfl, rfl, m⟩
  exact ⟨t.log, rfl, rfl, t.liveA.run m g _, t.liveB.run m' g _, t.calmA, t.calmB, t.pairs⟩
theorem SyncS.pt (t : X.Twins a b) (x : Pt P) : X.SyncS Calm a b (liftM (pt x)) (liftM (pt x))
    fun v v' a' b' => v = v' ∧ a'.1 = a.1 ∧ b'.1 = b.1 ∧ a'.T x = some v :=
  (SyncS.tabled t (.pt x)).imp fun _ _ _ _ _ _ _ ⟨e, ea, eb, m⟩ =>
    ⟨e, ea, eb, step_holds (mem_base_pt (by rwa [Ops.pt, lawWith_call] at m)).1⟩
theorem SyncS.cell (t : X.Twins a b) (x : Cell P) : X.SyncS Calm a b (liftM (cell x)) (liftM (cell x))
    fun v v' a' b' => v = v' ∧ a'.1 = a.1 ∧ b'.1 = b.1 ∧ a'.2.C x = some v ∧ a'.T = a.T :=
  (SyncS.tabled t (.cell x)).imp fun _ _ _ _ _ _ _ ⟨e, ea, eb, m⟩ => by
    rw [Ops.cell, lawWith_call] at m
    exact ⟨e, ea, eb, (mem_base_cell m).2.2, (mem_base_side m).1⟩
/-- Other records on the same tables. -/
theorem Live.records (i : X.Live σ) (g : Log P × Kept P) : X.Live (g, σ.2) := ⟨i.good, i.inj, i.closed, i.safe⟩
theorem Twins.records (t : X.Twins a b) {L : Log P} {K K' : Kept P} (c : ¬ K.clash) (c' : ¬ K'.clash)
    (h : ∀ VP ρ ρ', K.prf VP = some ρ → K'.prf VP = some ρ' → ρ.pair = ρ'.pair ∧ ρ.c = ρ'.c) :
    X.Twins ((L, K), a.2) ((L, K'), b.2) := ⟨rfl, t.T, t.C, t.liveA.records _, t.liveB.records _, c, c', h⟩
end Sync
end Fix
end Stateless.Steps.Ops
