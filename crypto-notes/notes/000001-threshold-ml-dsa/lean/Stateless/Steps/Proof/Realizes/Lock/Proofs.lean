import Stateless.Steps.Proof.Realizes.Lock.Specs
import Stateless.Steps.Proof.Realizes.Lock.ProofRuns
/-! # Two runs in step: the steps of the proofs

Under keys that `J` holds, a step is a program of public calls. Under a hidden key a verifier reads the kept proof. A prover on a view
with no kept proof simulates one from points of the main table and keeps it. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Nunatak.Engine.Tools (Extends)
open Stateless.Sessions (Book)

variable {P : Setup} {σ σ' a b : St P} {i : Party} {y : Place} {k k₁ k₂ : KeyName} {V V₀ VP : B64} {T T₁ T₂ T₁' T₂' : Side}
  {sh sh' : Planes} {ρ ρ' : Proof P}
private theorem keeps_update {K W : Type} [DecidableEq K] {f : K → Option W} {x : K} (e : f x = none) (w : W) :
    Keeps f (update f x (some w)) := fun z v h => by rwa [update_of_ne fun c => by subst c; simp [e] at h]
/-- A prover's view belongs to one place and one view. -/
private theorem view_unique {T : Table P} {y' V'} (j : Inj T) (h : ViewOf T y V VP) (h' : ViewOf T y' V' VP) : (y', V') = (y, V) := by
  rcases h with ⟨_, h⟩ | h <;> rcases h' with ⟨_, h'⟩ | h' <;> cases j _ _ _ _ VP h h' rfl rfl <;> rfl
/-- The view of a reply that runs for the first time has no kept proof. -/
private theorem free_view {T : Table P} (f : Fix.Free σ i y V) (e : Extends σ.T T) (j : Inj T) (h : ViewOf T y V VP) :
    σ.kept.prf VP = none ∧ σ.log.names (.inr VP) = none := by
  by_contra n
  obtain ⟨y', V', h', ne⟩ := f.prf VP (not_and_or.1 n)
  exact ne (view_unique j h (h'.mono e))

/-! ## Records -/
/-- Notes the salt and the shares of a hidden view. -/
def noteView (y : Place) (V : B64) (nm : Salt) (sh : Planes) : Step P Unit := do
  let g ← get
  if g.1.names (.inl (y, V)) = none ∧ g.2.prov (y, V) = none then
    set (({ g.1 with names := update g.1.names (.inl (y, V)) (some nm) },
      { g.2 with prov := update g.2.prov (y, V) (some sh) }) : Log P × Kept P)
  else if g.1.names (.inl (y, V)) = some nm ∧ g.2.prov (y, V) = some sh then pure () else clash
theorem viewOf_hidden {J : Party} {held : Held P} (h : ¬ k.HeldBy J) : viewOf J held y V V₀ k sh = (do
    let _ ← liftM (cell (P := P) (.salt (k, V₀)))
    let VP ← liftM (pt (P := P) (.vp y V))
    noteView y V (k, V₀) sh
    pure VP) := by
  simp only [viewOf, if_neg h, noteView, bind_assoc]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
  split_ifs <;> rfl
/-- The state with the view noted. -/
def St.noted (σ : St P) (y : Place) (V : B64) (nm : Salt) (sh : Planes) : St P :=
  (({ σ.log with names := update σ.log.names (.inl (y, V)) (some nm) }, { σ.kept with prov := update σ.kept.prov (y, V) (some sh) }), σ.2)
theorem moves_noted {nm : Salt} (n : σ.log.names (.inl (y, V)) = none) (p : σ.kept.prov (y, V) = none) :
    Moves (some (i, y, V)) ∅ σ (σ.noted y V nm sh) :=
  { (Moves.rfl : Moves (some (i, y, V)) ∅ σ σ) with
    later := { (Later.rfl : Later σ σ) with names := keeps_update n _, prov := keeps_update p _ }
    prov := fun y' V' => by
      by_cases e : (y', V') = (y, V)
      · cases e; exact .inr ⟨i, rfl⟩
      · exact .inl ⟨update_of_ne e .., update_of_ne (fun c => e (Sum.inl.inj c)) ..⟩
    prf := fun _ => .inl ⟨rfl, by simp only [St.noted, St.log, update_of_ne Sum.inr_ne_inl]⟩ }
/-- The state with a proof kept, and with the names `nm`. -/
def St.stored (σ : St P) (nm : (Place × B64) ⊕ B64 → Option Salt) (VP : B64) (ρ : Proof P) : St P :=
  (({ σ.log with names := nm }, { σ.kept with prf := update σ.kept.prf VP (some ρ) }), σ.2)
theorem stored_self {nm : (Place × B64) ⊕ B64 → Option Salt} : (σ.stored nm VP ρ).kept.prf VP = some ρ := by
  simp only [St.stored, St.kept, update_self]
theorem stored_chan {nm : (Place × B64) ⊕ B64 → Option Salt} : (σ.stored nm VP ρ).kept.chan = σ.kept.chan := by
  simp only [St.stored, St.kept]
theorem moves_stored {nm : (Place × B64) ⊕ B64 → Option Salt} (v : ViewOf σ.T y V VP) (e : σ.kept.prf VP = none)
    (k : Keeps σ.log.names nm) (o : ∀ z, z ≠ .inr VP → nm z = σ.log.names z) : Moves (some (i, y, V)) ∅ σ (σ.stored nm VP ρ) := by
  have k' := keeps_update e ρ
  have o' (W) (c : W ≠ VP) := update_of_ne c (some ρ) σ.kept.prf
  unfold St.stored
  generalize update σ.kept.prf VP (some ρ) = f at k' o'
  exact { (Moves.rfl : Moves (some (i, y, V)) ∅ σ σ) with
    later := { (Later.rfl : Later σ σ) with names := k, prf := k' }
    prov := fun _ _ => .inl ⟨rfl, o _ Sum.inl_ne_inr⟩
    prf := fun W => (eq_or_ne W VP).symm.imp (fun c => ⟨o' W c, o _ fun d => c (Sum.inr.inj d)⟩)
      fun (c : W = VP) => ⟨i, y, V, rfl, c ▸ v⟩ }

namespace Fix
variable {X : Fix P}
private theorem viewed_later (h : X.Viewed σ y V V₀ k sh VP) (l : Later σ σ') : X.Viewed σ' y V V₀ k sh VP := by
  unfold Viewed at h ⊢
  split_ifs at h ⊢
  exacts [l.T _ _ h, ⟨l.T _ _ h.1, l.names _ _ h.2.1, l.prov _ _ h.2.2⟩]
private theorem viewed_view (h : X.Viewed σ y V V₀ k sh VP) : ViewOf σ.T y V VP := by
  unfold Viewed at h
  split_ifs at h
  exacts [.inl ⟨_, h⟩, .inr h.1]

/-! ## The verifiers -/
theorem firstAt_held {c : Coins P} (t : X.Twins a b) (h : k.HeldBy X.J) : X.SyncS Calm a b (firstAt X.J X.held k VP c T)
    (firstAt X.J X.held k VP c T) fun p p' a' _ => p = p' ∧ X.Firsted a'.T k VP c T p := by
  rw [firstAt, if_pos h]
  refine (SyncS.tabled t ((tabled_weightsAt ..).bind fun _ => .pure _)).imp fun v _ _ _ _ _ _ ⟨e, _, _, m⟩ => ⟨e, ?_⟩
  obtain ⟨x, hx, m⟩ := mem_lawWith_seq.1 m
  obtain ⟨w, hw, e⟩ := mem_weightsAt hx
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj (mem_lawWith_pure.1 m)
  exact ⟨w, by rw [St.T, e₂]; exact hw, by rw [e₁, e]⟩
theorem rep_firstAt {c : Coins P} (h : ¬ k.HeldBy X.J) (e : σ.kept.prf VP = some ρ) (o : ρ.k₁ = k ∧ ρ.c = c ∧ ρ.T₁ = T) :
    X.RepS σ (firstAt X.J X.held k VP c T) ρ.pair := by
  rw [firstAt, if_neg h]
  refine .get fun s l _ => ?_
  simp only [show s.1.2.prf VP = some ρ from l.prf _ _ e, if_pos o]
  exact .pure _
theorem secondAt_held {ms : Levels P} (t : X.Twins a b) (h : k.HeldBy X.J) : X.SyncS Calm a b (secondAt X.J X.held k V₀ VP ms T)
    (secondAt X.J X.held k V₀ VP ms T) fun v v' a' _ => v = v' ∧ X.Seconded a'.T k V₀ VP ms T v.1 v.2 := by
  rw [secondAt, if_pos h]
  exact (SyncS.tabled t (tabled_verifyTwo ..)).imp fun v _ _ _ _ _ _ ⟨e, _, _, m⟩ => ⟨e, mem_verifyTwo m⟩
theorem rep_secondAt {ms : Levels P} (h : ¬ k.HeldBy X.J) (e : σ.kept.prf VP = some ρ)
    (o : ρ.k₂ = k ∧ ρ.V₀ = V₀ ∧ ρ.ms = ms ∧ ρ.T₂ = T) : X.RepS σ (secondAt X.J X.held k V₀ VP ms T) (ρ.pair, ρ.c) := by
  rw [secondAt, if_neg h]
  refine .get fun s l _ => ?_
  simp only [show s.1.2.prf VP = some ρ from l.prf _ _ e, if_pos o]
  exact .pure _
theorem secondAt_kept (t : X.Twins a b) (h : ¬ ρ.k₂.HeldBy X.J) (ek : ρ'.k₂ = ρ.k₂) (eV : ρ'.V₀ = ρ.V₀) (e : a.kept.prf VP = some ρ)
    (e' : b.kept.prf VP = some ρ') : X.SyncS Calm a b (secondAt X.J X.held ρ.k₂ ρ.V₀ VP ρ.ms ρ.T₂)
      (secondAt X.J X.held ρ.k₂ ρ.V₀ VP ρ'.ms ρ'.T₂) fun v v' _ _ => v = v' :=
  .again t (rep_secondAt h e ⟨rfl, rfl, rfl, rfl⟩) (rep_secondAt h e' ⟨ek, eV, rfl, rfl⟩)
    (Prod.ext (t.pairs _ _ _ e e').1 (t.pairs _ _ _ e e').2)

/-! ## The view of an evaluator's proof -/
theorem viewOf_held (t : X.Twins a b) (h : k.HeldBy X.J) : X.SyncS Calm a b (viewOf X.J X.held y V V₀ k sh)
    (viewOf X.J X.held y V V₀ k sh) fun v v' a' b' => v = v' ∧ X.Viewed a' y V V₀ k sh v ∧ X.Viewed b' y V V₀ k sh v := by
  rw [viewOf, if_pos h]
  refine (SyncS.pt t _).imp fun v _ _ _ _ _ t' ⟨e, _, _, m⟩ => ⟨e, ?_, ?_⟩ <;> rw [Viewed, if_pos h]
  exacts [m, t'.T ▸ m]
theorem rep_noteView {nm : Salt} (n : σ.log.names (.inl (y, V)) = some nm) (p : σ.kept.prov (y, V) = some sh) :
    X.RepS σ (noteView y V nm sh) () := by
  refine .get fun s l _ => ?_
  have n : s.1.1.names (.inl (y, V)) = some nm := l.names _ _ n
  rw [if_neg fun c => by simp [n] at c, if_pos ⟨n, l.prov _ _ p⟩]
  exact .pure _
theorem viewOf_kept (t : X.Twins a b) (h : ¬ k.HeldBy X.J) (v : X.Viewed a y V V₀ k sh VP) (v' : X.Viewed b y V V₀ k sh' VP) :
    X.SyncS Calm a b (viewOf X.J X.held y V V₀ k sh) (viewOf X.J X.held y V V₀ k sh') fun u u' _ _ => u = VP ∧ u' = VP := by
  rw [viewOf_hidden h, viewOf_hidden h]
  refine (SyncS.cell t _).bind fun _ _ _ _ m m' t' _ => ?_
  have v := viewed_later v m.later
  have v' := viewed_later v' m'.later
  rw [Viewed, if_neg h] at v v'
  exact .again t' ((RepS.pt v.1).bind ((rep_noteView v.2.1 v.2.2).bind (.pure _)))
    ((RepS.pt v'.1).bind ((rep_noteView v'.2.1 v'.2.2).bind (.pure _))) ⟨rfl, rfl⟩
theorem noteView_free {nm : Salt} (t : X.Twins a b) (n : a.log.names (.inl (y, V)) = none) (p : a.kept.prov (y, V) = none)
    (p' : b.kept.prov (y, V) = none) : X.SyncS (Moves (some (i, y, V)) ∅) a b (noteView y V nm sh) (noteView y V nm sh')
      fun _ _ a' b' => a' = a.noted y V nm sh ∧ b' = b.noted y V nm sh' := by
  have run (σ : St P) (sh) (n : σ.log.names (.inl (y, V)) = none) (p : σ.kept.prov (y, V) = none) :
      X.runS (noteView y V nm sh) σ = .pure ((), σ.noted y V nm sh) := by
    rw [noteView, runS_get, if_pos ⟨n, p⟩, runS_set]; rfl
  have n' : b.log.names (.inl (y, V)) = none := t.log ▸ n
  refine BothS.of_pure (run a sh n p) (run b sh' n' p') ⟨moves_noted n p, moves_noted n' p', ?_,
    rep_noteView (update_self ..) (update_self ..), rep_noteView (update_self ..) (update_self ..), rfl, rfl⟩
  rw [St.noted, St.noted, ← t.log]
  exact t.records t.calmA t.calmB t.pairs
/-- The view of a proof that is made for the first time. -/
theorem viewOf_free (t : X.Twins a b) (f : Free a i y V) (f' : Free b i y V) (e : k.HeldBy X.J → sh = sh') :
    X.SyncS (Moves (some (i, y, V)) ∅) a b (viewOf X.J X.held y V V₀ k sh) (viewOf X.J X.held y V V₀ k sh') fun v v' a' b' =>
      v = v' ∧ X.Viewed a' y V V₀ k sh v ∧ X.Viewed b' y V V₀ k sh' v ∧ a'.kept.prf v = none ∧ b'.kept.prf v = none ∧
        a'.log.names (.inr v) = none ∧ a'.kept.chan = a.kept.chan ∧ b'.kept.chan = b.kept.chan := by
  by_cases h : k.HeldBy X.J
  · rw [← e h]
    refine (viewOf_held t h).mono (fun _ _ => Calm.moves) fun v _ a' b' m m' t' ⟨e, w, w'⟩ => ?_
    have n := free_view f m.later.T t'.liveA.inj (viewed_view w)
    have n' := free_view f' m'.later.T t'.liveB.inj (viewed_view w')
    exact ⟨e, w, w', by rw [m.prf_eq, n.1], by rw [m'.prf_eq, n'.1], ((m.prf v).resolve_right (by simp)).2.trans n.2, m.chan_eq, m'.chan_eq⟩
  rw [viewOf_hidden h, viewOf_hidden h]
  refine (SyncS.cell t _).moves.bind fun _ _ a₁ b₁ m₁ m₁' t₁ ⟨_, ea₁, eb₁, _⟩ => ?_
  refine (SyncS.pt t₁ _).moves.bind fun v _ a₂ b₂ m₂ m₂' t₂ ⟨e, ea₂, eb₂, w⟩ => ?_
  have ea := ea₂.trans ea₁
  have eb := eb₂.trans eb₁
  have n := free_view f (m₁.trans m₂).later.T t₂.liveA.inj (.inr w)
  have n' := free_view f' (m₁'.trans m₂').later.T t₂.liveB.inj (.inr (t₂.T ▸ w))
  refine (noteView_free t₂ (by rw [St.log, ea]; exact f.prov.2) (by rw [St.kept, ea]; exact f.prov.1)
    (by rw [St.kept, eb]; exact f'.prov.1)).bind fun _ _ _ _ _ _ t₃ ⟨e₁, e₂⟩ => .pure t₃ ?_
  subst e₁ e₂
  simp only [Viewed, if_neg h, St.noted, St.log, St.kept, St.T, ea, eb, update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne,
    and_true]
  exact ⟨e, w, (congrFun t₂.T _).symm.trans w, n.1, n'.1, n.2⟩

/-! ## The prover -/
theorem rep_proveAt (h : ¬ (k₁.HeldBy X.J ∧ k₂.HeldBy X.J)) (e : σ.kept.prf VP = some ρ) (o : ρ.On k₁ k₂ V₀ T₁ T₂) :
    X.RepS σ (proveAt X.J X.held k₁ k₂ V₀ VP T₁ T₂) (ρ.ms, ρ.c) := by
  rw [proveAt, if_neg h]
  refine .get fun s l _ => ?_
  simp only [show s.1.2.prf VP = some ρ from l.prf _ _ e, if_pos (⟨o.1, o.2.1, o.2.2.1, o.2.2.2.1, o.2.2.2.2.1⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _)]
  exact .pure _
theorem proved_kept (e : σ.kept.prf VP = some ρ) (o : ρ.On k₁ k₂ V₀ T₁ T₂) : X.Proved σ k₁ k₂ V₀ VP T₁ T₂ ρ.ms ρ.c := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, f⟩ := o
  exact ⟨f.1, f.2, fun _ => ⟨ρ.pair, e⟩⟩
/-- What the prover gives from the states `a` and `b`. -/
def Gave (X : Fix P) (a b : St P) (k₁ k₂ : KeyName) (V₀ VP : B64) (T₁ T₂ T₁' T₂' : Side) (v v' : Levels P × Coins P) (a' b' : St P) :
    Prop := v.2 = v'.2 ∧ (k₂.HeldBy X.J → v.1 = v'.1) ∧ a'.log.etas = a.log.etas ∧ X.Proved a' k₁ k₂ V₀ VP T₁ T₂ v.1 v.2 ∧
  X.Proved b' k₁ k₂ V₀ VP T₁' T₂' v'.1 v'.2 ∧ a'.kept.chan = a.kept.chan ∧ b'.kept.chan = b.kept.chan
/-- Two simulated proofs, drawn by one program `q` and then kept. -/
theorem proveAt_stored {δ : Type} {q : OnBase P δ} {g g' : δ → Proof P} {nm : (Place × B64) ⊕ B64 → Option Salt} (t : X.Twins a b)
    (hq : Tabled q) (v : ViewOf a.T y V VP) (n : a.kept.prf VP = none) (n' : b.kept.prf VP = none)
    (h : ¬ (k₁.HeldBy X.J ∧ k₂.HeldBy X.J)) (kn : Keeps a.log.names nm) (o : ∀ z, z ≠ .inr VP → nm z = a.log.names z)
    (e : X.runS (proveAt X.J X.held k₁ k₂ V₀ VP T₁ T₂) a =
      (X.runS (liftM q) a).bind fun r => .pure (((g r.1).ms, (g r.1).c), r.2.stored nm VP (g r.1)))
    (e' : X.runS (proveAt X.J X.held k₁ k₂ V₀ VP T₁' T₂') b =
      (X.runS (liftM q) b).bind fun r => .pure (((g' r.1).ms, (g' r.1).c), r.2.stored nm VP (g' r.1)))
    (formed : ∀ r ∈ (lawWith (base X.stated) q a.2).support, (g r.1).On k₁ k₂ V₀ T₁ T₂ ∧ (g' r.1).On k₁ k₂ V₀ T₁' T₂')
    (same : ∀ d, (g d).pair = (g' d).pair ∧ (g d).c = (g' d).c ∧ (k₂.HeldBy X.J → (g d).ms = (g' d).ms)) :
    X.SyncS (Moves (some (i, y, V)) ∅) a b (proveAt X.J X.held k₁ k₂ V₀ VP T₁ T₂) (proveAt X.J X.held k₁ k₂ V₀ VP T₁' T₂')
      (X.Gave a b k₁ k₂ V₀ VP T₁ T₂ T₁' T₂') := by
  unfold SyncS BothS
  rw [e, e']
  refine (Coupled.bind (SyncS.tabled t hq) (k₂ := 1) (ε₂ := 0) fun r r' c => Coupled.pure ?_).mono (fun _ _ c => c) (by simp) (by simp)
  refine c.imp_right fun ⟨m, m', t₁, _, _, ed, ea, eb, s⟩ => ?_
  obtain ⟨d, ga, ua⟩ := r
  obtain ⟨d', gb, ub⟩ := r'
  dsimp only at ed ea eb s
  subst ed ea eb
  obtain ⟨f, f'⟩ := formed _ s
  have v := v.mono m.later.T
  refine ⟨m.moves.trans (moves_stored v n kn o), m'.moves.trans (moves_stored (t₁.T ▸ v) n' (t₁.log ▸ kn) (t₁.log ▸ o)), ?_,
    rep_proveAt h stored_self f, rep_proveAt h stored_self f', (same d).2.1, (same d).2.2, rfl,
    proved_kept stored_self f, proved_kept stored_self f', stored_chan, stored_chan⟩
  rw [St.stored, St.stored, ← t₁.log]
  refine t₁.records t.calmA t.calmB fun W ρ ρ' k k' => ?_
  by_cases c : W = VP
  · subst c
    simp only [update_self, Option.some.injEq] at k k'
    exact k ▸ k' ▸ ⟨(same d).1, (same d).2.1⟩
  · simp only [update_of_ne c] at k k'
    exact t.pairs _ _ _ k k'
theorem proveAt_free (t : X.Twins a b) (v : ViewOf a.T y V VP) (n : a.kept.prf VP = none) (n' : b.kept.prf VP = none)
    (nn : a.log.names (.inr VP) = none) (hk : k₁.HeldBy X.J ∨ k₂.HeldBy X.J) (f : Fine T₁ T₂) (f' : Fine T₁' T₂') (s : Ops.Holds T₁ T₂)
    (s' : Ops.Holds T₁' T₂') (e₁ : k₁.HeldBy X.J → T₁ = T₁') (e₂ : k₂.HeldBy X.J → T₂ = T₂') :
    X.SyncS (Moves (some (i, y, V)) ∅) a b (proveAt X.J X.held k₁ k₂ V₀ VP T₁ T₂) (proveAt X.J X.held k₁ k₂ V₀ VP T₁' T₂')
      (X.Gave a b k₁ k₂ V₀ VP T₁ T₂ T₁' T₂') := by
  by_cases h : k₁.HeldBy X.J ∧ k₂.HeldBy X.J
  · rw [← e₁ h.1, ← e₂ h.2, proveAt, if_pos h]
    refine (SyncS.tabled t (tabled_prove ..)).moves.imp fun v _ _ _ _ _ _ ⟨e, ea, eb, m⟩ => ?_
    subst e
    have := mem_prove m
    exact ⟨rfl, fun _ => rfl, by rw [St.log, ea], ⟨this.1, this.2, fun c => (c h).elim⟩, ⟨this.1, this.2, fun c => (c h).elim⟩,
      by rw [St.kept, ea], by rw [St.kept, eb]⟩
  by_cases h₂ : k₂.HeldBy X.J
  · obtain rfl := e₂ h₂
    have run (σ : St P) (T) (n : σ.kept.prf VP = none) (f : Fine T T₂) (s : Ops.Holds T T₂) (e : T.1 = T₁.1) :
        X.runS (proveAt X.J X.held k₁ k₂ V₀ VP T T₂) σ = (X.runS (liftM (simTwo X.held k₁ k₂ V₀ VP T₁ T₂)) σ).bind
          fun r => .pure ((r.1.ms, r.1.c), r.2.stored σ.log.names VP { r.1 with T₁ := T }) := by
      rw [proveAt, if_neg h, runS_get]
      simp only [show σ.1.2.prf VP = none from n, if_pos (And.intro f (And.intro s hk)), if_pos h₂, simTwo_first e, runS_bind, runS_lift, keep,
        runS_modify, runS_pure, lawWith_map, PMF.pure_bind, PMF.bind_map, PMF.map_comp]
      rfl
    refine proveAt_stored (g := fun ρ => { ρ with T₁ := T₁ }) (g' := fun ρ => { ρ with T₁ := T₁' }) t
      (tabled_simTwo k₁ k₂ V₀ VP T₁ T₂) v n n' h .rfl (fun _ _ => rfl) (run a T₁ n f s rfl)
      (t.log ▸ run b T₁' n' f' s' (f'.1.symm.trans f.1)) (fun r m => ?_) fun _ => ⟨rfl, rfl, fun _ => rfl⟩
    obtain ⟨o₁, o₂, o₃, -, o₄, o₅, o₆⟩ := mem_simTwo m
    exact ⟨⟨o₁, o₂, o₃, rfl, o₄, o₅, o₆⟩, o₁, o₂, o₃, rfl, o₄, by rw [← f'.1, f.1]; exact o₅, o₆⟩
  · obtain rfl := e₁ (hk.resolve_right h₂)
    have run (σ : St P) (T) (n : σ.kept.prf VP = none) (f : Fine T₁ T) (s : Ops.Holds T₁ T) :
        X.runS (proveAt X.J X.held k₁ k₂ V₀ VP T₁ T) σ = (X.runS (liftM (coinsOne X.held k₂ V₀ VP)) σ).bind fun r =>
          .pure (((proofOne X.held k₁ k₂ V₀ VP T₁ T r.1).ms, (proofOne X.held k₁ k₂ V₀ VP T₁ T r.1).c),
            r.2.stored (update σ.log.names (.inr VP) (some (k₂, V₀))) VP (proofOne X.held k₁ k₂ V₀ VP T₁ T r.1)) := by
      rw [proveAt, if_neg h, runS_get]
      simp only [show σ.1.2.prf VP = none from n, if_pos (And.intro f (And.intro s hk)), if_neg h₂, simOne_eq, runS_bind, runS_lift, keep,
        runS_modify, runS_pure, lawWith_map, PMF.pure_bind, PMF.bind_map, PMF.map_comp]
      rfl
    exact proveAt_stored t (tabled_coinsOne k₂ V₀ VP) v n n' h (keeps_update nn _) (fun _ c => update_of_ne c ..) (run a T₂ n f s)
      (t.log ▸ run b T₂' n' f' s') (fun _ m => ⟨mem_coinsOne m .., mem_coinsOne m ..⟩) fun _ => ⟨rfl, rfl, fun c => (h₂ c).elim⟩

/-- **The steps of the proofs run in step.** -/
theorem proofSpecs (X : Fix P) : X.ProofSpecs := fun a b t => by
  refine ⟨fun k VP c T h => ?_, fun VP ρ ρ' h ek e e' => ?_, fun k V₀ VP ms T h => .core (secondAt_held t h),
    fun VP ρ ρ' h ek eV e e' => .core (secondAt_kept t h ek eV e e'), fun y V V₀ k sh ms T h => .core ?_,
    fun y V sh sh' VP ρ ρ' h ek eV e e' v v' => .core ?_, fun i V k₁ k₂ V₀ VP T₁ T₂ T₁' T₂' f f' v hk g g' s s' e₁ e₂ => .core ?_,
    fun i y V V₀ k₁ k₂ sh sh' T₁ T₂ T₁' T₂' f f' hk g g' s s' e₁ e₂ => .core ?_⟩
  · exact (SyncO.need t .rfl).bind fun _ _ _ _ w _ => .lift (.core (firstAt_held w.twins h))
  · exact (SyncO.need t .rfl).bind fun _ _ _ _ w _ => .lift (.core (.again w.twins
      (rep_firstAt h (w.one.later.prf _ _ e) ⟨rfl, rfl, rfl⟩)
      (rep_firstAt h (w.two.later.prf _ _ e') ⟨ek, (t.pairs _ _ _ e e').2.symm, rfl⟩) (t.pairs _ _ _ e e').1))
  · refine (viewOf_held t h).bind fun VP _ _ _ _ _ t₁ ⟨e, w, w'⟩ => ?_
    subst e
    exact .map ((secondAt_held t₁ h).imp fun _ _ _ _ m m' _ q =>
      ⟨congrArg _ q.1, viewed_later w m.later, viewed_later w' m'.later, q.2⟩)
  · refine (viewOf_kept t h v v').bind fun _ _ _ _ m m' t₁ ⟨e₁, e₂⟩ => ?_
    subst e₁ e₂
    exact .map ((secondAt_kept t₁ h ek eV (m.later.prf _ _ e) (m'.later.prf _ _ e')).imp fun _ _ _ _ _ _ _ q => congrArg _ q)
  · have n := free_view f (fun _ _ k => k) t.liveA.inj (.inl ⟨_, v⟩)
    have n' := free_view f' (fun _ _ k => k) t.liveB.inj (.inl ⟨_, t.T ▸ v⟩)
    exact proveAt_free t (.inl ⟨_, v⟩) n.1 n'.1 n.2 hk g g' s s' e₁ e₂
  · refine (viewOf_free t f f' fun h => (e₂ h).2).bind fun VP _ _ _ _ _ t₁ ⟨e, w, w', n, n', nn, c, c'⟩ => ?_
    subst e
    exact .map ((proveAt_free t₁ (viewed_view w) n n' nn hk g g' s s' e₁ fun h => (e₂ h).1).imp
      fun _ _ _ _ m m' _ ⟨q₁, q₂, _, q₃, q₄, q₅, q₆⟩ =>
        ⟨rfl, q₁, q₂, viewed_later w m.later, viewed_later w' m'.later, q₃, q₄, q₅.trans c, q₆.trans c'⟩)
end Fix
end Stateless.Steps.Ops
