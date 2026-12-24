import Stateless.Steps.Proof.Realizes.Claims
import Stateless.Steps.Proof.Realizes.TopTables
/-! # The hooks of the two games on split tables

On the table of oracles and draws and a function for the simulator's tags, the operations of the first kind run as `std`, the real
hook is `Fix.real`, and the simulator's hook over the game of sessions is `Fix.sim`. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open scoped ENNReal
open Nunatak.Engine (B32 B64 LevelVals)
open Stateless.Sessions (Item Poly Tag Book)
variable {P : Setup}

/-! ## The operations of the first kind under a host with no state -/
section Via
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (k : (x : Q) → Prog Q' R' (R x))
  (ro : (x : Call P) → Prog Q R (Call.Reply P x)) (draw : (x : Draw P) → Prog Q R (Draw.Reply P x))
theorem via_foldlM {ι β : Type} (f : β → ι → Prog Q R β) (l : List ι) (b : β) :
    (l.foldlM f b).via k = l.foldlM (fun b i => (f b i).via k) b := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => simp only [List.foldlM_cons, via_bind, ih]
theorem via_weightsAt (VP h : B64) : (weightsAt (bare ro draw) VP h).via k =
    weightsAt (bare (fun x => (ro x).via k) fun x => (draw x).via k) VP h := by
  simp only [weightsAt, bare, via_bind, via_pure]
theorem via_chain (s : B32) (VP : B64) (lv : (ℕ → P.F.E) → (Fin 5 → P.F.E) → Fin 5 → LevelVals P.F) :
    (chain (bare ro draw) s VP lv).via k = chain (bare (fun x => (ro x).via k) fun x => (draw x).via k) s VP lv := by
  simp only [chain, via_bind, via_pure, via_weightsAt, via_foldlM]
  rfl
theorem via_prove (k₁ k₂ : KeyName) (s : B32) (VP : B64) (T₁ T₂ : Side) : (prove (bare ro draw) k₁ k₂ s VP T₁ T₂).via k =
    prove (bare (fun x => (ro x).via k) fun x => (draw x).via k) k₁ k₂ s VP T₁ T₂ := by
  simp only [prove, via_bind, via_pure, via_chain]
  rfl
theorem via_verifyTwo (k₂ : KeyName) (s : B32) (VP : B64) (ms : Levels P) (T : Side) :
    (verifyTwo (bare ro draw) k₂ s VP ms T).via k =
      verifyTwo (bare (fun x => (ro x).via k) fun x => (draw x).via k) k₂ s VP ms T := by
  simp only [verifyTwo, via_bind, via_pure, via_chain]
  rfl
theorem via_read (x : Mac P) : (x.read draw).via k = x.read fun x => (draw x).via k := by cases x <;> rfl
theorem via_run (x : Core P) : (x.run ro draw).via k = x.run (fun x => (ro x).via k) fun x => (draw x).via k := by
  cases x <;> simp only [Core.run, via_bind, via_pure, via_map, via_read, via_weightsAt, via_prove, via_verifyTwo]
end Via

section Split
variable {Z τ : Type} {V : Z → Type} (g : (z : Z) → τ → PMF (V z × τ)) (G : TagAt → Poly → Tag)
/-- The tables of a game, with the simulator's tags fixed. -/
abbrev tabs : (x : Z ⊕ Own P) → Tab (Plain.Reply P) × τ → PMF (Two V (Own.Reply P) x × (Tab (Plain.Reply P) × τ)) :=
  split (Plain.law P) g G
theorem core_tabs (J : Party) (held : Held P) (x : Core P) (u : Tab (Plain.Reply P) × τ) :
    lawWith (tabs g G) (x.run oracle (keyed J held)) u = (std J held x u.1).map fun r => (r.1, r.2, u.2) := by
  have e : x.run (Q := Z ⊕ Own P) (R := Two V (Own.Reply P)) oracle (keyed J held) =
      (x.run plainRo (plainDraw J held)).via inner := by
    rw [via_run]
    congr 1
    funext d
    unfold keyed plainDraw
    split_ifs <;> rfl
  rw [e]
  exact lawWith_inner g G _ u
/-- A game under a hook, as a run of the code over operations. -/
theorem mean_hook (hs : SameCode) {Memo α : Type} (h : Hook P (Z ⊕ Own P) (Two V (Own.Reply P)) Memo) (H : Bytes → Out) (A : Mat)
    (pk : PK) (J : Party) (p : Prog (Asks P) (Asks.Reply P) α) (t : τ) (φ : (α × Notes) × τ → ℝ≥0∞) :
    mean (lawWith g (aside (Own.law P) (p.serve (Steps.host H A pk J h) ⟨∅, ∅, ∅⟩)) t) φ =
      mean (unif (TagAt → Poly → Tag)) fun G => mean (lawWith (fun x u => lawWith (tabs g G) (Op.run h x) u)
        (play h.pieces h.settle A H pk J p) (fun _ => none, t)) fun r => φ (r.1, r.2.2) := by
  have e : p.serve (Steps.host H A pk J h) ⟨∅, ∅, ∅⟩ = (play h.pieces h.settle A H pk J p).via (Op.run h) := by
    rw [play, via_serve]
    exact congrArg (p.serve · _) (funext₂ fun x z => (hs P h H A pk J x z).symm)
  rw [e, mean_aside (ν := Plain.law P) (fun _ => rfl) (fun _ => rfl) fun _ => rfl]
  simp only [lawWith_via]
end Split

/-! ## The real hook -/
namespace Fix
variable (X : Fix P)
section Real
variable {Z : Type} {V : Z → Type}
/-- The real hook on the fixed values. -/
abbrev realHook : Hook P (Z ⊕ Own P) (Two V (Own.Reply P)) Unit := Hook.real X.H X.A X.pk X.t X.J X.held X.key X.F X.κ
theorem need_run {Q α : Type} {R : Q → Type} (c : Prop) {_ : Decidable c} (a : α) :
    (need c >>= fun _ => pure a : OptionT (Prog Q R) α).run = pure (if c then some a else none) := by
  unfold need; split_ifs <;> rfl
theorem real_run (x : Ext P Unit) : x.run (X.realHook (V := V)) = pure (X.real x) := by
  cases x
  case step7 | step8 | step9 => exact need_run _ _
  all_goals rfl
/-- **The real game** is `realRun`. -/
theorem mean_real (hs : SameCode) (g : (z : Z) → Unit → PMF (V z × Unit)) {α : Type} (p : Prog (Asks P) (Asks.Reply P) α)
    (φ : α × Notes → ℝ≥0∞) :
    mean (lawWith g (aside (Own.law P) (p.serve (Steps.host X.H X.A X.pk X.J X.realHook) ⟨∅, ∅, ∅⟩)) ()) (fun r => φ r.1) =
      mean (X.realRun (std X.J X.held) (fun _ => none) p) fun r => φ r.1 := by
  have e (G) : (fun x u => lawWith (tabs g G) (Op.run X.realHook x) u) = world (std X.J X.held) X.realHost := by
    funext x u
    rcases x with x | x
    · exact core_tabs g G X.J X.held x u
    · show lawWith _ (x.run _) u = (PMF.pure _).map _
      rw [real_run, PMF.pure_map]; rfl
  rw [mean_hook g hs]
  simp only [e]
  exact mean_const _ _
end Real

/-! ## The simulator's hook -/
/-- The game of sessions as a host. -/
def asked (y : Sessions.Ask) (b : Book) : PMF (y.Reply × Book) := .pure (X.ask y b)
/-- The program `q` gives what `m` gives on the book, and leaves the table as it is. -/
def Gives {α : Type} (q : SimProg P α) (m : StateM Book α) : Prop :=
  ∀ u, lawWith (tabs X.asked X.G) q u = .pure ((m u.2).1, u.1, (m u.2).2)
/-- The same for programs that may refuse. -/
def GivesO {α : Type} (q : OptionT (SimProg P) α) (m : OptionT (StateM Book) α) : Prop := X.Gives q.run m.run
variable {X} {α β : Type}
theorem Gives.pure (a : α) : X.Gives (pure a) (pure a) := fun _ => rfl
theorem Gives.bind {q : SimProg P α} {m : StateM Book α} {f : α → SimProg P β} {k : α → StateM Book β} (h : X.Gives q m)
    (h' : ∀ a, X.Gives (f a) (k a)) : X.Gives (q >>= f) (m >>= k) := fun u => by
  rw [lawWith_seq, h, PMF.pure_bind, h']; rfl
theorem Gives.ask (y : Sessions.Ask) : X.Gives (askIdeal y) (X.ask y) := fun u =>
  (lawWith_call (tabs X.asked X.G) (.inl y) u).trans (PMF.pure_map _ _)
theorem Gives.tags (l : Dig) (W : Party) (i : Item) : X.Gives (uniformTags l W i) (Pure.pure (X.gave l W i)) := fun u => by
  simp only [uniformTags, lawWith_call_seq, split, PMF.pure_bind]; rfl
theorem Gives.each {n : ℕ} {f : Fin n → SimProg P α} {v : Fin n → α} (h : ∀ i, X.Gives (f i) (Pure.pure (v i))) :
    X.Gives (each n f) (Pure.pure v) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; exact .pure _
  | succ n ih =>
    have := (h 0).bind fun a => (ih fun i => h i.succ).bind fun w => .pure (Fin.cons (α := fun _ => α) a w)
    rwa [pure_bind, pure_bind, show Fin.cons (v 0) (fun i => v i.succ) = v from Fin.cons_self_tail v] at this
theorem Gives.shift (x : Ctx) (m : Shown) : X.Gives (tagShift x m) (Pure.pure (X.shift x m)) := by
  have := (Gives.each fun k : Fin 64 => Gives.tags (X := X) x.l (x.sess.party x.me) (x.sess.item k)).bind
    fun gave => .pure fun i => m.2 i - gave (Fin.ofNat 64 (x.sess.list.idxOf i))
  rwa [pure_bind] at this
theorem GivesO.pure (a : α) : X.GivesO (pure a) (pure a) := fun _ => rfl
theorem GivesO.bind {q : OptionT (SimProg P) α} {m : OptionT (StateM Book) α} {f : α → OptionT (SimProg P) β}
    {k : α → OptionT (StateM Book) β} (h : X.GivesO q m) (h' : ∀ a, X.GivesO (f a) (k a)) : X.GivesO (q >>= f) (m >>= k) := by
  unfold GivesO
  rw [OptionT.run_bind, OptionT.run_bind]
  refine Gives.bind h fun a => ?_
  cases a with
  | none => exact Gives.pure _
  | some a => exact h' a
theorem GivesO.mk {q : SimProg P (Option α)} {m : StateM Book (Option α)} (h : X.Gives q m) :
    X.GivesO (OptionT.mk q) (OptionT.mk m) := h
theorem GivesO.map {q : OptionT (SimProg P) α} {m : OptionT (StateM Book) α} (f : α → β) (h : X.GivesO q m) :
    X.GivesO (f <$> q) (f <$> m) := h.bind fun a => .pure (f a)
theorem GivesO.ite {q q' : OptionT (SimProg P) α} {m m' : OptionT (StateM Book) α} (c : Prop) [Decidable c] (h : X.GivesO q m)
    (h' : X.GivesO q' m') : X.GivesO (if c then q else q') (if c then m else m') := by split_ifs <;> assumption
theorem GivesO.need (c : Prop) : X.GivesO (need c) (want c) := by
  unfold Steps.need want; split_ifs <;> exact fun _ => rfl
theorem GivesO.lift {q : SimProg P α} {a : α} (h : X.Gives q (Pure.pure a)) : X.GivesO (OptionT.lift q) (Pure.pure a) :=
  h.bind fun a => .pure (some a)
theorem GivesO.pass (x : Ctx) : X.GivesO (passStep x) (X.pass x) := by
  unfold passStep Fix.pass
  cases x.sess.kind
  · exact (GivesO.mk (.ask (.nonces _))).bind fun _ => .pure _
  · exact (GivesO.mk (.ask (.attempts _))).bind fun _ => .pure _
theorem gives_sim (x : Ext P Shown) : X.Gives (x.run (Hook.sim X.A X.J X.n X.held)) (X.sim x) := by
  cases x with
  | tags l p W i =>
    show X.Gives (if p = X.J then _ else _) (Pure.pure (if p = X.J then _ else _))
    split_ifs
    exacts [.tags l W i, .pure _]
  | unmask x V η t => exact (GivesO.pass x).bind fun m => .ite _ (.pure _) (.pure _)
  | step6 x m o => exact (GivesO.mk (.ask (.step6 _))).map _
  | step7 x m o m6 =>
    exact GivesO.ite _ (((GivesO.lift (.shift x m)).map _).bind fun _ => (GivesO.mk (.ask (.step7 ..))).map _)
      ((GivesO.mk (.ask (.step6 _))).bind fun _ => (GivesO.need _).bind fun _ => (GivesO.pure _).bind fun _ =>
        (GivesO.mk (.ask (.step7 ..))).map _)
  | step8 x m o m7 =>
    exact GivesO.ite _ (((GivesO.lift (.shift x m)).map _).bind fun _ => (GivesO.mk (.ask (.step8 ..))).map _)
      ((GivesO.mk (.ask (.step7 ..))).bind fun _ => (GivesO.need _).bind fun _ => (GivesO.pure _).bind fun _ =>
        (GivesO.mk (.ask (.step8 ..))).map _)
  | step9 x m o m6 m8 =>
    exact GivesO.ite _ ((GivesO.lift (.shift x m)).bind fun d => .mk (.ask (.step9 x.sess.S (moveClaims d m6) (moveFinals d m8))))
      ((GivesO.mk (.ask (.step8 ..))).bind fun _ => (GivesO.need _).bind fun _ => .mk (.ask (.step9 ..)))
variable (X) in
/-- **The simulator's game** is `simRun`, with the tags drawn first. -/
theorem mean_sim (hs : SameCode) (p : Prog (Asks P) (Asks.Reply P) α) (φ : α × Book → ℝ≥0∞) :
    mean (lawWith X.asked (aside (Own.law P) (Prod.fst <$> p.serve
        (Steps.host X.H X.A X.pk X.J (Hook.sim X.A X.J X.n X.held)) ⟨∅, ∅, ∅⟩)) ⟨∅, ∅, ∅⟩) φ =
      mean (unif (TagAt → Poly → Tag)) fun G =>
        mean (({ X with G } : Fix P).simRun (std X.J X.held) (fun _ => none) p) fun r => φ (r.1.1, r.2.2) := by
  have e (G) : (fun x u => lawWith (tabs X.asked G) (Op.run (Hook.sim X.A X.J X.n X.held) x) u) =
      world (std X.J X.held) ({ X with G } : Fix P).simHost := by
    funext x u
    rcases x with x | x
    · exact core_tabs _ G X.J X.held x u
    · refine (gives_sim (X := { X with G }) x u).trans ?_
      show _ = (PMF.pure _).map _
      rw [PMF.pure_map]
  have := mean_hook X.asked hs (Hook.sim X.A X.J X.n X.held) X.H X.A X.pk X.J p ⟨∅, ∅, ∅⟩ fun r => φ (r.1.1, r.2)
  simp only [e] at this
  refine Eq.trans ?_ this
  simp only [aside, serve_map, mean_lawWith_map]
end Fix
end Stateless.Steps.Ops
