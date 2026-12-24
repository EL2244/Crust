import RobustTables.Proof.Batches.Leaves.Plan
import Common.Tools.Same

/-! # Leaves set late: the game and the caller as programs on the same oracles -/
noncomputable section
namespace RobustTables.Batch.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm
open scoped ENNReal

section General
variable {Q Q₁ Q₂ Z α β γ σ σ' τ τ' : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {V : Z → Type}
/-- A host that keeps its state on the calls that the code makes. -/
theorem serve_reads {S : Q → Prop} {x : Prog Q R α} (r : Reads S x) {h : (c : Q) → σ → Prog Z V (R c × σ)} {g : (c : Q) → Prog Z V (R c)} {s : σ}
    (e : ∀ c, S c → h c s = (·, s) <$> g c) : x.serve h s = (·, s) <$> x.via g := by
  induction x with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (r b))
  | ask c k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, e c r.1, via_bind, via_call, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun v => ih v (r.2 v))
theorem reads_via {S : Z → Prop} {g : (c : Q) → Prog Z V (R c)} (h : ∀ c, Reads S (g c)) (x : Prog Q R α) : Reads S (x.via g) := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask c k ih => exact (h c).bind ih
theorem reads_all (x : Prog Q R α) : Reads (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask c k ih => exact ⟨trivial, ih⟩
/-- Continuations that agree on all results of the first part. -/
theorem same_after {P : α → Prop} {x : Prog Q R α} (l : Leaves P x) {f f' : α → Prog Q R β} (e : ∀ a, P a → (f a).Same (f' a)) : (x >>= f).Same (x >>= f') := by
  induction x with
  | ret a => exact e a l
  | draw μ k ih => exact Prog.Same.sample_right μ fun b _ => ih b (l b)
  | ask c k ih => exact Prog.Same.call_right c fun v => ih v (l v)
/-- Two pairs of hosts that agree on each call, along a map of states. -/
theorem same_nest {k : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)} {a : (x : Q₁) → τ → Prog Z V (R₁ x × τ)} {k' : (x : Q) → σ' → Prog Q₂ R₂ (R x × σ')}
    {b : (x : Q₂) → τ' → Prog Z V (R₂ x × τ')} (f : σ' → τ' → σ) (g : σ' → τ' → τ)
    (step : ∀ x s t, ((k x (f s t)).serve a (g s t)).Same ((fun r => ((r.1.1, f r.1.2 r.2), g r.1.2 r.2)) <$> (k' x s).serve b t)) (P : Prog Q R α) (s t) :
    ((P.serve k (f s t)).serve a (g s t)).Same ((fun r => ((r.1.1, f r.1.2 r.2), g r.1.2 r.2)) <$> (P.serve k' s).serve b t) := by
  induction P generalizing s t with
  | ret y => exact .refl _
  | draw μ c ih => exact Prog.Same.sample_right μ fun y _ => ih y s t
  | ask x c ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_seq, serve_seq, serve_call, serve_call, _root_.map_bind]
    refine ((step x s t).left _).trans ?_
    rw [bind_map_left]
    exact .right _ fun r => ih _ _ _
end General

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {Q α β : Type} {A : Q → Type}
/-- The table of the oracle for leaves. -/
abbrev Points (p : Profile) := (p.Party × Name) × Salt × Sent → Option Dig
variable (Y) in
abbrev Flat := Prog (Inner Y) Inner.Val
/-- The oracles, where leaves are read from a table apart. -/
def route : (z : Inner Y) → Points p → Flat Y (z.Val × Points p)
  | .inl (.inr (.inl (.leaf a j t m))), T => sample (ro (fun _ => unif Dig) ((j, a), t, m) T)
  | z, T => (·, T) <$> call z
/-- Calls of batches are answered by draws from the host `H`. -/
def absorb (H : (c : Q) → World E → PMF (A c × World E)) : (x : Q ⊕ Inner Y) → World E × Points p → Flat Y (Two A Inner.Val x × World E × Points p)
  | .inl c, u => (fun r => (r.1, r.2, u.2)) <$> sample (H c u.1)
  | .inr z, u => (fun r => (r.1, u.1, r.2)) <$> route z u.2
/-- The values that were set over the oracle for leaves. -/
def setOf (T : Points p) : (z : Y.firm.Early) → Option z.Val | .leaf a j t m => T ((j, a), t, m) | _ => none
/-- The memory with the salts, Commits and leaves of the store. -/
def join (s : Home Y) (e : Stock p) : Home Y :=
  { s with front := { s.front with formed := fun j a => e.formed (j, a) }, leaf := fun j a => e.leaf (j, a), set := setOf e.set }
variable (Y) in
/-- The host of the acts. -/
abbrev keeper (late : Bool) : (x : Act F ⊕ Inner Y) → Stock p → Flat Y (Two (Op.Val Dig) Inner.Val x × Stock p) :=
  host call (code Y) (fun _ => sample (unif Salt)) late
/-- Code of the game and code of the caller that run alike. -/
def Link (H : (c : Q) → World E → PMF (A c × World E)) (late : Bool) (c : Code Y Q A (α × Home Y)) (c' : Ops Y (α × Home Y × World E)) (w : World E)
    (e : Stock p) : Prop :=
  (c.serve (absorb H) (w, e.table)).Same ((fun r => ((r.1.1, join r.1.2.1 r.2), r.1.2.2, r.2.table)) <$> c'.serve (keeper Y late) e)
/-- The ports reach the batches through the host `H`. -/
structure Reaches (X : Rules F C C') (Y : Yard F) (H : (c : Q) → World E → PMF (A c × World E)) (late : Bool) (W : Ports E Q A) : Prop where
  ask : ∀ c u, ((lift (W.ask c) : Code Y Q A _).serve (absorb H) u).Same ((fun r => (r.1, r.2, u.2)) <$> sample (engine E X.profile c u.1))
  peek : late = false → ∀ j n u, ((lift (W.peek j n) : Code Y Q A _).serve (absorb H) u).Same (pure (peeked u.1 j n, u))
/-- Each move of the game is the move of the caller against its host. -/
def Turns : Prop := ∀ (p : Profile) (F : Frame p) (Y : Yard F) (C : Finset p.Party) (C' : Sets p.Party p.f) (E : Extra (F.setting C C')) (X : Rules F C C') (N : ℕ)
  (Q : Type) (A : Q → Type) (H : (c : Q) → World E → PMF (A c × World E)) (late : Bool) (W : Ports E Q A) (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds),
  Y.Ok → Reaches X Y H late W → ∀ (x : Turn Y E) s w e, Link H late (turn X N late W key υ x (join s e)) (turning X N key υ x (s, w)) w e

/-! ## Code that reads no leaf -/
variable (H : (c : Q) → World E → PMF (A c × World E)) (late : Bool)
def NoLeaf : Inner Y → Prop | .inl (.inr (.inl (.leaf ..))) => False | _ => True
theorem route_other {z : Inner Y} (h : NoLeaf z) (T : Points p) : route z T = (·, T) <$> call z := by
  rcases z with (z | z | z) | z
  · rfl
  · cases z <;> first | rfl | exact h.elim
  all_goals rfl
/-- Code of the holders on the oracles of the game. -/
def inner (x : Y.firm.Whole α) : Flat Y α := x.via fun z => call (R := Inner.Val) (.inl z)
/-- The code reads no leaf. -/
abbrev Clear (x : Y.firm.Whole α) : Prop := Reads (fun z => NoLeaf (Y := Y) (.inl z)) x
theorem absorb_own {z : Inner Y} (h : NoLeaf z) (u) : (own (V := Inner.Val) z : Code Y Q A _).serve (absorb H) u = (·, u) <$> call z := by
  rw [own, serve_call, absorb, route_other h, Functor.map_map]
theorem absorb_party {x : Y.firm.Whole α} (h : Clear x) (u) : (party x : Code Y Q A α).serve (absorb H) u = (·, u) <$> inner x := by
  rw [party, serve_via]; exact serve_reads h fun z c => absorb_own H c u
theorem keeper_own (z : Inner Y) (e) : (own (V := Inner.Val) z : Ops Y _).serve (keeper Y late) e = (·, e) <$> call z := serve_call ..
theorem keeper_party (x : Y.firm.Whole α) (e) : (party x : Ops Y α).serve (keeper Y late) e = (·, e) <$> inner x := by
  rw [party, serve_via]; exact serve_reads (reads_all x) fun z _ => keeper_own late _ e
theorem keeper_op (x : Act F) (e) : (op x : Ops Y _).serve (keeper Y late) e = keeper Y late (.inl x) e := serve_call ..
theorem clear_lift (x : Y.firm.Rear α) : Clear (lift x : Y.firm.Whole α) := by
  unfold lift; refine reads_via (fun z => ?_) x; exact ⟨trivial, fun _ => trivial⟩
theorem clear_keys (a : Name) : Clear (Y := Y) (keysOf a) := ⟨trivial, fun _ => trivial⟩
theorem clear_early {z : Y.firm.Early} (h : NoLeaf (Y := Y) (.inl (.inr (.inl z)))) : Clear (early z) := ⟨h, fun _ => trivial⟩
theorem clear_claims (m : Mine F) (a j) : Clear (Y := Y) (claims m a j) := (clear_keys a).map _

end RobustTables.Batch.Leaves
