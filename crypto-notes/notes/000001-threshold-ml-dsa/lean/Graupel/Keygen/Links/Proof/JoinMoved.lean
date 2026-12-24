import Graupel.Keygen.Links.Statement.Cut
import MoulinUnaided.Proof.Active.Moved
import Common.Hops.Proof.Basic
import Common.Tools.Same
/-! # Further calls move from the game into the adversary, and calls that the game never makes -/
noncomputable section
namespace Graupel.Keygen.Links.Join
open Classical Function Common MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs)
open MoulinUnaided.Active (passed)
open MoulinUnaided.WireKeys (square)
open Hop (leaves_bind leaves_true)

section
variable {Q Q₁ Q₂ α β σ υ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {o : Q → Bool} {o₁ : Q₁ → Bool}
theorem passed_serve {h : (y : Q₁) → υ → Prog Q₂ R₂ (R₁ y × υ)} {g : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)}
    {g' : (x : Q) → σ → Prog Q₂ R₂ (R x × σ)} (e : ∀ x s U, (g x s).serve h U = (·, U) <$> g' x s) (p : Prog Q R β) (s U) :
    (p.serve g s).serve h U = (·, U) <$> p.serve g' s := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih => simp only [serve_seq, serve_call, e, bind_map_left, _root_.map_bind, ih]
theorem constants_serve {G : Setup} (h : (y : Q₁) → υ → Prog Q₂ R₂ (R₁ y × υ)) (U) :
    (constants (G := G)).serve h U = (·, U) <$> constants := by
  have dr (p : Moulin.Engine.M (Crs G)) : (Moulin.Engine.draws p).serve h U = (·, U) <$> Moulin.Engine.draws p :=
    passed (by rintro (_ | _ | _) _ <;> rfl) _ _
  simp only [constants, serve_seq, dr, serve_sample, serve_pure, bind_map_left, _root_.map_bind, map_pure]
/-- The program makes no marked call, and its results meet P. -/
def Safe (o : Q → Bool) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw p k => ∀ b ∈ p.support, Safe o P (k b)
  | .ask x k => o x = false ∧ ∀ r, Safe o P (k r)
variable {P : α → Prop} {P' : β → Prop}
theorem Safe.of {p : Prog Q R α} (h : Law.Calls o p 0) (l : Leaves P p) : Safe o P p := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b hb => ih b (h b hb) (l b)
  | ask x k ih => exact ⟨by simpa using h.1, fun r => ih r (by simpa using h.2 r) (l r)⟩
theorem Safe.free (p : Prog Q R α) : Safe (fun _ => false) (fun _ => True) p := .of (Prog.Calls.none p 0).law (leaves_true p)
theorem Safe.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Safe o P p) (hf : ∀ a, P a → Safe o P' (f a)) : Safe o P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Safe.map {p : Prog Q R α} {f : α → β} (h : Safe o P p) (hf : ∀ a, P a → P' (f a)) : Safe o P' (f <$> p) := h.bind hf
theorem Safe.via {g : (x : Q) → Prog Q₁ R₁ (R x)} (hg : ∀ x, o x = false → Safe o₁ (fun _ => True) (g x)) {p : Prog Q R α}
    (h : Safe o P p) : Safe o₁ P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact (hg x h.1).bind fun r _ => ih r (h.2 r)
theorem Safe.serve {g : (x : Q) → σ → Prog Q₁ R₁ (R x × σ)} {I : σ → Prop} (hg : ∀ x s, o x = false → I s → Safe o₁ (I ·.2) (g x s))
    {p : Prog Q R α} (h : Safe o P p) {s} (hs : I s) : Safe o₁ (fun r => P r.1 ∧ I r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact ⟨h, hs⟩
  | draw q k ih => exact fun b hb => ih b (h b hb) hs
  | ask x k ih => exact (hg x s h.1 hs).bind fun r i => ih r.1 (h.2 r.1) i
attribute [local irreducible] Moulin.Engine.crs MoulinUnaided.EngineWire.matrix each in
theorem safe_constants {G : Setup} (o : Q → Bool) : Safe o (fun _ => True) (constants (G := G) : Prog Q R _) := by
  refine Safe.bind (P := fun _ => True) ((Safe.free _).via ?_) fun _ _ _ _ => trivial
  rintro (_ | _ | _) _
  exacts [trivial, fun _ _ => trivial, fun _ _ => trivial]
theorem Safe.same {g g' : (x : Q) → Prog Q₁ R₁ (R x)} (e : ∀ x, o x = false → g x = g' x) {p : Prog Q R α} (h : Safe o P p) :
    (p.via g).Same (p.via g') := by
  induction p with
  | ret a => exact .refl _
  | draw q k ih => exact .sample_right q fun b hb => ih b (h b hb)
  | ask x k ih => exact .bind (.of_eq (e x h.1)) fun r => ih r (h.2 r)
end

variable {G : Setup} {α X X' υ : Type} {RX : X → Type} {RX' : X' → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits)
  (K : After F α) (H : (y : X) → υ → Prog X' RX' (RX y × υ))
def beneath : (y : K.Z ⊕ X ⊕ Read G) → υ → Named.Open K Γ RX' (Two K.V (Two RX fun _ => Wide.Ans Γ) y × υ)
  | .inl y, U => .ask (.inl y) fun r => .ret (r, U)
  | .inr (.inl y), U => (H y U).via fun z => .ask (.inr (.inl z)) .ret
  | .inr (.inr y), U => .ask (.inr (.inr y)) fun r => .ret (r, U)
def within : (y : (Move F Γ ⊕ Small Γ) ⊕ X) → υ → Prog ((Move F Γ ⊕ Small Γ) ⊕ X') (Two (Asking F Γ) RX') (Two (Asking F Γ) RX y × υ)
  | .inl x, U => .ask (.inl x) fun r => .ret (r, U)
  | .inr y, U => (H y U).via fun z => .ask (.inr z) .ret
attribute [local irreducible] constants Named.lines in
theorem opened_serve (A : Named.Beside F Γ RX α) (U) : Prod.fst <$> (Cut.opened Φ ρ L K A).serve (beneath K H) U =
    Cut.opened Φ ρ L K fun w => Prod.fst <$> (A w).serve (within H) U := by
  have left {β : Type} (p : Prog K.Z K.V β) (U) : (p.via fun y => (.ask (.inl y) .ret : Named.Open K Γ RX _)).serve (beneath K H) U =
      (·, U) <$> p.via fun y => (.ask (.inl y) .ret : Named.Open K Γ RX' _) := passed (fun _ _ => rfl) p U
  simp only [Cut.opened, serve_seq, serve_map, left, constants_serve, bind_map_left, _root_.map_bind, Functor.map_map]
  refine congrArg (_ >>= ·) (funext fun s => congrArg (_ >>= ·) (funext fun y => ?_))
  erw [square (g₂ := within H) (h₂ := Named.host Φ ρ L s K) id]
  · simp only [bind_map_left, id]
  · rintro (x | y) t U
    · rw [Named.host, serve_map, passed_serve (g' := Named.atop K) (by rintro (_ | _) _ _; exacts [left .., rfl])]
      simp only [within, Prog.serve, Named.host, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, id]
    · rw [within, passed (h := Named.host Φ ρ L s K) (g' := fun z => (.ask (.inr (.inl z)) .ret : Named.Open K Γ RX' _)) (fun _ _ => rfl),
        Functor.map_map]
      rfl
attribute [local irreducible] constants in
theorem opened_draw {γ : Type} (d : PMF γ) (B : γ → Named.Beside F Γ RX α) :
    (sample d >>= fun w => Cut.opened Φ ρ L K (B w)).Same (Cut.opened Φ ρ L K fun x => sample d >>= fun w => B w x) :=
  (Prog.Same.sample_comm d _ _).trans (.right _ fun _ => Prog.Same.sample_comm d _ _)
attribute [local irreducible] constants Named.lines in
theorem opened_safe {o : K.Z → Bool} {I : K.σ → Prop} (init : Safe o (I ·.2) K.init) (step : ∀ x k, I k → Safe o (I ·.2) (K.around x k))
    (last : ∀ a k, I k → Safe o (fun _ => True) (K.last a k)) (A : Named.Beside F Γ RX α) :
    Safe (Sum.elim o fun _ => false) (fun _ => True) (Cut.opened Φ ρ L K A) := by
  have left {β : Type} {P : β → Prop} {p : Prog K.Z K.V β} (h : Safe o P p) :
      Safe (Sum.elim o fun _ => false) P (p.via fun y => (.ask (.inl y) .ret : Named.Open K Γ RX _)) :=
    h.via fun _ e => by exact ⟨e, fun _ => trivial⟩
  refine (safe_constants _).bind fun s _ => (left init).bind fun y i =>
    (Safe.serve (I := (I ·.2)) ?_ (.free _) i).bind fun r i => (left (last _ _ i.2)).map fun _ _ => trivial
  rintro (x | x) t _ i
  · refine (Safe.serve (I := I) ?_ (.free _) i).map fun _ i => i.2
    rintro (y | y) k _ i
    exacts [left (step y k i), ⟨rfl, fun _ => i⟩]
  · exact ⟨rfl, fun _ => i⟩
end Graupel.Keygen.Links.Join
