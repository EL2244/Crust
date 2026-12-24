import NilasRoot.Statement
import NilasRoot.Proof.Tool
/-! # A reduction inside a game is one program on all oracles -/
noncomputable section
namespace NilasRoot
open Classical Function Common Common.Ladder
variable {Q Z Z' α β γ σ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}

def lift (p : Prog Z V α) : Prog (Z ⊕ Z') (Two V V') α := p.via fun z => call (Sum.inl z)
/-- A host, beside private oracles that it passes on. -/
def under (V' : Z' → Type) (h : (x : Q) → σ → Prog Z V (R x × σ)) :
    (y : Q ⊕ Z') → σ → Prog (Z ⊕ Z') (Two V V') (Two R V' y × σ)
  | .inl x, s => lift (h x s)
  | .inr z, s => .ask (.inr z) fun v => .ret (v, s)
theorem via_call (p : Prog Z V α) : p.via call = p := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
variable (ν' : (z : Z') → PMF (V' z))
theorem keeps_lift (p : Prog Z V α) (T : Tab V') : (lift p).serve (keeps ν') T = (·, T) <$> p := by
  rw [lift, serve_via _ _ call T (fun _ => rfl), via_call]
theorem keeps_under (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog (Q ⊕ Z') (Two R V') α) (T : Tab V') (s : σ) :
    (p.serve (keeps ν') T).serve h s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (p.serve (under V' h) s).serve (keeps ν') T := by
  induction p generalizing T s with
  | ret a => rfl
  | draw μ k ih => exact congrArg _ (funext fun b => ih b T s)
  | ask y k ih =>
    rcases y with x | z
    · show h x s >>= (fun r => ((k r.1).serve (keeps ν') T).serve h r.2) =
        _ <$> (lift (h x s) >>= fun r => (k r.1).serve (under V' h) r.2).serve (keeps ν') T
      rw [serve_bind, keeps_lift, bind_map_left, map_bind]
      exact congrArg _ (funext fun r => ih ..)
    · show (keeps ν' (.inr z) T >>= fun r => (k r.1).serve (keeps ν') r.2).serve h s =
        _ <$> (keeps (V := V) ν' (.inr z) T >>= fun r => ((k r.1).serve (under V' h) s).serve (keeps ν') r.2)
      cases e : T z with
      | some v => simp only [keeps, e]; exact ih ..
      | none => simp only [keeps, e]; exact congrArg _ (funext fun v => ih ..)
theorem aside_flat {ι : Type} (first : Prog Z V (ι × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (f : ι → Prog (Q ⊕ Z') (Two R V') α) (k : α → σ → Prog Z V β) :
    (first >>= fun y => (aside ν' (f y.1)).serve h y.2 >>= fun r => k r.1 r.2) =
      aside ν' (lift first >>= fun y => (f y.1).serve (under V' h) y.2 >>= fun r => lift (k r.1 r.2)) := by
  unfold aside
  rw [serve_bind, keeps_lift, bind_map_left, map_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [serve_map, keeps_under, serve_bind, map_bind, bind_map_left, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  rw [keeps_lift, Functor.map_map]; exact (id_map _).symm

/-- The points of a game and of a reduction's private oracles, placed among all points. -/
structure Route (O : Oracles) {Z' : Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z)) (Ω : Oracles) where
  (e : O.Z ⊕ Z' → Ω.Z) (m : (z : O.Z ⊕ Z') → Ω.V (e z) → Two O.V V' z) (inj : Injective e)
  (law : ∀ z, (Ω.ν (e z)).map (m z) = laws O.ν ν' z)
variable {O Ω : Oracles} {ν'}
def Route.call (ρ : Route O ν' Ω) (z : O.Z ⊕ Z') : Ω.Code (Two O.V V' z) := ρ.m z <$> Common.call (ρ.e z)
def Route.on (ρ : Route O ν' Ω) (p : O.Code α) : Ω.Code α := p.via fun z => ρ.call (.inl z)
def Route.host (ρ : Route O ν' Ω) (G : Challenger O) (y : (O.Z ⊕ G.Q) ⊕ Z') (s : G.σ) : Ω.Code (Two (Two O.V G.R) V' y × G.σ) :=
  (under V' G.answer y s).via ρ.call
theorem Route.lift (ρ : Route O ν' Ω) (p : O.Code α) : (lift p).via ρ.call = ρ.on p :=
  (via_via ..).trans (congrArg p.via (funext fun _ => bind_ret _))
theorem flat {I : Type} (G : Challenger O) (L : Layer I R α G.I (Two O.V G.R) β) (ρ : Route O L.ν Ω)
    (E : β → G.σ → O.Code Prop) (A : I → Prog Q R α) :
    G.adv E (L.run A) = (win (ans Ω.ν) (ρ.on G.first >>= fun y => (L.first y.1).serve (ρ.host G) y.2 >>= fun a =>
      (A a.1.1).serve (nest L.host (ρ.host G)) (a.1.2, a.2) >>= fun r => (L.last r.1 r.2.1).serve (ρ.host G) r.2.2 >>= fun b =>
        ρ.on (E b.1 b.2)) fun _ => none).toReal := by
  unfold Challenger.adv Layer.run
  rw [aside_flat L.ν G.first G.answer (fun i => L.first i >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2) E,
    pr_lazy, win_lazy, win_lazy, aside, lazy_keeps]
  have t : tabs (V := O.V) (V' := L.V) (fun _ => none) (fun _ => none) = fun z => (none : Option (Ω.V (ρ.e z))).map (ρ.m z) := by
    funext z; cases z <;> rfl
  rw [t, ← lazy_relabel _ Ω.ν ρ.e ρ.m ρ.inj ρ.law _ fun _ => none]
  refine congrArg (fun p => (lazy Ω.ν p (fun _ => none) True).toReal) ?_
  show Prog.via ρ.call _ = _
  rw [via_bind, ρ.lift]
  refine congrArg _ (funext fun y => ?_)
  rw [via_bind, via_serve, serve_bind, bind_assoc]
  refine congrArg _ (funext fun a => ?_)
  rw [serve_bind, bind_assoc, serve_serve, bind_map_left]
  refine congrArg _ (funext fun r => congrArg _ (funext fun b => ρ.lift _))
end NilasRoot
