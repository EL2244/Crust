import Common.Hops.Proof.On
import Graupel.Proof.Oracle.Lifted.PadGamePFix
import Graupel.Proof.UpPadSpec
import Graupel.Proof.UpTool
open Common.Hop
noncomputable section
namespace Graupel.Proof.Whole.Routed
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Game Layer)
open Common.Hop (val play)
open scoped ENNReal
variable {I Q Q' Z Z' Z₂ α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type} {V₂ : Z₂ → Type}

theorem play_nest (f : Prog Q' R' (I × σ)) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (l : α → σ → Prog Q' R' β)
    (K : (y : Q') → τ → Prog Z V (R' y × τ)) (t : τ) (fin : β × τ → Prog Z V γ) (A : I → Prog Q R α) :
    play ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve K t) (Law.nest h K) (fun a s => (l a s.1).serve K s.2 >>= fin) A =
      (play f h l A).serve K t >>= fin := by
  refine (Law.map_bind ..).trans (Eq.trans ?_ (congrArg (Prog.bind · _) (Law.serve_bind ..)).symm)
  refine Eq.trans (congrArg _ (funext fun y => ?_)) (Law.bind_assoc ..).symm
  refine (congrArg (Prog.bind · _) (Law.serve_serve ..)).trans ((Law.map_bind ..).trans ?_)
  exact Eq.trans (Law.bind_assoc ..).symm (congrArg (Prog.bind · fin)
    (Law.serve_bind ((A y.1.1).serve h y.1.2) (fun r => l r.1 r.2) y.2)).symm
theorem chance_flat (L : Layer I R α Unit R' β) (ν : (z : Z) → PMF (V z)) (t : τ) (h : (x : Q') → τ → Prog Z V (R' x × τ))
    (l : β → τ → Prog Z V Bool) (A : I → Prog Q R α) : (Game.on ν (pure ((), t)) h l).chance (L.run A) =
      (lazy (laws L.ν ν) ((play (L.first ()) L.host L.last A).serve (under L.V h) t >>= fun r => second (l r.1 r.2))
        (fun _ => none) true).toReal := by
  rw [comp_on, chance_on, ← play_nest]; rfl
abbrev keeping (ν' : (z : Z') → PMF (V' z)) (g : (z : Z) → V z) (c : Z ⊕ Z') (T : Tab V') := fixed g (keeps ν' c T)
theorem kept_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) {ν₂ : (z : Z₂) → PMF (V₂ z)}
    (e : Z₂ → Z ⊕ Z') (m : (z : Z₂) → Two V V' (e z) → V₂ z) (inj : Injective e) (law : ∀ z, (laws ν ν' (e z)).map (m z) = ν₂ z)
    (p : Prog Z V Bool) (q : Prog Z₂ V₂ Bool) (h : ∀ g, fixed g p true ≤
      val (keeping ν' g) (fun b _ => indB b) (q.via fun z => m z <$> call (e z)) fun _ => none) :
    lazy ν p (fun _ => none) true ≤ lazy ν₂ q (fun _ => none) true := by
  have two (p : Prog (Z ⊕ Z') (Two V V') Bool) : lazy (laws ν ν') p (fun _ => none) = _ :=
    (congrArg (lazy · p _) (funext fun c => by cases c <;> rfl)).trans (PadGame.lazy_two' ν ν' p)
  rw [← Moment.tables.1 _ _ _ _ _ ν₂ (laws ν ν') e m q inj law, two]
  simpa [lazy_pure] using lazy_le ν p _ (pure false) 1 0 fun g => by
    rw [one_mul, add_zero, fixed_map, Up.fixed_serve, map_true]
    exact (h g).trans le_self_add
end Graupel.Proof.Whole.Routed
