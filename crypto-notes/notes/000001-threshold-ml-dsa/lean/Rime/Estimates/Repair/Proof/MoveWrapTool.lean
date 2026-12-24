import Common.Hops.Proof.On
import Rime.Estimates.Proof.KeyGeneration.NameTool
import Rime.Estimates.Repair.Model.Protocol
import Rime.Proof.Tools.BoxSpec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks bind_congr_leaves serve_drop leaves_fmap leaves_mono)
variable {I Q α Q' Z Z' σ τ β γ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

abbrev Relabel (V : Z → Type) (V' : Z' → Type) := (z : Z) → (z' : Z') × (V' z' → V z)
def Relabel.route (m : Relabel V V') (z : Z) : Prog Z' V' (V z) := (m z).2 <$> call (m z).1
theorem on_relabel (tl : Tools) {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (m : Relabel V V') (back : Z' → Z)
    (inv : ∀ z, back (m z).1 = z) (law : ∀ z, (ν' (m z).1).map (m z).2 = ν z) (f : Prog Z V (I × σ))
    (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α) :
    (Game.on ν' (f.via m.route) (fun x s => (h x s).via m.route) fun a s => (l a s).via m.route).chance A =
      (Game.on ν f h l).chance A :=
  on_via m.route (fun p => tl.tables.1 _ _ _ _ _ ν ν' (fun z => (m z).1) (fun z => (m z).2) p (LeftInverse.injective inv) law)
    f h l A

theorem serve_inv {h h' : (x : Q) → σ → Prog Z V (R x × σ)} (Inv : σ → Prop)
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (same : ∀ x s, Inv s → h x s = h' x s) (p : Prog Q R α)
    (s : σ) (hs : Inv s) (f : α × σ → Prog Z V β) : p.serve h s >>= f = p.serve h' s >>= f := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s hs)
  | ask x k ih =>
    show (h x s >>= fun r => (k r.1).serve h r.2) >>= f = (h' x s >>= fun r => (k r.1).serve h' r.2) >>= f
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, ← same x s hs]
    exact bind_congr_leaves (keep x s hs) fun r hr => ih r.1 r.2 hr
theorem on_inv {ν : (z : Z) → PMF (V z)} {f : Prog Z V (I × σ)} {h h' : (x : Q) → σ → Prog Z V (R x × σ)}
    {l : α → σ → Prog Z V Bool} (Inv : σ → Prop) (first : Leaves (fun y => Inv y.2) f)
    (keep : ∀ x s, Inv s → Leaves (fun r => Inv r.2) (h x s)) (same : ∀ x s, Inv s → h x s = h' x s) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A = (Game.on ν f h' l).chance A := by
  rw [chance_on, chance_on, show play f h l A = play f h' l A from
    bind_congr_leaves first fun y hy => serve_inv Inv keep same (A y.1) y.2 hy _]

def layerOf (ν : (z : Z) → PMF (V z)) (f : Prog (Q' ⊕ Z) (Two R' V) (I × σ))
    (h : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)) (l : α → σ → Prog (Q' ⊕ Z) (Two R' V) Bool) :
    Layer I R α Unit R' Bool := ⟨σ, Z, V, ν, fun _ => f, h, l⟩
theorem box_layer {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {f : Prog (Q' ⊕ Z) (Two R' V) (I × σ)}
    {h : (x : Q) → σ → Prog (Q' ⊕ Z) (Two R' V) (R x × σ)} {l : α → σ → Prog (Q' ⊕ Z) (Two R' V) Bool} {t₀ : τ}
    {H : (y : Q') → τ → Prog Z' V' (R' y × τ)} {ok : τ → Prop} (J : σ → τ → Prop)
    (f' : Prog (Z ⊕ Z') (Two V V') (I × σ)) (h' : (x : Q) → σ → Prog (Z ⊕ Z') (Two V V') (R x × σ))
    (l' : α → σ → Prog (Z ⊕ Z') (Two V V') Bool)
    (first : (fun r => (r.1.1, r.1.2)) <$> f.serve (Hop.under V H) t₀ = f' ∧
      Leaves (fun r => J r.1.2 r.2) (f.serve (Hop.under V H) t₀))
    (step : ∀ x s t, J s t → Prod.fst <$> (h x s).serve (Hop.under V H) t = h' x s ∧
      Leaves (fun r => J r.1.2 r.2) ((h x s).serve (Hop.under V H) t))
    (last : ∀ a s t, J s t → Prod.fst <$> (l a s).serve (Hop.under V H) t = l' a s ∧
      Leaves (fun r => ok r.2) ((l a s).serve (Hop.under V H) t))
    (A : I → Prog Q R α) :
    (Hop.box ν' t₀ H ok).chance ((layerOf ν f h l).run A) = (Game.on (laws ν ν') f' h' l').chance A := by
  unfold Hop.box; rw [comp_on, chance_on, chance_on]
  refine congrArg (fun p => (lazy (laws ν ν') p (fun _ => none) true).toReal) ?_
  unfold play; rw [← first.1]
  simp only [second, Hop.via_pure, pure_bind, bind_map_left]
  refine bind_congr_leaves first.2 fun r hr => ?_
  refine serve_drop (J := J) (fun y s t j => ⟨?_, leaves_fmap (step y s t j).2⟩) (fun a s t j => ?_) (A r.1.1) r.1.2 r.2 hr
  · rw [← (step y s t j).1]; exact Functor.map_map ..
  · rw [← (last a s t j).1, ← bind_pure_comp]
    refine bind_congr_leaves (last a s t j).2 fun r hr => ?_
    show (pure _ : Prog _ _ _) = pure _
    simp [hr]

theorem keyed_layer (tl : Tools) {N H X : Type} {Y : X → Type} {may : H → X → Prop} [Fintype N] [Nonempty N] [Fintype H]
    [∀ x, Countable (Y x)] (νX : (x : X) → PMF (Y x)) (b : ℕ) (few : ∀ x, (Finset.univ.filter (may · x)).card ≤ b)
    (L : Layer I R α Unit (Keyed.Call.Reply (N := N) Y may) Bool) [Nonempty L.σ] {o : Q → Bool} {w M : ℕ}
    (pro : L.Profile o (· matches .ask ..) fun k => max k 1) (st : L.Steps o (onBelow (· matches .ask ..)) (fun _ => True) w)
    {A : I → Prog Q R α} {v : Gains} (hv : v.Bounds o A) (hM : Sends o A M) : let μ : ℝ := b / Fintype.card N
    Near ((Keyed.early may νX).chance (L.run A)) ((Keyed.late may νX).chance (L.run A)) (v.hideX 1 (w * (M + 2)) μ)
      (v.hideE 1 (w * (M + 2)) μ + Fintype.card H ^ 2 / (2 * Fintype.card N)) := by
  have own := (tl.owns _ _ _ _ _ _ _ _ L o _ A M hM).1 _ _ st
  have := tl.keyed N H X Y may νX b (L.run A) _ few ((tl.passes _ _ _ _ _ _ _ _ L o _ _ pro).1 ‹_› A v _ own hv)
  simpa [Gains.under] using this
end Rime.Estimates.Repair.Moves
