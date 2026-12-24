import AllLive.Proof.Sessions.FactorBase
/-! # Factor: the layer over the box, and the laws of its two worlds -/
noncomputable section
namespace AllLive.Proof.Fac
open Classical Common Common.Hop Function
open Finset hiding image
open Par
variable {G : Setting} {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}

/-- Routes whose programs have one law, continued by any program, give one law. -/
theorem lazy_route (ν : (z : Z') → PMF (V' z)) {r r' : (z : Z) → Prog Z' V' (V z)}
    (h : ∀ z (k : V z → Prog Z' V' α) T, lazy ν (r' z >>= k) T = lazy ν (r z >>= k) T) (p : Prog Z V α) (T : Tab V') :
    lazy ν (p.via r') T = lazy ν (p.via r) T := by
  induction p generalizing T with
  | ret a => rfl
  | draw μ f ih => exact congrArg _ (funext fun b => ih b T)
  | ask z k ih =>
    show lazy ν (r' z >>= fun v => (k v).via r') T = lazy ν (r z >>= fun v => (k v).via r) T
    rw [NilasRoot.lazy_congr ν (r' z) (fun v T => ih v T) T]
    exact h z _ T

/-- The digest and pads at a seed, as one answer. -/
abbrev Pairs (G : Setting) : AtSeed G → Type := fun _ => Dig × G.r.Wraps
def lifted : (z : Low G) → Prog (AtSeed G ⊕ Rest G) (Two (Pairs G) Rest.Ans) z.Ans :=
  route (fun x => Prod.fst <$> call (Sum.inl x)) (fun x k => (·.2 k) <$> call (Sum.inl x)) fun z => call (Sum.inr z)
abbrev toFactor (σ : PMF (Start G.r)) : Layer (Input G) (Reply G) Output Unit (Pairs G) Bool where
  σ := All G
  Z := Rest G
  V := Rest.Ans
  ν z := Low.law false z.1
  first _ := begin σ
  host x s := (reply (red G) x s).via lifted
  last o s := (final (red G) true o s).via lifted
theorem play_toFactor (σ : PMF (Start G.r)) (A : Adversary G) :
    play ((toFactor σ).first ()) (toFactor σ).host (toFactor σ).last A = (wholeRun (red G) σ true A).via lifted :=
  (via_play lifted (begin σ) _ _ A).symm
theorem chance_stored (σ : PMF (Start G.r)) (split : Bool) (A : Adversary G) :
    (stored σ false (redrawn split false) true).chance A =
      (lazy (Low.law false) ((wholeRun (red G) σ true A).via (if split then splitRoute else plainRoute)) (fun _ => none) true).toReal := by
  rw [stored, chance_on, wholeRun_via, redrawn_route]; rfl
end AllLive.Proof.Fac
