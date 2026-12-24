import Moulin.Proof.Engine.BaseLaw
import MoulinUnaided.Proof.Whole.Channels.VaultPlan
open _root_.Common Common.Coin Shared.Circuit Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset Function
open scoped ENNReal
variable {X Y β γ σ σ' : Type} {V : X → Type} (H : Bytes → Out)

def Over.inner (p : Over V β) (h : (x : X) → σ → M (V x × σ)) (s : σ) : M (β × σ) :=
  p.serve (fun | .base a, s => (·, s) <$> Coin.call a | .ora x, s => h x s) s
theorem Over.under_eq (p : Over V β) (h : (x : X) → σ → M (V x × σ)) (s : σ) : Over.under p Coin.call h s = Prod.fst <$> Over.inner p h s :=
  rfl
section
variable (h : (x : X) → σ → M (V x × σ))
@[simp] theorem inner_ret (b : β) (s : σ) : Over.inner (Coin.Prog.ret b : Over V β) h s = pure (b, s) := rfl
@[simp] theorem inner_coin (n : ℕ) (k : Fin (n + 1) → Over V β) (s : σ) :
    Over.inner (Prog.coin n k) h s = Prog.coin n fun i => Over.inner (k i) h s := rfl
@[simp] theorem inner_base (a : Ask) (k : a.Reply → Over V β) (s : σ) :
    Over.inner (Coin.Prog.ask (With.base a) k) h s = Coin.call a >>= fun r => Over.inner (k r) h s := by
  simp only [Over.inner, serve_ask, map_def, bind_assoc, pure_bind]
@[simp] theorem inner_ora (x : X) (k : V x → Over V β) (s : σ) :
    Over.inner (Coin.Prog.ask (With.ora x) k) h s = h x s >>= fun r => Over.inner (k r.1) h r.2 := rfl
theorem inner_bind (p : Over V β) (f : β → Over V γ) (s : σ) :
    Over.inner (p >>= f) h s = Over.inner p h s >>= fun r => Over.inner (f r.1) h r.2 := serve_bind _ p f s
end

section
variable [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]
theorem lawM_lazily (x : X) (T : (x : X) → Option (V x)) : distM H (lazily x T) =
    (T x).elim ((Common.unif (V x)).map fun v => (v, update T x (some v))) fun v => .pure (v, T) := by
  unfold lazily; cases h : T x with
  | some v => rfl
  | none => simp only [Option.elim, lawM_map, lawM_unif]

end
def keyedBy {ι K : Type} [Fintype K] [Nonempty K] (F : K → (x : X) → V x) (y : ι × X) (T : ι → Option K) : M (V y.2 × (ι → Option K)) :=
  (fun r => (F r.1 y.2, r.2)) <$> lazily (V := fun _ => K) y.1 T
def fixedKeys {ι K : Type} (F : K → (x : X) → V x) (T : ι → Option K) (u : ι → K) (y : ι × X) (_ : Unit) : M (V y.2 × Unit) :=
  pure (F ((T y.1).getD (u y.1)) y.2, ())
theorem eager_prf_gen {ι K : Type} [Fintype ι] [Fintype K] [Nonempty K] (F : K → (x : X) → V x)
    (p : Over (fun y : ι × X => V y.2) β) (T : ι → Option K) :
    (distM H (Over.inner p (keyedBy F) T)).map Prod.fst =
      (Common.unif (ι → K)).bind fun u => (distM H (Over.inner p (fixedKeys F T u) ())).map Prod.fst := by
  induction p generalizing T with
  | ret b => simp only [inner_ret, lawM_pure, PMF.pure_map, PMF.bind_const]
  | coin n k ih =>
    simp only [inner_coin]
    show ((PMF.uniformOfFintype _).bind fun i => distM H (Over.inner (k i) (keyedBy F) T)).map _ = _
    rw [PMF.map_bind, funext fun i => ih i T, PMF.bind_comm]
    refine congrArg _ (funext fun u => ?_)
    show _ = ((PMF.uniformOfFintype _).bind fun i => distM H (Over.inner (k i) (fixedKeys F T u) ())).map _
    rw [PMF.map_bind]
  | ask y k ih =>
    cases y with
    | base a =>
      rw [inner_base, lawM_bind, PMF.map_bind, funext fun i => ih i T, PMF.bind_comm]
      refine congrArg _ (funext fun u => ?_)
      rw [inner_base, lawM_bind, PMF.map_bind]
    | ora y =>
      rw [inner_ora, lawM_bind]
      cases hT : T y.1 with
      | some v =>
        have h0 : distM H (keyedBy F y T) = .pure (F v y.2, T) := by
          simp only [keyedBy, lawM_map, lawM_lazily, hT, Option.elim, PMF.pure_map]
        rw [h0, PMF.pure_bind, ih _ T]
        refine congrArg _ (funext fun u => ?_)
        simp only [inner_ora, lawM_bind, fixedKeys, hT, Option.getD_some, lawM_pure, PMF.pure_bind]
      | none =>
        have h0 : distM H (keyedBy F y T) = (Common.unif K).map fun v => (F v y.2, update T y.1 (some v)) := by
          simp only [keyedBy, lawM_map, lawM_lazily, hT, Option.elim, PMF.map_comp]; rfl
        rw [h0, PMF.bind_map]
        simp only [Function.comp_def, PMF.map_bind, ih _ (update T y.1 (some _))]
        refine ext_mean fun g => ?_
        rw [mean_bind, mean_bind, mean_flat_update y.1, mean_comm]
        refine congrArg _ (funext fun a => ?_)
        rw [mean_bind]
        refine congrArg _ (funext fun u => ?_)
        have hfix : fixedKeys F T (update u y.1 a) = fixedKeys F (update T y.1 (some a)) u := by
          funext y' _
          unfold fixedKeys
          by_cases e : y'.1 = y.1
          · rw [e]; simp [hT]
          · simp [update_of_ne e]
        rw [inner_ora, lawM_bind, hfix]
        have h1 : fixedKeys F (update T y.1 (some a)) u y () = pure (F a y.2, ()) := by simp [fixedKeys]
        rw [h1, lawM_pure, PMF.pure_bind]
theorem eager_prf {ι K : Type} [Fintype ι] [Fintype K] [Nonempty K] (F : K → (x : X) → V x)
    (p : Over (fun y : ι × X => V y.2) β) :
    distM H (Over.under p Coin.call (fun y T => (fun r => (F r.1 y.2, r.2)) <$> lazily (V := fun _ => K) y.1 T) fun _ => none) =
      (Common.unif (ι → K)).bind fun u => distM H (Over.under p Coin.call (fun y _ => pure (F (u y.1) y.2, ())) ()) := by
  simp only [Over.under_eq, lawM_map]
  exact eager_prf_gen H F p fun _ => none

end MoulinUnaided.Whole.Pairwise
