import Gyre.Async.Proof.Arith.Base2
import Gyre.Async.Proof.Circuit.Plan
open Gyre.Async.Arith Common Common.Coin

noncomputable section
namespace Gyre.Async.Circuit
open Classical Finset
open scoped ENNReal

variable {α β γ : Type} {n : ℕ} {H : Bytes → Out}

theorem distH_pure (a : α) : distH H (pure a) = .pure a := rfl
theorem distH_ret (a : α) : distH H (.ret a) = .pure a := rfl
theorem distH_coin (k : Fin (n + 1) → Coin.P α) :
    distH H (.coin n k) = (PMF.uniformOfFintype (Fin (n + 1))).bind fun i => distH H (k i) := rfl
theorem distH_bind (p : Coin.P α) (f : α → Coin.P β) : distH H (p >>= f) = (distH H p).bind fun a => distH H (f a) := by
  induction p with
  | ret a => rw [distH_ret, PMF.pure_bind]; rfl
  | coin n k ih =>
    rw [distH_coin, PMF.bind_bind]
    exact (distH_coin _).trans (congrArg _ (funext ih))
  | ask x k ih => exact ih _
theorem distH_call (x : Bytes) : distH H (Coin.call x) = .pure (H x) := rfl
theorem distH_call_bind (x : Bytes) (f : Out → Coin.P α) : distH H (Coin.call x >>= f) = distH H (f (H x)) := rfl
theorem distH_map (f : α → β) (p : Coin.P α) : distH H (f <$> p) = (distH H p).map f := distH_bind p _
theorem distH_unif_bind (β : Type) [Fintype β] [Nonempty β] (f : β → Coin.P α) :
    distH H (Coin.unif β >>= f) = (PMF.uniformOfFintype β).bind fun b => distH H (f b) := dist_unif_bind β f _
theorem distH_unif (β : Type) [Fintype β] [Nonempty β] : distH H (Coin.unif β) = PMF.uniformOfFintype β := by
  have := distH_unif_bind (H := H) β pure
  rwa [bind_pure, show (fun b => distH H (pure b)) = PMF.pure from rfl, PMF.bind_pure] at this
theorem distH_challenge_bind (mu : Bytes) (w1 : Vec 6 (ZMod 16)) (f : Bytes × (Fin 256 → Fq) → Coin.P α) :
    distH H (challenge mu w1 >>= f) = distH H (f (ctOf H mu w1, Arith.sampleInBall (H (ctOf H mu w1)))) := rfl
theorem distH_of_eqv {p p' : Coin.P α} (h : Eqv p p') : distH H p = distH H p' := by
  have point (p : Coin.P α) (a : α) : distH H (p >>= fun x => pure (decide (x = a))) true = distH H p a := by
    rw [distH_bind, PMF.bind_apply, tsum_eq_single a]
    · simp [distH_ret]
    · intro b hb; simp [distH_ret, hb]
  ext a
  rw [← point p a, ← point p' a]
  exact congrArg (· true) (h (fun x => pure (decide (x = a))) fun x => some (H x))
theorem leaf_of_distH {p : Coin.P α} {a : α} (h : a ∈ (distH H p).support) : Leaf p a := by
  induction p with
  | ret b => rw [distH_ret, PMF.mem_support_pure_iff] at h; exact h ▸ Leaf.ret _
  | coin n k ih =>
    rw [distH_coin, PMF.mem_support_bind_iff] at h
    obtain ⟨i, -, hi⟩ := h
    exact Base.leaf_coin.2 ⟨i, ih i hi⟩
  | ask x k ih => exact Base.leaf_ask.2 ⟨_, ih _ h⟩
theorem distH_bind_right {p : Coin.P α} {f g : α → Coin.P β} (h : ∀ a ∈ (distH H p).support, distH H (f a) = distH H (g a)) :
    distH H (p >>= f) = distH H (p >>= g) := by rw [distH_bind, distH_bind]; exact Base.bind_congr h
theorem distH_drop (p : Coin.P α) (p' : Coin.P β) : distH H (p >>= fun _ => p') = distH H p' := by
  rw [distH_bind, PMF.bind_const]
theorem probH_le_one (p : Coin.P Bool) : probH H p ≤ 1 := PMF.coe_le_one _ _
theorem probH_ne_top (p : Coin.P Bool) : probH H p ≠ ⊤ := PMF.apply_ne_top _ _
theorem PrH_eq (p : Coin.P Bool) : PrH H p = (probH H p).toReal := rfl
theorem probH_bind (p : Coin.P α) (f : α → Coin.P Bool) : probH H (p >>= f) = ∑' a, distH H p a * probH H (f a) := by
  rw [probH, distH_bind, PMF.bind_apply]; rfl
theorem probH_bind_le {p : Coin.P α} {f g : α → Coin.P Bool} (h : ∀ a ∈ (distH H p).support, probH H (f a) ≤ probH H (g a)) :
    probH H (p >>= f) ≤ probH H (p >>= g) := by
  rw [probH_bind, probH_bind]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ (distH H p).support
  · exact mul_le_mul_right (h a ha) _
  · rw [(PMF.apply_eq_zero_iff _ _).2 ha, zero_mul, zero_mul]
theorem serve_map {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ))
    (f : α → β) (p : Coin.Prog Q R α) (s : σ) : (f <$> p).serve h s = (fun r => (f r.1, r.2)) <$> p.serve h s := by
  induction p generalizing s with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask x k ih =>
    show (h x s >>= fun r => (f <$> k r.1).serve h r.2) = _
    rw [serve_ask, map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem probH_pure (b : Bool) : probH H (pure b) = if b then 1 else 0 := by
  cases b <;> simp [probH, distH_ret]
theorem calls_map {Q : Type} {R : Q → Type} {c : Q → Bool} {p : Coin.Prog Q R α} {m : ℕ} (f : α → β) (hp : p.Calls c m) :
    (f <$> p).Calls c m := Calls.bind (m' := 0) hp fun _ _ => trivial

end Gyre.Async.Circuit
