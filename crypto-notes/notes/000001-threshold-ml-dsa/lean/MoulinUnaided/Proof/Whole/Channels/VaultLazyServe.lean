import MoulinUnaided.Proof.Whole.Channels.VaultLazyBase
open _root_.Common Common.Coin Shared.Circuit Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset Function
open scoped ENNReal
variable {X Y β γ σ σ' : Type} {V : X → Type} {W : Y → Type} (H : Bytes → Out)

def Only {Q : Type} {R : Q → Type} (ok : Q → Prop) : Coin.Prog Q R β → Prop
  | .ret _ => True
  | .coin _ k => ∀ i, Only ok (k i)
  | .ask x k => ok x ∧ ∀ r, Only ok (k r)
theorem serve_along {Q : Type} {R : Q → Type} (ok : Q → Prop) (h : (x : Q) → σ → M (R x × σ)) (h' : (x : Q) → σ' → M (R x × σ'))
    (φ : σ → σ') (e : ∀ x s, ok x → distM H (h' x (φ s)) = (distM H (h x s)).map fun r => (r.1, φ r.2))
    (p : Coin.Prog Q R β) (hp : Only ok p) (s : σ) :
    distM H (p.serve h' (φ s)) = (distM H (p.serve h s)).map fun r => (r.1, φ r.2) := by
  induction p generalizing s with
  | ret b => simp only [serve_ret]; show PMF.pure _ = (PMF.pure _).map _; rw [PMF.pure_map]
  | coin n k ih =>
    simp only [serve_coin]
    show (PMF.uniformOfFintype _).bind (fun i => distM H ((k i).serve h' (φ s))) =
      ((PMF.uniformOfFintype _).bind fun i => distM H ((k i).serve h s)).map _
    rw [PMF.map_bind]; exact congrArg _ (funext fun i => ih i (hp i) s)
  | ask x k ih =>
    simp only [serve_ask, lawM_bind, e x s hp.1, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (hp.2 r.1) r.2)
theorem Only.bind {Q : Type} {R : Q → Type} {ok : Q → Prop} {p : Coin.Prog Q R β} {f : β → Coin.Prog Q R γ} (hp : Only ok p)
    (hf : ∀ a, Leaf p a → Only ok (f a)) : Only ok (p >>= f) := by
  induction p with
  | ret b => exact hf b (.ret b)
  | coin n k ih => exact fun i => ih i (hp i) fun a ha => hf a (.coin i ha)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r) fun a ha => hf a (.ask r ha)⟩
theorem only_serve {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (ok : Q' → Prop) (I : σ → Prop)
    (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (hh : ∀ x s, I s → Only ok (h x s) ∧ ∀ r, Leaf (h x s) r → I r.2)
    (p : Coin.Prog Q R β) (s : σ) (hs : I s) : Only ok (p.serve h s) := by
  induction p generalizing s with
  | ret b => trivial
  | coin n k ih => exact fun i => ih i s hs
  | ask x k ih => exact Only.bind (hh x s hs).1 fun r hr => ih r.1 r.2 ((hh x s hs).2 r hr)

def Over.hand {Q' : Type} {R' : Q' → Type} (lift : (a : Ask) → Coin.Prog Q' R' a.Reply) (h : (x : X) → σ → Coin.Prog Q' R' (V x × σ)) :
    (y : With X) → σ → Coin.Prog Q' R' (With.Reply V y × σ)
  | .base a, s => (·, s) <$> lift a
  | .ora x, s => h x s
theorem Over.under_hand {Q' : Type} {R' : Q' → Type} (p : Over V β) (lift : (a : Ask) → Coin.Prog Q' R' a.Reply)
    (h : (x : X) → σ → Coin.Prog Q' R' (V x × σ)) (s : σ) : Over.under p lift h s = Prod.fst <$> p.serve (Over.hand lift h) s := by
  rfl
theorem inner_map (f : β → γ) (q : Over V β) (h : (x : X) → σ → M (V x × σ)) (s : σ) :
    Over.inner (f <$> q) h s = (fun r => (f r.1, r.2)) <$> Over.inner q h s := by
  rw [map_def, inner_bind]; rfl
theorem under_under' {σ₁ : Type} (p : Over V β) (h₁ : (x : X) → σ₁ → Over W (V x × σ₁)) (h₂ : (y : Y) → σ → M (W y × σ))
    (s₁ : σ₁) (s : σ) : distM H (Over.under (Over.under p (fun a => Coin.call (With.base a)) h₁ s₁) Coin.call h₂ s) =
      distM H (Over.under p Coin.call (fun x w => (fun r => (r.1.1, r.1.2, r.2)) <$> Over.inner (h₁ x w.1) h₂ w.2) (s₁, s)) := by
  have key : ∀ (q : Over V β) (s₁ : σ₁) (s : σ), Over.inner (q.serve (Over.hand (fun a => Coin.call (With.base a)) h₁) s₁) h₂ s =
      (fun r => ((r.1, r.2.1), r.2.2)) <$>
        Over.inner q (fun x w => (fun r => (r.1.1, r.1.2, r.2)) <$> Over.inner (h₁ x w.1) h₂ w.2) (s₁, s) := by
    intro q
    induction q with
    | ret b => intro s₁ s; rfl
    | coin n k ih => intro s₁ s; simp only [serve_coin, inner_coin, ih]; rfl
    | ask y k ih =>
      intro s₁ s
      cases y with
      | base a =>
        simp only [serve_ask, Over.hand, inner_map, inner_bind, inner_base]
        simp only [map_def, bind_assoc, pure_bind, ih]
        rfl
      | ora x =>
        simp only [serve_ask, Over.hand, inner_ora]
        rw [inner_bind]
        simp only [map_def, bind_assoc, pure_bind, ih]
  rw [Over.under_eq, Over.under_eq, Over.under_hand, inner_map, key]
  simp only [Functor.map_map]
theorem under_under (p : Over V β) (h₁ : (x : X) → Unit → Over W (V x × Unit)) (h₂ : (y : Y) → σ → M (W y × σ)) (s : σ) :
    distM H (Over.under (Over.under p (fun a => Coin.call (With.base a)) h₁ ()) Coin.call h₂ s) =
      distM H (Over.under p Coin.call (fun x s => (fun r => (r.1.1, r.2)) <$> Over.inner (h₁ x ()) h₂ s) s) := by
  have key : ∀ (q : Over V β) (s : σ), Over.inner (q.serve (Over.hand (fun a => Coin.call (With.base a)) h₁) ()) h₂ s =
      (fun r => ((r.1, ()), r.2)) <$>
        Over.inner q (fun x s => (fun r => (r.1.1, r.2)) <$> Over.inner (h₁ x ()) h₂ s) s := by
    intro q
    induction q with
    | ret b => intro s; rfl
    | coin n k ih => intro s; simp only [serve_coin, inner_coin, ih]; rfl
    | ask y k ih =>
      intro s
      cases y with
      | base a =>
        simp only [serve_ask, Over.hand, inner_map, inner_bind, inner_base]
        simp only [map_def, bind_assoc, pure_bind, ih]
        rfl
      | ora x =>
        simp only [serve_ask, Over.hand, inner_ora]
        rw [inner_bind]
        simp only [map_def, bind_assoc, pure_bind, ih]
  rw [Over.under_eq, Over.under_eq, Over.under_hand, inner_map, key]
  simp only [Functor.map_map]
end MoulinUnaided.Whole.Pairwise
