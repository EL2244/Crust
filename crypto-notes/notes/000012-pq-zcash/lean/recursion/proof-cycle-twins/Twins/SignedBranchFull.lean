import Twins.FullTwinHandles
import Twins.AuthoritySigning
/-! Over the signed branch in full twins. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} [Fintype T.V] [Nonempty T.V]
theorem splice_signed_full {Sec Pub St Γ Ξ Sd VK Sg : Type} [Fintype Sec] [Nonempty Sec] {n Q Q' : ℕ} {p κ : ℝ}
    (su : (Fin n → T.V) × Sec → P T (Pub × St)) (S : Pub → Sys T) (V0 : Pub → L T) (ev : Pub → L T → T.C → T.V → Prop)
    {acc : Pub → L T → Node T → Prop} {sz : Pub → L T → ℕ} {X : Pub → L T → Ξ}
    {G : Pub → (T.C → Option T.V) → List (Row T) → Ξ → Prop} (h0 : 0 ≤ κ)
    (H : ∀ b, (S b).TwinX (acc b) (ev b) (sz b) (X b) (G b) Q κ) (dv : St → T.Root → P T (Sg × St))
    (av : ∀ b s r, (S b).Avoids (dv s r)) (Z : Pub → Signed T Sd VK Sg) (pl : ∀ b, (Z b).Plants (S b))
    (A : Pub → Game T.C T.V T.Root Sg Γ)
    (hb : ∀ s o D, Ends (su s) [] (some o) D → UptoX (sz o.1) (ev o.1) ((A o.1).play dv o.2 []) D Q)
    (d : ∀ b c, (S b).isApp c → (S b).parse c = none) (blocks : Γ → List (Node T))
    (spl : Pub → Γ × List (T.Root × Sg) → (T.C → Option T.V) → Prop) (S0 : Sys T) (dg : ∀ g, dens (fun v => S0.dg v = g) ≤ p)
    (hn : Pub → Fin n → T.V) (hs : ∀ s o D, Ends (su s) [] (some o) D → hn o.1 = s.1)
    (hq : ∀ s r E, Ends ((su s).bind fun o => (A o.1).play dv o.2 []) [] r E → S0.size E ≤ Q')
    (Ap : ∀ b B x l y, (S b).Const B → G b B l y → (Z b).End (S b) B (blocks x.1) l (x.2.map (·.1)) → (S b).Clean B →
      spl b x B → S0.Hit (hn b) B) :
    let F := fun b => (A b).forger (fun γ tr W => (Z b).first ((S b).gr W Q (blocks γ)) (tr.map (·.1))) [] (V0 b)
    game su dv A (fun b x E => (∀ u ∈ blocks x.1, acc b E u) ∧ spl b x (get E)) ≤ κ +
      setup su (fun o D => if (S o.1).View (V0 o.1) D ∧ Free (ev o.1) D then 0 else 1) +
      game su dv F (fun b x E => (Z b).Forge x (get E)) + game su dv F (fun b x E => Free (ev b) E ∧ (Z b).Second x.1 (get E)) +
      (n * Q' * p + n ^ 2 * p) :=
  (game_or su dv A (G := fun _ _ _ => False) fun b x E a => by_contra fun n => by
    simp only [not_or, not_and, not_forall, not_not] at n
    obtain ⟨k, fr, g, e⟩ := n.1 a.1
    exact n.2.2 (Ap b _ x _ _ (k.const fr) g e (clean (d b) (fr.mono (H b).covers)) a.2)).trans
    (add_le_add (add_le_of_le_of_nonpos (signedX su dv S V0 Z pl H av blocks A h0 hb) (div_nonpos_of_nonpos_of_nonneg
      (Finset.sum_nonpos fun _ _ => ex_le fun r _ _ => by cases r <;> simp [prr, ex_zero]) (Nat.cast_nonneg _)))
      (handles_signed S0 dg su dv A hn hs hq))
end LazyTwins.Sys
