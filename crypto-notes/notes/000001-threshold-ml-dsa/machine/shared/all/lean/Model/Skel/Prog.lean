import Model.Skel.Dom
namespace Skel
open Dist

theorem RenyiLe.mix_supp {α β : Type} {b : Nat} {R : Rat} (d : Dist β) {k k' : β → Dist α}
    (hR : 0 ≤ R) (hk : ∀ x, d.Supp x → RenyiLe b (k x) (k' x) R) :
    RenyiLe b (d.bind k) (d.bind k') R := by
  classical
  have h := RenyiLe.mix (b := b) d (k := fun x => if d.Supp x then k x else Dist.zero) (k' := k') hR
    (fun x => by
      by_cases hx : d.Supp x
      · simp only [hx, if_true]; exact hk x hx
      · simp only [hx, if_false]; exact (RenyiLe.zero_left b _).mono hR)
  refine h.congr (fun f => ?_) (Eqv.refl _)
  simp only [E_bind]; exact E_congr_supp (fun x hx => by simp [hx])

open Prog in
theorem compose_renyi {Q A α σ : Type} {b : Nat} {R : Rat} (hR : 1 ≤ R) (c : Q → Nat)
    {stP stQ : Step σ Q A} (h : ∀ s q, RenyiLe b (stP s q) (stQ s q) (R ^ c q))
    (T : Prog Q A α) (n : Nat) (hT : Budget c T n) (s : σ) :
    RenyiLe b (T.run stP s) (T.run stQ s) (R ^ n) := by
  have hR0 : (0 : Rat) ≤ R := by grind
  induction T generalizing n s with
  | ret x => exact (RenyiLe.refl b _).mono (one_le_pow hR n)
  | ask q k ih =>
    have := (h s q).bind (Rat.pow_nonneg (n := n - c q) hR0)
      (fun r => ih r.1 (n - c q) (hT.2 r.1) r.2)
    rw [← pow_add', Nat.add_sub_cancel' hT.1] at this
    exact this
  | coin d k ih => exact RenyiLe.mix_supp d (Rat.pow_nonneg hR0) (fun x hx => ih x n (hT x hx) s)

open Prog in
theorem compose_close {Q A α σ : Type} (c₁ c₂ : Q → Nat) (Φ : σ → Nat → Nat → Rat)
    (hΦ : ∀ s n m, 0 ≤ Φ s n m) {st₁ st₂ : Step σ Q A}
    (h : ∀ s q n m, c₁ q ≤ n → c₂ q ≤ m → ∃ δ, Close δ (st₁ s q) (st₂ s q) ∧ δ ≤ Φ s n m ∧
      ∀ r, (st₁ s q).Supp r → δ + Φ r.2 (n - c₁ q) (m - c₂ q) ≤ Φ s n m)
    (T : Prog Q A α) (n m : Nat) (h₁ : Budget c₁ T n) (h₂ : Budget c₂ T m) (s : σ) :
    Close (Φ s n m) (T.run st₁ s) (T.run st₂ s) := by
  induction T generalizing n m s with
  | ret x => exact (Close.refl _).mono (hΦ s n m)
  | ask q k ih =>
    obtain ⟨δ, hc, hδ, hr⟩ := h s q n m h₁.1 h₂.1
    have := hc.bind (δ' := Φ s n m - δ) (by grind)
      (fun r hs => (ih r.1 _ _ (h₁.2 r.1) (h₂.2 r.1) r.2).mono (by have := hr r hs; grind))
    exact this.mono (by grind)
  | coin d k ih => exact Close.mix d (hΦ s n m) (fun x hx => ih x n m (h₁ x hx) (h₂ x hx) s)

end Skel
