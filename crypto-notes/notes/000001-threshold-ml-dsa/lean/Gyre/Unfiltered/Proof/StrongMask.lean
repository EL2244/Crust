import Gyre.Unfiltered.Proof.CarryDigits
import Gyre.Unfiltered.Proof.Mask
import Gyre.Unfiltered.Proof.StrongMaskFresh
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset
open scoped ENNReal

namespace StrongMask
open Gyre.Unfiltered.Mask

variable (𝒜 : Attacker) (τ : ℕ) (A : Mat)
attribute [local irreducible] Coin.unif setup

def others (s1 : Vec 5 Fq) (t : Vec 6 Fq) : Finisher := drawFree A s1 (t - A.app s1) 0 (fun _ => none) (· < τ)
def tryWith (b : Option (Vec 6 Fq)) (sw : Prop) (i : Input (Vec 5 Fq × Vec 6 Fq)) : Coin.P (Attempt × St) :=
  drawFree A i.1.1 (i.1.2 - A.app i.1.1) 0 (fun _ => b) (fun _ => sw) i.2.1 i.2.2.1 i.2.2.2
def tryFlat (sw : Prop) (i : Input (Vec 5 Fq × Vec 6 Fq)) : Coin.P (Attempt × St) := flat sw i.2.1 i.2.2.1 i.2.2.2
def around (G : Input (Vec 5 Fq × Vec 6 Fq) → Coin.P (Attempt × St)) : Coin.P Bool := listingAt 𝒜 A τ (others τ A) G

theorem once_around : OnceAt τ (around 𝒜 τ A) := once_listingAt 𝒜 A τ fun _ _ => keeping_drawFree _ _ _ _ _ _

theorem keeps_try (b : Option (Vec 6 Fq)) (sw : Prop) (i : Input (Vec 5 Fq × Vec 6 Fq)) (c : Attempt × St)
    (h : Leaf (tryWith A b sw i) c) : c.2.msgs = i.2.1.msgs := keeping_drawFree _ _ _ _ _ _ _ _ _ _ h

theorem keeps_drawn (D : Coin.P (Vec 6 Fq)) (sw : Prop) (i : Input (Vec 5 Fq × Vec 6 Fq)) (c : Attempt × St)
    (h : Leaf (D >>= fun b => tryWith A (some (b + 1)) sw i) c) : c.2.msgs = i.2.1.msgs := by
  obtain ⟨b, -, h⟩ := leaf_bind.1 h
  exact keeps_try A _ sw i c h

theorem game_around {b : ℕ → Option (Vec 6 Fq)} {swap : ℕ → Prop} {b₀ : Option (Vec 6 Fq)} {sw : Prop}
    (h : ∀ j, j ≠ τ → b j = none ∧ (swap j ↔ j < τ)) (hb : b τ = b₀) (hs : swap τ ↔ sw) :
    gameListing 𝒜 A (fun s1 t => drawFree A s1 (t - A.app s1) 0 b swap) false (winsStrongly A) =
      around 𝒜 τ A (tryWith A b₀ sw) := by
  unfold around listingAt
  refine congrArg (fun F => gameListing 𝒜 A F false (winsStrongly A)) (funext₂ fun s1 t => funext fun s => ?_)
  unfold switch
  split
  · next e =>
    subst e
    exact drawFree_congr (b' := fun _ => b₀) (swap' := fun _ => sw) _ _ _ _ hb hs
  · next e => exact drawFree_congr _ _ _ _ (h _ e).1 (h _ e).2

theorem toMasks_eq (sw : Bool) (b : Vec 6 Fq) :
    toMasks' 𝒜 τ sw A b = around 𝒜 τ A (tryWith A (some (b + 1)) (sw = true)) :=
  game_around 𝒜 τ A (fun j hj => by simp [hj]) (if_pos rfl) (by simp)

theorem toMasks_drawn (sw : Bool) (D : Coin.P (Vec 6 Fq)) : Eqv (D >>= toMasks' 𝒜 τ sw A)
    (around 𝒜 τ A fun i => D >>= fun b => tryWith A (some (b + 1)) (sw = true) i) := by
  rw [show toMasks' 𝒜 τ sw A = _ from funext (toMasks_eq 𝒜 τ A sw)]
  exact (once_around 𝒜 τ A).move D _ fun b => keeps_try A _ _

theorem true_samples : Balance (keyedListing 𝒜 (· < τ)) (Coin.unif Mat >>= fun A => Mask.sample A >>= toMasks' 𝒜 τ true A)
    (keyedListing 𝒜 (· < τ + 1)) (Coin.unif Mat >>= fun A => Mask.sample A >>= toMasks' 𝒜 τ false A) := by
  refine Balance.bind fun A _ => Balance.eqv ?_
    (Eqv.of_eq (game_around 𝒜 τ A (b₀ := none) (sw := false = true) (fun j _ => ⟨rfl, Iff.rfl⟩) rfl (by simp)))
    (toMasks_drawn 𝒜 τ A true _)
    (Eqv.of_eq (game_around 𝒜 τ A (b₀ := none) (sw := true = true) (fun j _ => ⟨rfl, by omega⟩) rfl (by simp)))
    (toMasks_drawn 𝒜 τ A false _)
  exact (once_around 𝒜 τ A).balance (keeps_try A _ _) (keeps_drawn A _ _) (keeps_try A _ _) (keeps_drawn A _ _)
    fun i _ K => try_balance A _ _ _ _ _ _ _ _ K

theorem toMasks_flat (sw : Bool) :
    Eqv (Coin.unif (Vec 6 Fq) >>= toMasks' 𝒜 τ sw A) (around 𝒜 τ A (tryFlat (sw = true))) :=
  (toMasks_drawn 𝒜 τ A sw _).trans ((once_around 𝒜 τ A).eqv (keeps_drawn A _ _)
    (fun _ _ h => keeping_flat _ _ _ _ _ h) fun _ _ => try_flat A _ _ _ _ _ _)

theorem around_le {qH N : ℕ} (h : ∀ rho t v, Caps (𝒜 rho A t v) qH N) :
    prob (around 𝒜 τ A (tryFlat False)) (fun _ => none) ≤
      prob (around 𝒜 τ A (tryFlat True)) (fun _ => none) + (qH + 3 * N + 4 : ℕ) * (2 ^ 6144)⁻¹ := by
  unfold around listingAt
  rw [gameListing_eq, gameListing_eq]
  refine Met.noAsk_le (.unif _) fun rho _ => Met.noAsk_le (NoAsk.setup A) fun r _ => ?_
  obtain ⟨v, _ | key⟩ := r
  · exact le_self_add
  · exact play_le ((finLe_drawFree _ A _ _ _ _ _).switch (finLe_flat encodings _)) A rho key.2 (h rho key.2 v)

theorem uniform_samples {qH N : ℕ} (h : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) :
    prob (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= toMasks' 𝒜 τ false A) (fun _ => none) ≤
      prob (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= toMasks' 𝒜 τ true A) (fun _ => none)
        + (qH + 3 * N + 4 : ℕ) * (2 ^ 6144)⁻¹ := by
  refine Met.noAsk_le (.unif _) fun A _ => ?_
  rw [(toMasks_flat 𝒜 τ A false).prob, (toMasks_flat 𝒜 τ A true).prob, eq_false Bool.false_ne_true, eq_self true]
  exact around_le 𝒜 τ A fun rho t v => h rho A t v

theorem Pr_le {p p' : Coin.P Bool} {n e : ℕ} (h : prob p (fun _ => none) ≤ prob p' (fun _ => none) + n * (2 ^ e)⁻¹) :
    Coin.Pr p ≤ Coin.Pr p' + n / 2 ^ e := by
  have h1 : prob p' (fun _ => none) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one p' _)
  have h2 : (n * (2 ^ e)⁻¹ : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 (pow_ne_zero _ two_ne_zero))
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) h
  rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ← div_eq_mul_inv] at this

end StrongMask
open Gyre.Unfiltered.StrongMask

theorem strongAll : StrongAll := by
  intro 𝒜 qH N h
  unfold keyedListing
  refine congrArg (fun f => Coin.Pr (Coin.unif Mat >>= f)) (funext fun A => ?_)
  exact gameListing_cap 𝒜 A (fun rho t v => (h rho A t v).2) (fun _ _ => keeping_drawFree _ _ _ _ _ _)
    fun _ _ _ hs => drawFree_congr _ _ _ _ rfl (iff_true_intro hs)

theorem strongMask : StrongMask := by
  intro 𝒜 qH N τ h
  have h1 := (true_samples 𝒜 τ).Pr
  have h2 := Pr_le (uniform_samples 𝒜 τ h)
  rw [Fintype.sum_bool, Mask.mlwe_eq, Mask.mlwe_eq]
  push_cast at h2
  generalize ((qH : ℝ) + 3 * N + 4) / 2 ^ 6144 = ε at h2 ⊢
  linarith [le_abs_self (Coin.Pr (Coin.unif Mat >>= fun A => Mask.sample A >>= toMasks' 𝒜 τ false A) -
      Coin.Pr (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= toMasks' 𝒜 τ false A)),
    neg_le_abs (Coin.Pr (Coin.unif Mat >>= fun A => Mask.sample A >>= toMasks' 𝒜 τ true A) -
      Coin.Pr (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= toMasks' 𝒜 τ true A))]

end Gyre.Unfiltered
