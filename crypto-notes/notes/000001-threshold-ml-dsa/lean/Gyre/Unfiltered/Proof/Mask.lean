import Gyre.Unfiltered.Proof.MaskTry
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered
open Classical Finset
open scoped ENNReal

namespace Mask

variable (𝒜 : Attacker) (τ : ℕ) (A : Mat)

def others (s1 : Vec 5 Fq) (t : Vec 6 Fq) : Finisher := draw A s1 (t - A.app s1) 0 (fun _ => none) (· < τ)
def tryWith (b : Option (Vec 6 Fq)) (sw : Prop) (i : Input (Vec 5 Fq × Vec 6 Fq)) : Coin.P (Attempt × St) :=
  draw A i.1.1 (i.1.2 - A.app i.1.1) 0 (fun _ => b) (fun _ => sw) i.2.1 i.2.2.1 i.2.2.2
def around (G : Input (Vec 5 Fq × Vec 6 Fq) → Coin.P (Attempt × St)) : Coin.P Bool := gameAt 𝒜 A τ (others τ A) G

theorem once_around : OnceAt τ (around 𝒜 τ A) := once_game 𝒜 A τ fun _ _ => keeping_draw _ _ _ _ _ _

theorem keeps_try (b : Option (Vec 6 Fq)) (sw : Prop) (i : Input (Vec 5 Fq × Vec 6 Fq)) (c : Attempt × St)
    (h : Leaf (tryWith A b sw i) c) : c.2.msgs = i.2.1.msgs := keeping_draw _ _ _ _ _ _ _ _ _ _ h

theorem keeps_drawn (D : Coin.P (Vec 6 Fq)) (sw : Prop) (i : Input (Vec 5 Fq × Vec 6 Fq)) (c : Attempt × St)
    (h : Leaf (D >>= fun b => tryWith A (some (b + 1)) sw i) c) : c.2.msgs = i.2.1.msgs := by
  obtain ⟨b, -, h⟩ := leaf_bind.1 h
  exact keeps_try A _ sw i c h

theorem game_around {b : ℕ → Option (Vec 6 Fq)} {swap : ℕ → Prop} {b₀ : Option (Vec 6 Fq)} {sw : Prop}
    (h : ∀ j, j ≠ τ → b j = none ∧ (swap j ↔ j < τ)) (hb : b τ = b₀) (hs : swap τ ↔ sw) :
    game 𝒜 A (fun s1 t => (t, draw A s1 (t - A.app s1) 0 b swap)) false (wins A) = around 𝒜 τ A (tryWith A b₀ sw) := by
  unfold around gameAt
  refine congrArg (fun use => game 𝒜 A use false (wins A)) (funext₂ fun s1 t => Prod.ext rfl (funext fun s => ?_))
  unfold switch
  dsimp only
  split
  · next e =>
    subst e
    exact draw_congr (b' := fun _ => b₀) (swap' := fun _ => sw) _ _ _ _ hb hs
  · next e => exact draw_congr _ _ _ _ (h _ e).1 (h _ e).2

theorem toMasks_eq (sw : Bool) (b : Vec 6 Fq) :
    toMasks 𝒜 τ sw A b = around 𝒜 τ A (tryWith A (some (b + 1)) (sw = true)) :=
  game_around 𝒜 τ A (fun j hj => by simp [hj]) (if_pos rfl) (by simp)

theorem toMasks_drawn (sw : Bool) (D : Coin.P (Vec 6 Fq)) : Eqv (D >>= toMasks 𝒜 τ sw A)
    (around 𝒜 τ A fun i => D >>= fun b => tryWith A (some (b + 1)) (sw = true) i) := by
  rw [show toMasks 𝒜 τ sw A = _ from funext (toMasks_eq 𝒜 τ A sw)]
  exact (once_around 𝒜 τ A).move D _ fun b => keeps_try A _ _

theorem true_samples : Balance (keyed 𝒜 (· < τ)) (Coin.unif Mat >>= fun A => sample A >>= toMasks 𝒜 τ true A)
    (keyed 𝒜 (· < τ + 1)) (Coin.unif Mat >>= fun A => sample A >>= toMasks 𝒜 τ false A) := by
  refine Balance.bind fun A _ => Balance.eqv ?_
    (Eqv.of_eq (game_around 𝒜 τ A (b₀ := none) (sw := false = true) (fun j _ => ⟨rfl, Iff.rfl⟩) rfl (by simp)))
    (toMasks_drawn 𝒜 τ A true _)
    (Eqv.of_eq (game_around 𝒜 τ A (b₀ := none) (sw := true = true) (fun j _ => ⟨rfl, by omega⟩) rfl (by simp)))
    (toMasks_drawn 𝒜 τ A false _)
  exact (once_around 𝒜 τ A).balance (keeps_try A _ _) (keeps_drawn A _ _) (keeps_try A _ _) (keeps_drawn A _ _)
    fun i _ K => try_balance A _ _ _ _ _ _ _ _ K

theorem uniform_samples (h : UniformView) : Eqv (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= toMasks 𝒜 τ true A)
    (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= toMasks 𝒜 τ false A) :=
  Eqv.bind_right fun A _ => (toMasks_drawn 𝒜 τ A true _).trans
    (((once_around 𝒜 τ A).eqv (keeps_drawn A _ _) (keeps_drawn A _ _) fun _ _ => try_uniform A _ _ h _ _ _ _ _).trans
      (toMasks_drawn 𝒜 τ A false _).symm)

theorem Balance.Pr {p₁ p₂ p₃ p₄ : Coin.P Bool} (h : Balance p₁ p₂ p₃ p₄) : Coin.Pr p₁ + Coin.Pr p₂ = Coin.Pr p₃ + Coin.Pr p₄ := by
  have fin (p : Coin.P Bool) : prob p (fun _ => none) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one p _)
  simp only [Pr_eq]
  rw [← ENNReal.toReal_add (fin _) (fin _), ← ENNReal.toReal_add (fin _) (fin _), h]

theorem mlwe_eq (D : Mat → Vec 6 Fq → Coin.P Bool) : mlwe (box 5 (-16) 31) (box 6 (-64) 127) D =
    |Coin.Pr (Coin.unif Mat >>= fun A => sample A >>= D A) - Coin.Pr (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= D A)| := by
  simp only [mlwe, sample, bind_assoc, pure_bind]

end Mask
open Gyre.Unfiltered.Mask

theorem hopAll : HopAll := by
  intro 𝒜 qH N h
  unfold keyed
  refine congrArg (fun f => Coin.Pr (Coin.unif Mat >>= f)) (funext fun A => ?_)
  exact game_congr_cap 𝒜 A (fun rho t v => (h rho A t v).2) (fun _ _ => keeping_draw _ _ _ _ _ _)
    fun _ _ _ hs => draw_congr _ _ _ _ rfl (iff_true_intro hs)

theorem hopMask : UniformView → HopMask := by
  intro h 𝒜 τ
  have h1 := (true_samples 𝒜 τ).Pr
  have h2 := (uniform_samples 𝒜 τ h).Pr
  rw [Fintype.sum_bool, mlwe_eq, mlwe_eq, h2]
  linarith [le_abs_self (Coin.Pr (Coin.unif Mat >>= fun A => Unfiltered.Mask.sample A >>= toMasks 𝒜 τ false A) -
      Coin.Pr (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= toMasks 𝒜 τ false A)),
    neg_le_abs (Coin.Pr (Coin.unif Mat >>= fun A => Unfiltered.Mask.sample A >>= toMasks 𝒜 τ true A) -
      Coin.Pr (Coin.unif Mat >>= fun A => Coin.unif (Vec 6 Fq) >>= toMasks 𝒜 τ false A))]

end Gyre.Unfiltered
