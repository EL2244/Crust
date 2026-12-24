import Ml87.ShortLived.Proof.EnvLaws
import Ml87.ShortLived.Proof.EnvAhead
import Ml87.ShortLived.Proof.EnvKeeps
import Ml87.ShortLived.Proof.EnvSets
import Ml87.ShortLived.Proof.EnvClears
import Ml87.ShortLived.Proof.EnvIdeal
-- A copy of `ShortLived.Proof.EnvReal` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The real half of `Env.RealToIdeal`, and the step itself -/
noncomputable section
namespace ShortLived.Env.Steps
open Common Classical ShortLived ShortLived.Plan
theorem calls_pred {Q β : Type} {R : Q → Type} {o o' : Q → Bool} (h : ∀ x, o x = true → o' x = true) {p : Prog Q R β} {n : ℕ}
    (hp : p.Calls o' n) : p.Calls o n := by
  induction p generalizing n with
  | ret _ => trivial
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := hp
    have l : (o x).toNat ≤ (o' x).toNat := by
      cases hx : o x
      · simp
      · rw [h x hx]
    refine ⟨l.trans h1, fun r => ?_⟩
    exact Prog.Calls.mono (ih r (h2 r)) (by omega)

theorem calls_write {S α} (𝒜 : Env.Adversary S α) {q : ℕ} (hq : ∀ a, (𝒜 a).Calls Env.Move.counts q) :
    ∀ a, (𝒜 a).Calls isWrite q := fun a => calls_pred (fun x hx => by
  rcases x with _ | _ <;> simp_all [isWrite, Env.Move.counts]) (hq a)
theorem calls_hash {S α} (𝒜 : Env.Adversary S α) {q : ℕ} (hq : ∀ a, (𝒜 a).Calls Env.Move.counts q) :
    ∀ a, (𝒜 a).Calls isHash q := fun a => calls_pred (fun x hx => by
  rcases x with (_ | _ | _ | _) | _ <;> simp_all [isHash, Env.Move.counts]) (hq a)
end ShortLived.Env.Steps

namespace ShortLived.Env.Plan
open Common Classical ShortLived ShortLived.Plan ShortLived.Env.Steps
theorem realHalf : RealHalf := fun S W eS μ fit α fin 𝒜 q w hq hw => by
  have pos : 0 ≤ S.cap * μ := mul_nonneg (Nat.cast_nonneg _) fit.mass_nonneg
  have c1 := clears S W eS μ fit α fin 𝒜 q fun a => Sets.calls_law (calls_write 𝒜 hq a)
  have c2 : Pr (clearGame S fin 𝒜) ≤ Pr (setGameE S fin 𝒜) + S.cap * (q + 4 * S.cap + w + 4) * μ :=
    (setsRule S W eS μ fit α fin 𝒜 w _ hw ((counted.2.2 _ _ _ _ q 1 _ S.cap 0 _
      (relayed.2 _ _ _ _ 𝒜 _ q fun a => Sets.calls_law (calls_hash 𝒜 hq a))).1 pos)).trans (le_of_eq (by push_cast; ring))
  have c3 := laws S W eS μ fit α fin 𝒜
  have c4 := aheadE (exact S W) α fin 𝒜
  have c5 := keepsE S W eS μ fit α fin 𝒜
  rw [c4, c5] at c3
  calc Env.chance S fin 𝒜 ≤ Pr (setGameE S fin 𝒜) + S.cap * (q + 4 * S.cap + w + 4) * μ + S.cap * q * μ := by linarith
    _ ≤ (1 + eS) ^ (S.cap + 1) * Pr (fixedGame S W fin .real 𝒜) + S.cap * (q + 4 * S.cap + w + 4) * μ + S.cap * q * μ := by
        linarith
    _ = _ := by ring
end ShortLived.Env.Plan

namespace ShortLived.Env
theorem realToIdeal : RealToIdeal := Plan.realToIdeal_of Plan.realHalf
end ShortLived.Env

namespace ShortLived.Env.Plan
open Common Classical ShortLived ShortLived.Plan ShortLived.Env.Steps
theorem hash_eq (S : Signer) : (isHash : Env.Move S.X S.Off → Bool) = Env.Move.isHash := funext fun x => by
  rcases x with (_ | _ | _ | _) | _ <;> rfl
theorem write_eq (S : Signer) : (isWrite : Env.Move S.X S.Off → Bool) = Env.Move.isWrite := funext fun x => by
  rcases x with _ | _ <;> rfl
/-- The real half under the rules on oracles. -/
theorem realHalfRules (S : Signer) (W : Widths) (eS μ : ℝ) (fit : S.Fit W eS μ) (α : Type) (fin : Env.Test α)
    (𝒜 : Env.Adversary S α) (qw w : ℕ) (v : Rules) (hq : ∀ a, Law.Calls Env.Move.isWrite (𝒜 a) qw)
    (hw : ∀ a, Leaves (fun x => ∀ t ss, (fin x t ss).Calls (fun _ => true) w) (𝒜 a)) (hv : v.Bounds Env.Move.isHash 𝒜) :
    Env.chance S fin 𝒜 ≤ S.cap * qw * μ + v.set 1 (4 * S.cap + w + 4) S.cap (S.cap * μ) +
      (1 + eS) ^ (S.cap + 1) * Pr (fixedGame S W fin .real 𝒜) := by
  have pos : 0 ≤ S.cap * μ := mul_nonneg (Nat.cast_nonneg _) fit.mass_nonneg
  have c1 := clears S W eS μ fit α fin 𝒜 qw (by rw [write_eq S]; exact hq)
  have c2 := setsRule S W eS μ fit α fin 𝒜 w _ hw (by rw [hash_eq S]; exact hv.2 1 _ S.cap _ pos)
  have c3 := laws S W eS μ fit α fin 𝒜
  rw [aheadE (exact S W) α fin 𝒜, keepsE S W eS μ fit α fin 𝒜] at c3
  linarith
end ShortLived.Env.Plan

namespace ShortLived.Env
open Common ShortLived ShortLived.Many ShortLived.Env.Plan
theorem realToIdealRules : RealToIdealRules := fun S W σ0 eS μ fit hs α fin 𝒜 qw w v hq hw hv => by
  have k0 : 0 ≤ (1 + eS) ^ (S.cap + 1) := pow_nonneg (by linarith [fit.widths.1]) _
  have hp : preFactor S eS = (1 + eS) ^ (S.cap + 1) * (Many.chi S * splitFactor) := by
    unfold preFactor; simp only [mul_assoc]
  have hs' : stepFactor S eS = (1 + eS) ^ (S.cap + 1) * (Many.chi S * splitFactor * Many.chi S) := by
    unfold stepFactor preFactor; simp only [mul_assoc]
  rw [hp, hs']
  exact join k0 (realHalfRules S W eS μ fit α fin 𝒜 qw w v hq hw hv) (idealHalf S W σ0 eS μ fit hs α fin 𝒜)
end ShortLived.Env
