import Gyre.Standard.Main
import Gyre.Reshare.Witness.Winnable
import Gyre.Band.Reshare.Witness
import Gyre.Band.Reshare.Strong.Witness
/-! # The four games on bytes can be won, and the bounds on the samplers matter -/
noncomputable section
namespace Gyre.Standard.Witness
open Common Classical Gyre.Reshare Fips204 Fips204.Derived
open Finset hiding image
open Gyre.Engine (Setup Coins Suite gyre)
open Gyre.Band.Engine (band)
open Fips204.Fixed (plain IdealForger toReal chance advantage runsOut accepted)
open scoped BigOperators
set_option maxRecDepth 100000
variable {X : Xof} {b : Bound} {p : Setup}

def encoded (𝒜 : Adversary p) : Attacker p := (fun r => (r.1, r.2.1, encodeSig r.2.2)) <$> 𝒜
def run' (Γ : Suite) (𝒜 : Adversary p) : (plain X b).Prog (Coins p × (Name p × Bytes × Sig) × State p × Unit) := do
  let ω ← sample (unif (Coins p))
  (ω, ·) <$> aside Ask.law
    (𝒜.serve (answer Γ X.out (matrixOf X.G b) (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ()))
/-- Where both samplers always end, a win in the games is a win on bytes. -/
theorem back (hb : b.ball ≤ 256) (hA : ∀ rho, (expandA ml65 X b rho).isSome) (hc : ∀ ct, (Fips204.sampleInBall ml65 X b ct).isSome)
    (Γ : Suite) (excuse : Excuse p) (NG N : ℕ) (𝒜 : Adversary p) :
    (plain X b).Pr (mid X b Γ excuse NG N 𝒜) ≤ (plain X b).Pr (game X b Γ excuse NG N (encoded 𝒜)) := by
  let rest (r : Coins p × (Name p × Bytes × Sig) × State p × Unit) (σ : Sig) : Prop :=
    (∃ i, (r.2.2.1.stored i r.2.1.1).isSome) ∧ r.2.1.1.Fit ∧ r.2.2.1.Protects r.2.1.1.root ∧
      ¬ excuse r.1 r.2.2.1 r.2.1.1.root r.2.1.2.1 σ ∧ r.2.2.1.born.length ≤ NG ∧
      (r.2.2.1.first.map (·.2.2)).sum ≤ N
  have e1 : game X b Γ excuse NG N (encoded 𝒜) = (fun r => verifyInternal ml65 X b (publicKey X b r.2.1.1) r.2.1.2.1
      (encodeSig r.2.1.2.2) = some true ∧ rest r (decodeSig (encodeSig r.2.1.2.2))) <$> run' (X := X) (b := b) Γ 𝒜 := by
    simp only [game, run', encoded, aside, serve_map, _root_.map_bind, Functor.map_map, bind_map_left]
    refine bind_congr fun ω => ?_
    rw [← bind_pure_comp]
  have e2 : mid X b Γ excuse NG N 𝒜 = (fun r => accepted X (.of (r.2.1.1.key.1, matrixOf X.G b r.2.1.1.key.1)
      r.2.1.1.key.2) r.2.1.2.1 r.2.1.2.2 ∧ rest r r.2.1.2.2) <$> run' (X := X) (b := b) Γ 𝒜 := by
    simp only [mid, run', _root_.map_bind, Functor.map_map]
    refine bind_congr fun ω => ?_
    rw [← bind_pure_comp]
    rfl
  rw [e1, e2]
  refine Env.pr_mono_map _ _ fun r _ w => ?_
  have h := (bothWays p X b r.2.1.1 r.2.1.2.1 hb).2 r.2.1.2.2
    ((Fixed.accepts_eq _ _ _).trans (congrArg pure (eq_true w.1))) (hA _) (hc _)
  exact ⟨h.1, h.2.symm ▸ w.2⟩

/-- Both functions give zero bytes. -/
def X0 : Xof := ⟨fun _ _ => 0, fun _ _ => 0⟩
theorem every_some {α : Type} [Inhabited α] {n : ℕ} (f : Fin n → Option α) (h : ∀ i, (f i).isSome) : (every f).isSome := by
  simp [every, h]
theorem endsA (k : ℕ) (rho : Bytes) : (expandA ml65 X0 ⟨221, k, 298, 814⟩ rho).isSome :=
  every_some _ fun _ => every_some _ fun _ => by
    show (first256 ((List.range 298).filterMap fun _ => coeffFromThreeBytes 0 0 0)).isSome
    have : coeffFromThreeBytes 0 0 0 = some 0 := by decide +kernel
    simp [first256, this]
theorem endsC (k : ℕ) (ct : Bytes) : (Fips204.sampleInBall ml65 X0 ⟨221, k, 298, 814⟩ ct).isSome := by
  show (Fips204.sampleInBall ml65 X0 ⟨221, 0, 0, 0⟩ []).isSome
  decide +kernel
/-- Each of the four games on bytes can be won, at the standard's least bounds (k = 481) and at every other k. -/
theorem winnable (k : ℕ) : let b : Bound := ⟨221, k, 298, 814⟩; let W := plain X0 b
    (∃ (𝒜 : Attacker (Witness.nine 7244)) (NG N : ℕ), 0 < W.Pr (game X0 b gyre approved NG N 𝒜)) ∧
    (∃ (𝒜 : Attacker (Witness.nine 7244)) (NG N : ℕ), 0 < W.Pr (game X0 b gyre (Strong.Given X0.out (matrixOf X0.G b)) NG N 𝒜)) ∧
    (∃ (𝒜 : Attacker (Witness.nine 7244)) (NG N : ℕ), 0 < W.Pr (game X0 b band approved NG N 𝒜)) ∧
    (∃ (𝒜 : Attacker (Witness.nine 7244)) (NG N : ℕ), 0 < W.Pr (game X0 b band (BandStrong.Given X0.out (matrixOf X0.G b)) NG N 𝒜)) := by
  intro b W
  have hb : b.ball ≤ 256 := show 221 ≤ 256 by decide
  obtain ⟨𝒜, NG, N, h1, h2⟩ := Witness.winnable_nine X0.out (matrixOf X0.G b) []
  obtain ⟨𝒜₃, NG₃, N₃, h3⟩ := Band.Reshare.Witness.winnable_nine X0.out (matrixOf X0.G b) []
  obtain ⟨𝒜₄, NG₄, N₄, h4⟩ := BandStrong.winnable X0.out (matrixOf X0.G b)
  exact ⟨⟨_, NG, N, h1.trans_le (back hb (endsA k) (endsC k) gyre approved NG N 𝒜)⟩,
    ⟨_, NG, N, h2.trans_le (back hb (endsA k) (endsC k) gyre _ NG N 𝒜)⟩,
    ⟨_, NG₃, N₃, h3.trans_le (back hb (endsA k) (endsC k) band approved NG₃ N₃ 𝒜₃)⟩,
    ⟨_, NG₄, N₄, h4.trans_le (back hb (endsA k) (endsC k) band _ NG₄ N₄ 𝒜₄)⟩⟩

/-- With b.bounded = 0, which the premises allow, no forger at all has a chance against the standard. -/
theorem chance_zero (hk : b.bounded = 0) (strong : Bool) (F : Fixed.Forger) : chance X b strong false F = 0 := by
  have none (xi : Bytes) : keyGenInternal ml65 X b xi = Option.none := by
    have s (r : Bytes) : expandS ml65 X b r = Option.none := by
      have : ∀ x, rejBoundedPoly ml65 X b x = Option.none := fun x => by simp [rejBoundedPoly, first256, Xof.h, hk]
      simp [expandS, every, this]
      exact fun _ => ⟨0, by decide⟩
    simp only [keyGenInternal, s]
    cases expandA ml65 X b _ <;> rfl
  have : chance X b strong false F = Env.closed.Pr (sample (unif (Fin 32 → Fin 256)) >>= fun xi =>
      Fixed.realAt X b strong false F ((keyGenInternal ml65 X b (List.ofFn xi)).getD ([], []))) := by cases strong <;> rfl
  rw [this, Fixed.pr_val, Fixed.val_sample]
  simp only [none, Option.getD_none, Fixed.realAt_empty, PMF.bind_const]
  simp [PMF.pure_apply]
/-- Control: so under one X and one b that meet the premises, the standard has no forger and the game on bytes is won. -/
theorem split : ∃ (X : Xof) (b : Bound), 814 ≤ b.tries ∧ b.tries ≤ 13107 ∧ b.ball ≤ 256 ∧
    (∀ strong F, chance X b strong false F = 0) ∧
    ∃ (𝒜 : Attacker (Witness.nine 7244)) (NG N : ℕ), 0 < (plain X b).Pr (game X b band approved NG N 𝒜) :=
  ⟨X0, ⟨221, 0, 298, 814⟩, by decide, by decide, by decide, fun s F => chance_zero rfl s F, (winnable 0).2.2.1⟩
end Gyre.Standard.Witness

