import Refine.OwnKeys.Raw
import Refine.OwnKeys.Control
/-! # Controls for the game on the bytes of the hash -/
noncomputable section
namespace Refine.OwnKeys.Raw
open Aeneas Aeneas.Std Rust Classical Common
variable {N : ℕ} {cx : Long}

/-- An adversary of the game on seven functions, which makes no call for bytes. -/
def lift (𝒜 : OnBytes.Adversary N) : Adversary cx N := 𝒜.via fun u => call (R := Reply cx N) (.inl u)
theorem via_lift (t : Oracle cx N) (𝒜 : OnBytes.Adversary N) : (lift 𝒜).via (relay cx t) = 𝒜 := by
  unfold lift
  induction 𝒜 with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask u k ih => exact congrArg _ (funext ih)
/-- Each adversary of the game on seven functions does as well on the bytes. So that game's controls hold here. -/
theorem lifts (hN : N ≤ 128) (X) (𝒜 : OnBytes.Adversary N) (β) :
    guess hN cx X (lift 𝒜) β = OnBytes.guess hN cx X 𝒜 β := by
  rw [Main.reads]
  unfold OnBytes.guess Seed.chance plain
  refine congrArg (fun p : PMF Prop => (p True).toReal) (congrArg (PMF.bind _) (funext fun ω => congrArg (PMF.map _) ?_))
  show (PMF.bind _ fun t => lawWith _ ((lift 𝒜).via (relay cx t)) _) = _
  simp only [via_lift, PMF.bind_const]
/-- Control: with one party the game on the bytes of the hash is won for certain against some KEM that never fails. -/
theorem won (cx : Long) : ∃ (k : MlKem) (𝒜 : Adversary cx 1), k.fails = 0 ∧
    guess (by decide) cx (OnBytes.outside (by decide) k) 𝒜 true -
      guess (by decide) cx (OnBytes.outside (by decide) k) 𝒜 false = 1 :=
  let ⟨k, 𝒜, h, _, e⟩ := OnBytes.game_won cx
  ⟨k, lift 𝒜, h, by rw [lifts, lifts]; exact e⟩
/-- The premise of Real is that each reading of cSHAKE256 by one of the seven hashes ends within 2^16 bytes. -/
theorem real_premise (h : ∀ (y : Ask N) x, At cx y x → Ends y.shape fun j => Fips204.Keccak.cshake256 x.1.1 x.1.2 j) :
    ∃ r : Oracle cx N, ∀ x j, (r x).1 j = Fips204.Keccak.cshake256 x.1.1 x.1.2 j :=
  ⟨fun x => ⟨_, fun _ y => h y x⟩, fun _ _ => rfl⟩
end Refine.OwnKeys.Raw
