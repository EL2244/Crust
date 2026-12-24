import MoulinUnaided.Statement.Active
import MoulinUnaided.Witness.WholePlay
/-! # The game with an active network can be played to a signature

The relay and the forger of `WholePlay`, where the network first hands parties 0 and 1 the ciphertexts that their peers sent. Each
party then makes its own key. The chances are shown to be positive along the path of `WholePlay`, on keys and encapsulations that
decapsulate rightly. They show that each step can run in turn, and nothing on how often. -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Played
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools AtCaps)
open OneKey.Played (G₃ trio caps limits made Moves Codes relay forger)
open EngineWire.Played (nonces)

variable {T : Tools G₃} {α K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
/-- Party 0 encapsulates in slot `a` and party 1 in slot `b` for the key generation, and each gets the ciphertext of the other. -/
def handing (a b : Fin σ.n) (p : Moves T α) : Player caps T limits 4 κ σ X α := fun _ =>
  let s : (plan T).S := ((made, nonces made 0), 0, 1)
  .ask (.inr (.inl (.send a))) fun c => .ask (.inr (.inl (.send b))) fun c' => .ask (.inr (.inr ((s, false), a, σ.host b, c'))) fun _ =>
    .ask (.inr (.inr ((s, true), b, σ.host a, c))) fun _ => p.via fun y => .ask (.inl y) .ret
/-- **Both runs pass when each party makes its own key**, on any two encapsulations between parties 0 and 1, if the KEM fails with a chance
below one half. The goal of the relay reads the log alone. -/
def Passes : Prop := ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin 3) (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) Ψ a b, Codes T num →
  party (σ.host a) = 1 → party (σ.host b) = 0 → κ.failure < 1 / 2 →
  0 < chance party F₀ Ψ (board caps T limits 4).delivered (handing a b (relay T num msg)) ∧
    0 < forgery party F₀ Ψ (handing a b (forger T num msg))
/-- **The forger meets the premises** of the claims and of the figure that speak of no advantage, with a corrupt party in the committee. -/
def Meets : Prop := trio.Ok {2} ∧ (∃ i, trio.card i ∈ ({2} : Finset ℕ)) ∧ IdealSigner.Range caps.signer 4096 ∧ AtCaps caps trio limits 4 8 256 512 512 ∧
  (∃ T num, Codes T num ∧ Nonempty (MadeKeys.Storing T)) ∧
  (∃ (κ : Capsule (Octets 32)) (σ : Slots) (party : Fin σ.U → Fin 3) (a b : Fin σ.n), Injective party ∧ party (σ.host a) = 1 ∧
    party (σ.host b) = 0 ∧ σ.n ≤ 2 ^ 38 ∧ κ.failure ≤ 1 / 2 ^ 174 ∧ Crossed.Spread κ (1 / 2 ^ 240)) ∧
  ∀ T num msg (K₀ X : Type) (κ : Capsule K₀) (σ : Slots) (a b : Fin σ.n),
    Bounded (handing (κ := κ) (X := X) a b (forger T num msg)) 8 32 256 512 512 2
end MoulinUnaided.Active.Played
