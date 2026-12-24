import MoulinMajority.Sealed.OnBytes.ChosenMoves.Claims
import MoulinMajority.LateNames.Light.Statement
/-! # Key runs on bytes: the goal on keys and shares

The goal, its map to the wins of the game and the forger of `Sealed/Keys/Secret`, whose limits hold here but for those on the KEM, for the machines of `ChosenMoves/Process`. The
reduction is in `RealKem/Reduction`, and the claims are in `RealKem/Statement`. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Classical Common Common.Threshold Shared.Games Moulin Moulin.Proof
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup} {W : Wire G}

/-- A stored sharing with a secret key, or a party and a sharing with the party's share modulo P or modulo q. -/
inductive Guess (G : Setup)
  | key (k : KeyInfo) (s : Pair) | modP (i : Party G) (k : KeyInfo) (x : Both Fp) | modQ (i : Party G) (k : KeyInfo) (y : Vec 5 Fq)
/-- Party i is honest and has stored a share with the public part k, whose value meets P. -/
def Keeps (g : Config (layered W)) (i : Party G) (k : KeyInfo) (P : Vals → Prop) : Prop :=
  ¬ g.log.Corrupt i ∧ ∃ y ∈ (g.state i).2.records, y.1 = k ∧ P y.2.1
/-- The named secret is right. -/
def found : Goal (layered W) (Guess G)
  | .key k s, g => .ask (.inl (.inl (Ora.a k.rho))) fun A => .ret (Stored g.log k ∧ Finds A k.t s)
  | .modP i k x, g => pure (Keeps g i k fun v => x = both fun c => (v c).1)
  | .modQ i k y, g => pure (Keeps g i k fun v => ∀ c, y c = (v c).2)
/-- The place in the game's list l of a share that stands for the sharing k, held by party i if one is named. -/
def Dict.place (d : Dict G) (same : Bool) (l : List (Party G × KeyInfo)) (i : Option (Party G)) (k : KeyInfo) : ℕ :=
  if k ∈ d.stored then l.findIdx fun x => decide (x.2 = d.key same k ∧ ∀ j ∈ i, x.1 = j) else l.length
def Guess.win (place : Option (Party G) → KeyInfo → ℕ) : Guess G → Win
  | key k s => .key (place none k) s | modP i k x => .shareModP (place (some i) k) x | modQ i k y => .shareModQ (place (some i) k) y
/-- The forger for key number κ around an adversary B in the game with late names. It signs a random message with the found key. -/
def signerLate (G : Setup) (κ : ℕ) (B : Adversary G Win) (pre : Bytes) : Ladder.KeyOnly .rom :=
  Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => KeyOnly.finder G.caps (KeyOnly.innerLate G true κ B) (k.1.2, k.2)
/-- Its advantage, with the chance that signing fails. -/
def resigned (G : Setup) (B : Adversary G Win) (pre : Bytes) (κ : ℕ) : ℝ := World.rom.nma65 true (signerLate G κ B pre) + 1 / 2 ^ 171
end MoulinMajority.Sealed.OnBytes.ChosenMoves
