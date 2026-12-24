import MoulinMajority.Adaptive.Counted.Proof.Plan
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Stored
/-! # The library on bytes -/
open Cost MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)
open Moulin.Proof.Box (Ora Output)
export MoulinMajority.Adaptive.Code (Fees Price Prices4 port big oraCall oraReply funReply parts draft afterCall moveCall boxPort output notePort atop asking marked split
  said common priv privE body step stored record task seats atSeats seat seatSet flags cnt vals diths arcs arc keep keyedBy Seated rkey rid drawn stream thin pairs fits
  tuple place placeCode heads headReply Gauss Fair)
export Cost (Held Sized Has walk Up)
export Common (Alike)
export MoulinMajority (Coins wideOf)
export Cost.Val (pair num)
variable {G : Setup}
instance : CoeOut (Kit G) (Adaptive.Code.Kit G) := ⟨fun _ => ⟨⟩⟩
class Lends (E : Library) (G : outParam Setup) (k : outParam (Kit G)) (β π : outParam ℕ) : Prop extends Adaptive.Code.Lends E G ⟨⟩ β π where
  fit : k.Ok
  few : k.r < 2 ^ 256 ∧ Counted.width k ≤ 2 ^ 16
  host : ∀ j : Party G, Ev E (code j) (k.host j) (sized 257) (.box 10) π
  places : ∀ h : Party G, Ev E (code h) ((k.places h).sort (· ≤ ·)) (many (sized 257) (Counted.width k)) (.box 11) π
  paired : ∀ g h : Party G, Ev E (code (g, h)) ((g, h) ∈ k.pairs) (sized 2) (.box 12) π
  cap : Ev E (num 0) k.r (sized 257) (.box 13) π
  gen : ∀ x : Dig, Ev E (code x) (k.K.gen x) (sized (2 ^ 17)) (.box 14) π
  short : ∀ x, (k.K.gen x).1.length ≤ 4096 ∧ (k.K.gen x).2.length ≤ 4096
  enc : ∀ (y : Bytes) (m : Coins), (code y).size ≤ 32770 → Ev E (code (y, m)) (k.K.enc y m) (sized (2 ^ 14)) (.box 15) π
  dec : ∀ y ct : Bytes, (code y).size ≤ 32770 → (code ct).size ≤ 2 ^ 14 → Ev E (code (y, ct)) (k.K.dec y ct) (sized 258) (.box 16) π
  key : ∀ y : Bytes, (code y).size ≤ 2 ^ 14 → Ev E (code y) (k.K.key y) (sized 2) (.box 17) π
  ct : ∀ y : Bytes, (code y).size ≤ 2 ^ 14 → Ev E (code y) (k.K.ct y) (sized 2) (.box 18) π
def Each (k : Kit G) (gauss : Bool) (s : ℕ) (claim : Reduction → (E : Library) → (β π : ℕ) → ENNReal → Fees → (N u : ℕ) → Prop) : Prop :=
  ∃ M : Reduction, M.size ≤ s ∧ ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (δ : ENNReal), (gauss → Gauss E δ π) →
    ∀ φ N u, N < 2 ^ 290 → claim M E β π δ φ N u
end MoulinMajority.Adaptive.OnBytes.Code
