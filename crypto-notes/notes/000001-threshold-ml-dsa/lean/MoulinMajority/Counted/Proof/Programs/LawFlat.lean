import MoulinMajority.Counted.Proof.Programs.RelaySpec
import MoulinMajority.Counted.Proof.Programs.TopNone
open Cost MoulinMajority.IdealSigner MoulinMajority.ManyKeys
noncomputable section
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Common (Layer Nothing)
open Moulin.Proof.Box (Ora Output X)
variable {G : Setup} {I α I' Q Q' α' : Type}

def cellAt (tag : ℕ) (a w y : Val) (j : ℕ) : ℕ × Val := (1, pair (pair (num tag) (pair a (pair w (pair y (num j))))) (num 512))
def blockOf (w : Val) : Block := fun i => .ofNat 256 (w.nat / 256 ^ i.val)
def tieBytes (rid : Dig) (ω : Omega) (l : Fin 21) : Bytes := encode [List.ofFn rid, pack [(false, 12)] (ofP (nth ω)), le 2 l]
def oraAt : OraPiece → ℕ × Val
  | .h y => (1, pair (pair (num 1) (code y)) (num 2048)) | .a rho => (2, code rho)
  | .tie rid ω l j => cellAt 2 (num 0) (code (label "tie")) (code (tieBytes rid ω l)) j
def oraOf : (z : OraPiece) → Val → z.Ans | .h _ => outOf | .a _ => decode | .tie .. => blockOf
abbrev Slot := Fin (2 ^ 19)
def evenRoute : (z : Fun ⊕ Place) → Prog ((Fun ⊕ Place) × Slot) (fun _ => Block) (Even z)
  | .inl (.hash y) => call (Sum.inl (Fun.hash y), 0) | .inl (.g w y) => whole (Sum.inl (Fun.g w y))
  | .inl (.prf key w y) => whole (Sum.inl (Fun.prf key w y)) | .inr x => whole (Sum.inr x)
def evenCut : (z : Bool × (Fun ⊕ Place)) → Prog ((Fun ⊕ Place) × Slot) (fun _ => Block) (Even z.2)
  | (true, z) => evenRoute z | (false, .inl (.hash y)) => call (Sum.inl (Fun.hash y), 0)
  | (false, .inl (.g w y)) => headOf (Sum.inl (Fun.g w y)) | (false, .inl (.prf key w y)) => headOf (Sum.inl (Fun.prf key w y))
  | (false, .inr x) => headOf (Sum.inr x)

variable (k : Kit G) (M : ℕ)
abbrev wireL (α : Type) := limited' (wire k α) ByteMove.isOra M noReal
abbrev manyL := limited' (toMany k) (fun _ => false) (2 ^ 31 * (M + 2)) noRing
def clip (y : ManyKeys.Hosts k → Bytes) : ManyKeys.Hosts k → Bytes := if ∀ h, (y h).length ≤ 4096 then y else fun _ => []

open MoulinMajority.Reduction
abbrev relayL := limited' (split (marked (relay' k Win) heavier) (fun _ => unif Block) evenCut) Beneath.isOra (2 ^ 19 * (M + 2)) noBeneath
abbrev simL (G : Setup) := limited' (simM G) Move.isOra (2 ^ 14 * (M + 2)) noMove
abbrev oneL (G : Setup) (κ : ℕ) := limited' (oneKey G.caps κ) Call.isOra (2 ^ 20 * (M + 2)) noBox
abbrev innerL (G : Setup) := limited' (split (keyFree G.caps) OraPiece.law oraRoute) Call.isOra (2 ^ 21 * (M + 2)) noBox
abbrev keyL (G : Setup) := limited' (toMLWE G.caps) Ask.isOra (2 ^ 22 * (M + 2)) noAsk
abbrev sisL (G : Setup) := limited' (toSelfTarget G.caps) Ask.isOra (2 ^ 22 * (M + 2)) noAsk
abbrev upChain (κ : ℕ) :=
  (((((wireL k M Win).comp (vault true (Party G → Bytes) Win)).comp (relayL k M)).comp (simL M G)).comp (oneL M G κ)).comp (innerL M G)
end MoulinMajority.Counted.Programs
