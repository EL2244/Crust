import Refine.Glaze.Statement.Bytes
import Refine.Glaze.Statement.Parts.Steer
/-! # Steering by the crate's program

In Statement/Bytes the signers steer by the game's rule. Here they run Steer of section 8 of specs/glaze.md, the program that the crate computes
(Steers), on the hash that stands for SHAKE256, under the game's matrix and the low part of its key. The two rules pick the same
challenge but where SampleInBall runs out of its 256 bytes. OnTapes in Statement/Crate charges 2^-400 for each call of an
oracle, and 2^24 times that for each move. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes)
open Common.KeyOnly (Public)
open _root_.JointTest (Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

/-- Steer for T signers, on the hash shake. -/
def steerOn (Y : Setup) (shake : Bytes → Flow) (k : Public) (mu : Bytes) (x : List ℕ) : Option Pick :=
  Steering.steer (Steering.keyOf .MlDsa65 (.ofFn fun a => .ofFn fun b => Fips204.ntt (.ofFn (k.1.2 a b)))
    (Fips204.ofVec (Common.low k.2)).toList Y.ρ.dev₂ 8184) mu x Y.ρ.T ⟨shake, Fips204.real.G⟩
def Funs.steered (K : Funs Y) : Funs Y := ⟨K.φ, fun g B => { K.X g B with steer := steerOn Y (K.X g B).shake }⟩

/-- At SHAKE256 this is the program that own runs for T signers, if the group has the format 65 and the game's matrix, low part,
deviation and width of cells. SteerMet (Statement/Crate) fits a key of the game to a group. -/
def SteersAsOwn : Prop := ∀ (Y : Setup) k A mu x, SameMatrix A k → steerOn Y Fips204.real.H k mu x =
  Steering.steer (Steering.keyOf .MlDsa65 A (Fips204.ofVec (Common.low k.2)).toList Y.ρ.dev₂ 8184) mu x Y.ρ.T

end Refine.Glaze.Play
