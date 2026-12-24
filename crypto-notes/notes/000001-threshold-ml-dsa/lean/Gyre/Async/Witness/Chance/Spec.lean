import Gyre.Async.Statement.Game.Approval
import Gyre.Async.Statement.Game.Strong
/-! # The game with digests can open a key and sign

This module states four things. `Reaches` says that the game with digests reaches a signature from no output, and
`ReachesEach` says so for each hash, each ExpandA and each key in range.
`Occurs` says that one adversary gives each bounded event a positive probability. `Idle` says that an idle adversary
gives each of those events probability 0.

The proofs use one run on four positions at degree 12 with B = w = 1. The run has a key generation, a resharing that
opens t, a second resharing and a signing session. Party 3 is corrupt but follows the rules. Stream keys, pads and
the challenges of the proofs are 0, the tag is constant, and the nonce equals its mask. For `Occurs`, A, rho, the key
and the FIPS 204 hash are 0 too, and enc gives the empty message. So that run separates neither strong from weak
forgery nor Approved from Backed. The module gives no lower bound on the probabilities. -/
open Gyre.Async.Approval Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L)

/-- The action carries only digests. A frame that a process sends is the digest of a shut payload. A dealing names no
keys. Digesting leaves each good statement, each value read and each injected message unchanged. -/
def Digested : Act ℕ (V L) → Prop
  | .loc _ (.send _ _ y) => ∃ y', y = onPay (digest p) (shut y')
  | .loc _ (.deal (.deal _ _ keys _)) => keys = []
  | .loc _ (.deal (.good _ _ G)) => onHd (digest p) G = G
  | .read _ _ e => onEntry (digest p) e = e
  | .inject _ _ m => onMsg (digest p) m = m
  | _ => True
/-- The state after action `a` if the game's own reply accepts it, and `none` otherwise. -/
def accepted (H : Bytes → Common.Out) (τ : Place (V L) → V L) (υ : MulCall (V L) → V L) (ς : SaltName (V L) → ℕ)
    (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (a : Act ℕ (V L)) : Option (State ℕ (V L)) :=
  let r := reply p H τ υ ς (c.step .none) (.old (.act a)) σ
  Option.map (fun _ => r.2) r.1
/-- The test that some key of the run has a held message. -/
def heldKey : Test := fun _ ks _ => pure (ks.any fun y => !y.2.isEmpty)

/-- Accepted actions with digests lead from no output to a held MSG and a signature. They do so in a session that follows a
chain of three sessions, and its committee has a corrupt position. The session's key is a key of the run that holds
the message and is Backed for it. Under that key the run gave a signature that Verify accepts. -/
def Reaches : Prop := ∃ (p : Game.Setup (GaloisField q 48)) (u τ υ ς π H : _) (acts : List _) (σ : State ℕ _),
  p.Ok ∧ Blind p ∧ inField sidOf τ = τ ∧ inField (·.s) υ = υ ∧ (∀ x, ς x < 2 ^ 256) ∧ (∀ a ∈ acts, Digested p a) ∧
  let c := p.game u H (plain τ) υ π
  acts.foldlM (accepted p H (plain τ) υ ς c) .init = some σ ∧
  ∃ s j m z, σ.Had (.held (.msg s j m)) ∧ σ.Had (.result s j z) ∧ s.src.length = 3 ∧ s.committee.ps.any p.cor ∧
    ∃ y ∈ p.keysIn u c σ, p.enc m ∈ y.2 ∧ (p.keyAt u s).rho = y.1.rho ∧ (p.keyAt u s).t = y.1.t ∧
      Backed p u c σ y.1 (p.enc m) ∧
      ∃ f, Strong.Gave p u H c σ y.1 f ∧ PrH H (Circuit.verify y.1.rho y.1.A y.1.t f) = 1
/-- The same for each hash H, each ExpandA, each seed rho, each map enc from numbers to messages and each key s1, s2 with
coefficients from -4 to 4. The key of the run is the key of FIPS 204 for rho, s1 and s2, and the signature is on the held
message. The commitment matrix binds on bits, and nothing in the last state passed by luck. -/
def ReachesEach : Prop := ∀ H Ex rho enc (s1 : Vec 5 Fq) (s2 : Vec 6 Fq), infNorm s1 ≤ 4 → infNorm s2 ≤ 4 →
  ∃ (p : Game.Setup (GaloisField q 48)) (u : Public) (τ υ ς π : _) (acts : List _) (σ : State ℕ _), p.enc = enc ∧ u.2.2 = Ex ∧
  (∀ r r' : V (GaloisField q 48), r * r = r → r' * r' = r' → u.1.part 0 256 r = u.1.part 0 256 r' → r = r') ∧
  p.Ok ∧ Blind p ∧ inField sidOf τ = τ ∧ inField (·.s) υ = υ ∧ (∀ x, ς x < 2 ^ 256) ∧ (∀ a ∈ acts, Digested p a) ∧
  let c := p.game u H (plain τ) υ π
  acts.foldlM (accepted p H (plain τ) υ ς c) .init = some σ ∧ c.NoLuck σ ∧
  ∃ s j m z, σ.Had (.held (.msg s j m)) ∧ σ.Had (.result s j z) ∧ s.src.length = 3 ∧ s.committee.ps.any p.cor ∧
    ∃ y ∈ p.keysIn u c σ, y.1 = ⟨rho, Ex rho, (Ex rho).app s1 + s2⟩ ∧ p.enc m ∈ y.2 ∧ (p.keyAt u s).rho = y.1.rho ∧
      (p.keyAt u s).t = y.1.t ∧ Backed p u c σ y.1 (p.enc m) ∧
      ∃ f : Forgery, f.msg = p.enc m ∧ Strong.Gave p u H c σ y.1 f ∧ PrH H (Circuit.verify y.1.rho y.1.A y.1.t f) = 1
/-- One adversary sends at most `a` actions and makes no other call. For all large enough input sets, it gives each of
these events positive probability: a key with a held message, a forgery in the weak form, a forgery in the strong
form, and a valid signature on a message that is not Backed or not Approved. -/
def Occurs : Prop := letI := Fintype.ofFinite (GaloisField q 48)
  ∃ (p : Game.Setup (GaloisField q 48)) (H Ex : _) (𝒜 : Adv (GaloisField q 48)) (a : ℕ), p.Ok ∧ Blind p ∧ Bounded 𝒜 0 a ∧
    ∀ᶠ S in Filter.atTop, 0 < Coin.Pr (real p H Ex S 𝒜 heldKey) ∧ 0 < Coin.Pr (real p H Ex S 𝒜 forged) ∧
      0 < Coin.Pr (Strong.real p H Ex S 𝒜) ∧ 0 < Coin.Pr (fails p H Ex S 𝒜 (Backed p)) ∧
      0 < Coin.Pr (fails p H Ex S 𝒜 (Approved p))
variable (L)
/-- An adversary that makes no call and draws no coin gives each event probability 0, since no key opens. -/
def Idle [Fintype L] : Prop := ∀ (p : Game.Setup L) H Ex S (f : Public → Forgery) ok, let 𝒜 : Adv L := fun u => pure (f u)
  Coin.Pr (real p H Ex S 𝒜 heldKey) = 0 ∧ Coin.Pr (real p H Ex S 𝒜 forged) = 0 ∧ Coin.Pr (Strong.real p H Ex S 𝒜) = 0 ∧
         Coin.Pr (fails p H Ex S 𝒜 ok) = 0
end Gyre.Async.Digests.Witness
