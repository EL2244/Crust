import Selection.Spec.Scheme
import Potluck.Spec.Protocol
/-!
# The parties' algorithms in `fig:prot`

`GF.sumOver`, `GF.prodOver`, `GF.inverse` and `GF.random` are those of note 000006. To keep sizes fixed, a ticket has a MAC
for every holder, signer or not; the adversary chooses the MAC keys of the holders that do not sign.
-/
namespace Selection
open Faest
open Faest.Prog hiding pure bind
open Faest.GF (sumOver prodOver)

section
variable {m k : Nat}
def zeros : Vector (GF m) k := .replicate k 0
def plus (x y : Vector (GF m) k) : Vector (GF m) k := .zipWith (· + ·) x y
def ip (x y : Vector (GF m) k) : GF m := sumOver fun j : Fin k => x[j] * y[j]
end

structure Protocol where
  S : Scheme
  /-- holders and threshold -/
  (n t : Nat)
  point : Fin n → S.K
  corrupt : List (Fin n)
  /-- bits of a seed or pair key -/
  keyBits : Nat
  /-- the string `μ` that the scheme signs for a message -/
  mu : Bits → Prog S.O Bits
  /-- the digest in `K²` of the public key and the message -/
  digest : S.PK → Bits → Prog S.O (Vector S.K 2)
  [eqPK : DecidableEq S.PK]

namespace Protocol
attribute [instance] eqPK
variable (G : Protocol) {T : Sig}

structure Valid : Prop where
  pos : 0 < G.S.lam
  field : ∀ a b : G.S.K, a * b = 0 → a = 0 ∨ b = 0
  distinct : ∀ i j, G.point i = G.point j → i = j
  nonzero : ∀ i, G.point i ≠ 0
  mu_det : ∀ msg, Deterministic (G.mu msg)
  digest_det : ∀ pk msg, Deterministic (G.digest pk msg)

abbrev K := G.S.K
abbrev Party := Fin G.n
/-- A set of holders. -/
abbrev Quorum := Vector Bool G.n
abbrev Digest := Vector G.K 2
/-- The value of a ticket: `a`, then the MAC for each holder. -/
abbrev Word := Vector G.K (G.S.k + G.n)
/-- An affine function of `Y`: its value at 0, then the MACs' coefficients of `Y₀`, then those of `Y₁`. -/
abbrev Ticket := Vector G.K (G.S.k + G.n + G.n + G.n)

structure Sid (G : Protocol) where
  name : Bits
  signers : List G.Party
  deriving DecidableEq

def Sid.wellFormed {G : Protocol} (sid : Sid G) : Bool := sid.signers.Nodup ∧ G.t ≤ sid.signers.length

def members (Q : G.Quorum) : List G.Party := (List.finRange G.n).filter (Q[·])

def isQuorum (sid : Sid G) (Q : G.Quorum) : Bool := G.t ≤ (G.members Q).length && (G.members Q).all (· ∈ sid.signers)

/-! ## Shamir sharing -/

/-- Holder `i`'s share of each entry of `x`. The other `t - 1` coefficients are `r`. -/
def shareOf {m : Nat} (x : Vector G.K m) (r : Vector (Vector G.K m) (G.t - 1)) (i : G.Party) : Vector G.K m :=
  .ofFn fun c => x[c] + sumOver fun d : Fin (G.t - 1) => r[d][c] * G.point i ^ (d.val + 1)

def share {m : Nat} (x : Vector G.K m) : Prog T (G.Party → Vector G.K m) := do
  pure (G.shareOf x (← vec (vec GF.random m) (G.t - 1)))

/-- The Lagrange coefficient at 0 of holder `i` among the holders `l`. -/
def weight (l : List G.Party) (i : G.Party) : G.K :=
  prodOver fun j : G.Party => if j ∈ l ∧ j ≠ i then G.point j * (G.point j + G.point i).inverse else 1

def interpolate {m : Nat} (l : List G.Party) (shares : G.Party → Vector G.K m) : Vector G.K m :=
  (l.map fun i => (shares i).map (G.weight l i * ·)).foldr plus zeros

/-! ## Presigning -/

/-- A signer's inputs to the functionality. -/
structure Coins (G : Protocol) where
  s : G.Ticket
  δ : Vector G.K (G.S.k + 2)
  β : G.K
  p : G.S.Table

def randomCoins : Prog T (Coins G) := do
  pure ⟨← vec GF.random _, ← vec GF.random _, ← GF.random, ← vec GF.random _⟩

def mac (c : Coins G) (a : G.S.Hidden) (Y : G.Digest) : G.K := c.β + ip c.δ (a ++ Y)

def ticket (a : G.S.Hidden) (coins : Vector (Coins G) G.n) : G.Ticket :=
  a ++ coins.map (G.mac · a zeros) ++ coins.map (·.δ[G.S.k]) ++ coins.map (·.δ[G.S.k + 1])

/-- Steps 4 and 5: uniform shares of `x`, each under its signer's pad. -/
def maskedShares {m : Nat} (sid : Sid G) (x : Vector G.K m) (pad : G.Party → Vector G.K m) : Prog T (List (Vector G.K m)) := do
  let sh ← G.share x
  pure (sid.signers.map fun i => plus (sh i) (pad i))

/-- The output of the functionality. The lists have one entry for each signer. -/
structure Blob (G : Protocol) where
  pub : G.S.Pub
  s : List G.Ticket
  x : List G.S.Table

/-! ## Signing -/

def eval (s : G.Ticket) (Y : G.Digest) : G.Word :=
  .ofFn fun j => s[j.val] + if j.val < G.S.k then (0 : G.K) else Y[0] * s[j.val + G.n] + Y[1] * s[j.val + G.n + G.n]

/-- The answer in round 1, from the masks that `i` shares with the other members of `Q`. -/
def answer (c : Coins G) (i : G.Party) (Q : G.Quorum) (Y : G.Digest) (masks : List G.Word) : G.Word :=
  masks.foldr plus ((G.eval c.s Y).map (G.weight (G.members Q) i * ·))

end Protocol
end Selection
