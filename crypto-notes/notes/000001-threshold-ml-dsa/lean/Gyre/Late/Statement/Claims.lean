import Gyre.Late.Statement.Game
import Common.OracleGames.Statement.HashChain
/-! # The late game reduces to the online game

The late game is a step inside the proof of the claims `Gyre.Keyed.Typed.Lifted.*` (folder `Gyre/Keyed/Quantum`). Those claims fix digests
of 512 bits, the format with its counts (`Lifted.formats`), the lift to quantum adversaries by `Quantum.HashChainLooks`, and the numbers
(`Lifted.Sizes`). They use the steps of the proof of `Settles`, and not `Settles` itself. For a classical adversary
`Common.HashChain.Counted` gives the term `e`. Luck with digests and challenges is charged to the rule on hash chains, for the calls
that honest processes make, so the claim uses no count of oracle calls. Runs with two equal nonces do not count as wins here, and the
claims of `Lifted` add their term. Corruption is static, the forgery is the ordinary one, and no claim says that a batch ends.
The adversary supplies the digests in an honest dealer's header before it sees the points of corrupt members. This lets it grind
`γ`. The simulator of `Lifted` meets the order by setting streams afterwards, at the term for hiding of keys. -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
variable {p : Setup} {κ : Kinds p}

/-- The result of hashing code under the table `g`, and the inputs that it reads. -/
def value (g : κ.Node → κ.Digest) : Prog κ.Node (fun _ => κ.Digest) κ.Digest → κ.Digest
  | .ret a => a | .draw .. => default | .ask x k => value g (k (g x))
def reads (g : κ.Node → κ.Digest) : Prog κ.Node (fun _ => κ.Digest) κ.Digest → List κ.Node
  | .ask x k => x :: reads g (k (g x)) | _ => []
/-- The digests inside a datum whose meaning the proof of the bound on luck reads. Other digests need no preimage there. -/
def Datum.refs : Datum κ → Set κ.Digest
  | .parcel w => {κ.kappa w} | .dealt sid _ d => insert sid {a | ∃ M l, κ.pick M l d = some a}
  | .first sid _ h .. => insert sid {a | ∃ M i l, (h i).bind (κ.pick M l ·.digests) = some a} | .next V _ => {V} | _ => ∅
/-- Code makes at most `c` calls, and an input names at most `ν` digests. Equal digests of unequal data show two inputs with one
value. Each input that the code reads is reached from the digest by names, and the inputs name what the datum holds. -/
structure Format.Ok (F : Format κ) (names : κ.Node → Finset κ.Digest) (c ν : ℕ) : Prop where
  plain : ∀ a, Law.Plain (fun _ => true) (F.code a) c
  few : ∀ x, #(names x) ≤ ν
  binds : ∀ g a b, value g (F.code a) = value g (F.code b) →
    a = b ∨ ∃ x ∈ reads g (F.code a), ∃ y ∈ reads g (F.code b), x ≠ y ∧ g x = g y
  reached : ∀ g a, ∀ x ∈ reads g (F.code a), ∃ y ∈ reads g (F.code a), g y = value g (F.code a) ∧
    Relation.ReflTransGen (fun u v => v ∈ reads g (F.code a) ∧ g v ∈ names u) y x
  root : ∀ g a, ∃ y ∈ reads g (F.code a), g y = value g (F.code a)
  refs : ∀ g a, ∀ d ∈ a.refs, ∃ y ∈ reads g (F.code a), d ∈ names y
/-- The calls of oracles, and those of digests and challenges among them. -/
abbrev oracles : In κ ⊕ Move κ → Bool := Sum.isLeft
abbrev hashes : In κ ⊕ Move κ → Bool := fun x => x matches .inl (.hash _) | .inl (.kappa ..) | .inl (.challenge _)
/-- The share of bad values at one challenge: `f + 2` members that pass a false dealing, or `f + 1` that fix the values of a check. -/
def share (p : Setup) : ℝ :=
  ((min (p.T + p.f) p.N).choose (p.f + 2) * p.rows + (min (p.T + p.f) p.N).choose (p.f + 1) * 16 ^ 6) / (q : ℝ) ^ 16
/-- One part, the entries of a witness, the names of an input, the chance of one digest, and the share. -/
def sizes (κ : Kinds p) (Γ : Suite) (c ν : ℕ) : HashChain.Sizes :=
  ⟨1, c * (Γ.rounds + 30) + (p.f + 2) ^ 2 * (c + 1), ν + 1, 1 / Fintype.card κ.Digest, fun _ => share p⟩
/-- Calls of digests and challenges in one move. -/
def perMove (κ : Kinds p) (c : ℕ) : ℕ := c * (Fintype.card κ.Slot + 4 * p.N + 4) + 4 * p.N + 4
/-- A forger in the late game that makes `a` moves and gains at most `e` on hash chains gives a forger in the online game. -/
def Settles : Prop := ∀ (p : Setup) (κ : Kinds p) (F : Format κ) names c ν H E (𝒜 : Adversary κ) (NG N a : ℕ) (e : ℝ),
  p.Ok → F.Ok names c ν → Law.Calls Sum.isRight 𝒜 a →
  HashChain.Resists oracles hashes 𝒜 (sizes κ gyre c ν) (perMove κ c * a) ((p.N + 1) * a) e →
  let W := World.plain H E
  Env.closed.Pr (game F gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.game W false (toOnline F H E g N 𝒜)) + e ∧
  ∀ g, Online.Starts W (toOnline F H E g N 𝒜) N
end Gyre.Late
