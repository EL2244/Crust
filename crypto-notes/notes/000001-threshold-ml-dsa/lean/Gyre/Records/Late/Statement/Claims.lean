import Gyre.Records.Late.Statement.Game
import Common.OracleGames.Statement.HashChain
/-! # The late game with resharing reduces to the online game

This is `Gyre.Late.Settles` for many committees and resharing, and a step inside the proof of the claims in `Gyre/Records/Quantum`. Those claims fix
digests of 512 bits, the format with its counts, the lift to quantum adversaries and the numbers. They use the steps of the proof of `Settles`, and not
`Settles` itself. Luck with digests and challenges is charged to the rule on hash chains, for the calls that honest processes make, so the claim
uses no count of oracle calls. A run in which honest givers disagree counts as a win and costs no further term, since outside such luck they
agree. Runs with two equal nonces do not count as wins here. Corruption is static, the forgery is the ordinary one, and no claim says that a
batch ends. A newcomer tests that the old committee is within its bound, which stands for a premise on callers, since no party can
make that test. The adversary supplies the digests in an honest dealer's header before it sees the points of corrupt members, which lets it
grind `γ`. `p.T` and `p.f` cap the sizes and bounds of all committees, so the largest committee sets `share`. -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open scoped BigOperators
variable {p : Setup} {κ : Kinds p}

/-- The result of hashing code under the table `g`, and the inputs that it reads. -/
def value (g : κ.Node → κ.Digest) : Prog κ.Node (fun _ => κ.Digest) κ.Digest → κ.Digest
  | .ret a => a | .draw .. => default | .ask x k => value g (k (g x))
def reads (g : κ.Node → κ.Digest) : Prog κ.Node (fun _ => κ.Digest) κ.Digest → List κ.Node
  | .ask x k => x :: reads g (k (g x)) | _ => []
/-- The digests inside a datum whose meaning the proof of the bound on luck reads. Other digests need no preimage there. -/
def Datum.refs : Datum κ → Set κ.Digest
  | .parcel w => {κ.kappa w} | .dealt sid _ d => insert sid {a | ∃ c M l, κ.pick c M l d = some a}
  | .first sid _ _ _ h _ => insert sid {a | ∃ c M i l, (h i).bind (κ.pick c M l ·.digests) = some a} | .next V _ => {V} | _ => ∅
/-- The form of the data that honest parties hash. -/
def Datum.Wf (F : Format κ) : Datum κ → Prop
  | .list job M o key => F.good job ∧ job.com.Ok ∧ (∀ i, (M i).isSome → i ∈ job.com.members) ∧ (∀ a ∈ o, (M a.1).isSome ∧ (M a.2).isSome) ∧
      (key.isSome ↔ job.name.isSome)
  | .dealt _ _ d => ∃ m ≤ p.T, κ.sized m d
  | .first _ c m D h _ => c.Ok ∧ m ≤ p.T ∧ D ⊆ c.members ∧ (∀ i, (h i).isSome ↔ i ∈ D) ∧
      ∀ i, ∀ k ∈ h i, κ.sized m k.digests ∧ ∀ e, c.f < e.val → k.sums e = 0
  | _ => True
/-- The data are equal, or they are first transcripts of one batch that are read with other sizes. -/
def Datum.Alike (a b : Datum κ) : Prop :=
  a = b ∨ ∃ sid c m D h u c' m' D' h' u', a = .first sid c m D h u ∧ b = .first sid c' m' D' h' u' ∧ (c, m) ≠ (c', m')
/-- Code makes at most `c` calls, and an input names at most `ν` digests. Equal digests of data that are not alike show two inputs with one
value. Each input that the code reads is reached from the digest by names, and the inputs name what the datum holds. -/
structure Format.Ok (F : Format κ) (names : κ.Node → Finset κ.Digest) (c ν : ℕ) : Prop where
  plain : ∀ a, Law.Plain (fun _ => true) (F.code a) c
  few : ∀ x, #(names x) ≤ ν
  binds : ∀ g a b, a.Wf F → b.Wf F → value g (F.code a) = value g (F.code b) →
    a.Alike b ∨ ∃ x ∈ reads g (F.code a), ∃ y ∈ reads g (F.code b), x ≠ y ∧ g x = g y
  reached : ∀ g a, a.Wf F → ∀ x ∈ reads g (F.code a), ∃ y ∈ reads g (F.code a), g y = value g (F.code a) ∧
    Relation.ReflTransGen (fun u v => v ∈ reads g (F.code a) ∧ g v ∈ names u) y x
  root : ∀ g a, ∃ y ∈ reads g (F.code a), g y = value g (F.code a)
  refs : ∀ g a, a.Wf F → ∀ d ∈ a.refs, ∃ y ∈ reads g (F.code a), d ∈ names y
/-- The calls of oracles, and those of digests and challenges among them. -/
abbrev oracles : In κ ⊕ Move κ → Bool := Sum.isLeft
abbrev hashes : In κ ⊕ Move κ → Bool := fun x => x matches .inl (.hash _) | .inl (.kappa ..) | .inl (.challenge _)
/-- The share of bad values at one challenge: `f + 2` members that pass a false dealing, or `f + 1` that fix the values of a check,
for the largest committee and the largest bound. -/
def share (p : Setup) : ℝ :=
  (p.T.choose (min (p.f + 2) (p.T / 2)) * p.rows + p.T.choose (min (p.f + 1) (p.T / 2)) * 16 ^ 6) / (q : ℝ) ^ 16
/-- One part, the entries of a witness, the names of an input, the chance of one digest, and the share. -/
def sizes (κ : Kinds p) (Γ : Suite) (c ν : ℕ) : HashChain.Sizes :=
  ⟨1, c * (Γ.rounds + 30) + (p.f + 2) ^ 2 * (c + 1), ν + 1, 1 / Fintype.card κ.Digest, fun _ => share p⟩
/-- Calls of digests and challenges in one move. -/
def perMove (κ : Kinds p) (c : ℕ) : ℕ := c * (Fintype.card κ.Slot + 4 * p.N + 4) + 4 * p.N + 4
/-- An adversary makes `a` moves in the late game and gains at most `e` on hash chains. Its chance to forge or to make honest givers disagree
is at most `e` above the chances of forgers in the online game, one for each key generation. -/
def Settles : Prop := ∀ (p : Setup) (κ : Kinds p) (F : Format κ) names c ν H E (𝒜 : Adversary κ) (NG N a : ℕ) (e : ℝ),
  p.N ≤ 2 ^ 20 → F.Ok names c ν → Law.Calls Sum.isRight 𝒜 a →
  HashChain.Resists oracles hashes 𝒜 (sizes κ gyre c ν) (perMove κ c * a) ((p.N + 1) * a) e →
  let W := World.plain H E
  Env.closed.Pr (game F gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.game W false (toOnline F H E g N 𝒜)) + e ∧
  ∀ g, Online.Starts W (toOnline F H E g N 𝒜) N
end Gyre.Records.Late
