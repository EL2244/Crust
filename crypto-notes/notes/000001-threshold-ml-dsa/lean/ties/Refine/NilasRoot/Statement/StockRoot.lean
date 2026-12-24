import Refine.NilasRoot.Statement.Game
import NilasRoot.Statement.Bounds
/-!
# The root's term on the code, under one stock signer

The other claims on the code end at the root's advantage. Here the root is one ML-DSA-65 signer with no oracle of its own, and
`NilasRoot.StockBound` takes that term down to MLWE and SelfTargetMSIS, under the rules on oracles. The first part of the claim is the
piece to put into `SecureAtRows` and `SecureStock`.

**Limits.**
- The root is a model and not code. It signs on ideal draws, with a uniform matrix and any bound `L` on its passes (the standard asks for
  814 or more), and a request counts also when the signer gives up. One pass excuses each signature of the root on that string.
  Deterministic signing, an external `μ` and HashML-DSA are outside.
  No run shows that an encoded signature of this root passes the crate's test.
- Two steps are not joined, and they cost more than the small terms here. The step to the standard's key generation and hedged
  signer costs `2^-126` and the failure of ExpandA at `2^128` classical calls and `2^64` requests. It lands on the matrices of a fixed
  ExpandA, beside a second oracle for tails, where the problems are assumptions on that function too and `Fips204.irregular`
  replaces `2^-395` (`Fips204.FromLattices`). The step from SelfTargetMSIS with two calls of `H` to the published form
  costs `2^-127` and is stated for uniform matrices alone. At `2^100` quantum calls in `2^100` layers they cost about `2^-54` and `2^-55`, by
  a computation outside Lean, the second also needs a strong pseudorandom permutation, and both are void at `2^128`.
- Quantum adversaries meet the rules at `Rules.quantum`. At their shadow the root's two solvers read `H` at all inputs of a layer, so no
  assumption bounds these two terms. No claim gives the bound with these two solvers as quantum programs.
- Calls are counted and work is not. The root's solvers play Nilas's whole game. They run the face's tests `holds` and `anchors` on the
  root's key, which is their challenge, and the face's `wit` and the tester's program and functions. So the terms mean something where
  all these are cheap, which a reader checks in their text.
- The identity term is a forgery against the scheme that shows its coins, which `CoinsUnseen` removes. On the code no threshold root
  has such a sum.
-/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (stockRoot stockSide asNilas toLeaf toRoot)

/-- **Under one stock signer the sum ends at the lattice problems and the identity keys.** The premises are those of `SecureRules`. The root's
bound is read at `N` requests, and its rules add the approvers' tests and the honest calls of Nilas's game. -/
def StockRoot : Prop := let Z₀ : _root_.NilasRoot.Oracles := ⟨Empty, fun _ => Unit, nofun⟩; ∀ (Y : Setting) (L : ℕ)
  (F : Face Y (stockRoot Z₀ L)) (C : Calls Y) (W : Tester C.toOutside) (n N U w qI : ℕ) (A : Adversary F) (v : Rules), Y.Ok →
  (∀ k m σ, NoDraw (Y.K.verify k m σ)) →
  (∀ i, (A i).Calls (fun x => !x.isOracle) N ∧ (A i).Calls Move.isOffer U ∧ Leaves (fun o => o.sigs.length ≤ w) (A i)) →
  v.Bounds Move.isOracle A → Nilas.Bounded Y.I qI → (∀ a k m σ, (W.V a k m σ).Calls (fun _ => true) qI) →
  let J := join F n; let D := toJoin F W C.mat A; let test := 1 + 128 * qI
  let v' (own : ℕ) := (v.under id (test * (N + 2))).under (max · 1) ((own + test) * (N + 2))
  let x := stockSide Z₀ L N ((toRoot J Prod.fst).run D) (v' ((n + 1) * qI + Y.T + 5))
  J.rootTerm D ≤ x ∧ chance F C.toOutside n A ≤ ENNReal.ofReal (x +
    Nilas.rulesSide Y.P Y.I Y.row.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) n N U w qI
      (asNilas Y.P Y.I ((toLeaf J Prod.fst fun o _ => o.2).run D)) (v' (2 * L + 4))) + n / 2 ^ 256
/-- For each policy on lists and anchors there is a face that shows the signature itself under the root's own key, with no guard. -/
def StockFace : Prop := ∀ (Y : Setting) (Z₀ : _root_.NilasRoot.Oracles) (L : ℕ) holds both anchors, ∃ F : Face Y (stockRoot Z₀ L),
  F.holds = holds ∧ F.both = both ∧ F.anchors = anchors ∧ (∀ x m σ, F.wit x m σ = σ) ∧ (∀ t x s, F.pk t x s = .of s.1.1 s.1.2) ∧
    ∀ t x m s, F.guarded t x m s
/-- **The root's side in numbers**, where `p` is the sum of its two lattice terms, at `qI = 36008`, `N = 2^64` and `L = 1000`: for `2^128` classical
calls with `n` and `T` up to 128, and for `2^100` quantum calls in `2^100` layers beside `2^64` classical calls at `n = T = 128`. -/
def StockRootSize : Prop := ∀ p : ℝ, 0 ≤ p → let qI := 36008; let test := 1 + 128 * qI; let N := 2 ^ 64
  let side (n T : ℕ) (v : Rules) := Ladder.stockBound
    ((v.under id (test * (N + 2))).under (max · 1) (((n + 1) * qI + T + 5 + test) * (N + 2))).toGains 1000 N p + 1 / 2 ^ 395
  (∀ n ≤ 128, ∀ T ≤ 128, side n T (.counted (2 ^ 128)) ≤ p + 1 / 2 ^ 256) ∧
    side 128 128 (.quantum (2 ^ 100) (2 ^ 100) (2 ^ 64)) ≤ (1 + 1 / 2 ^ 100) * p + 1 / 2 ^ 207
end Refine.NilasRoot.Code
