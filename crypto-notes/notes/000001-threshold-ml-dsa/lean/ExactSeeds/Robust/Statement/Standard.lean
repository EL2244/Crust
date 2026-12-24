import ExactSeeds.Robust.Statement.Simulation
import ExactSeeds.Statement.Standard
/-! # The robust form on points: approvals, costs, premises, sizes, and FIPS 204 as written

These claims stand on the game of `Robust/Statement/Parties`: one key, ideal batches and key generation, ideal signatures on summaries, and hidden
streams with no PRF. `ExactSeeds/Statement/Standard` and `ExactSeeds/Statement/Whole` say what the terms of the last two claims are, which
costs are not counted, and when the bound is void. The reductions decide the profile's predicate for messages, which is free. The claims would
also hold for parties that never reach Release. -/
noncomputable section
namespace ExactSeeds.Robust
open Classical Finset Function Common Engine
open Online Fips204
open Fips204.Fixed (plain toReal advantage runsOut)
open scoped BigOperators

/-- **A signed message on points** is admitted by the profile, and `f + 1` honest holders were asked to approve it. -/
def ApprovedOnPoints : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (cap : ℕ) (a : Rho × Mat)
    (s : Pair) (α : Type) (B : G.Caller ρ (.plain H expandA) α) (m : Bytes) (S : Finset G.H), G.Fits →
  B.Calls (fun | .inr (.plain (.approve i m')) => m' = m ∧ i ∉ S | _ => false) 0 →
  ∀ y ∈ ((World.plain H expandA).env.law (G.onPoints ρ _ cap a s B)).support, m ∈ y.2.1 → Γ.admits m ∧ Γ.f + 1 ≤ #(S \ G.corrupt)
/-- **Calls of `H'` behind a program** that makes `h` calls of its own and `n` asks. An ask costs the simulator at most `N + depth + 4` calls. -/
def OracleCalls : Prop := ∀ (W : World) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (α : Type) (B : G.Caller ρ W α) (h n : ℕ) pk,
  B.Calls (fun | .inl (.inr _) => true | _ => false) h → B.Calls Sum.isRight n →
  (G.through ρ W pk B).Calls Sum.isRight (h + n * (Γ.N + G.depth + 4))
/-- **The simulator's other costs.** Where one value of `H` costs one call, a program with `h` oracle calls and `n` asks gives a program with at
most `h + n (2 + 2 most)` oracle calls and `n (most + 3)` asks, none on a request with more than `most` attempts. Only calls are counted. As
written, each message draws a value for each place and element of the engine, in use or not, which is over `2^31` values at `most = 2^16`, and
known points are sums over all sets of `f` holders. At `2^100` steps these draws pass `2^128`. A reading in steps is for a simulator that draws at places in use only. -/
def Costs : Prop := ∀ (W : World) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (α : Type) (B : G.Caller ρ W α) (h n : ℕ) pk,
  (∀ x, (W.hash x).Calls (fun _ => true) 1) → B.Calls (fun | .inl (.inl _) => true | _ => false) h → B.Calls Sum.isRight n →
  Approvals.Budget (long G.most) (G.simulated ρ W pk B) (h + n * (2 + 2 * G.most)) (n * (G.most + 3))

/-- The design's sizes: check fields of at least `2^256`, of `p^26` and of `q^11` elements, digests of 64 bytes, salts of 32 bytes, and at most `2^16` attempts
in a run. -/
structure Engine.Sized {Γ : Profile} (G : Engine Γ) : Prop where
  two : 2 ^ 256 ≤ Fintype.card (G.K .two)
  short : Fintype.card (G.K .short) = 1021 ^ 26
  long : Fintype.card (G.K .long) = q ^ 11
  dg : Fintype.card G.Dg = 2 ^ 512
  salt : Fintype.card G.Salt = 2 ^ 256
  most : G.most ≤ 2 ^ 16
/-- **The premises can be met.** Each valid profile with the design's test slots and `f ≤ 12` has an engine at these sizes, for any cap on attempts in a run
up to `2^16` and any caps on rows and products of accounts. It admits all layouts, has three rounds of levels after the last Mark in a run of
one attempt that folds, five at most in other checks and audits, and `log₈ span + 1` levels at most in an account. It fits each set of at most
`f` corrupt holders, and takes each statement within the two caps. Only the two sets of the proof depend on this set. -/
def PremisesMet : Prop := ∀ (Γ : Profile) (most cap span : ℕ), Γ.Valid → Γ.σ = design → Γ.f ≤ 12 → most ≤ 2 ^ 16 →
  ∃ G : Engine Γ, G.Sized ∧ G.most = most ∧ G.cap = cap ∧ G.span = span ∧ (∀ L, G.admits L) ∧ G.deep = 5 ∧
    (∀ T, G.levels T .one = 3 ∧ (G.blocks T .one .short).length = 4 ∧ ∀ mode, G.levels T mode ≤ 5) ∧
    G.depth = Nat.log 8 span + 1 ∧ G.inputs = cap ∧
    ∀ C : Finset (Fin Γ.N), #C ≤ Γ.f → ∃ plus, let G' : Engine Γ := { G with corrupt := C, plus := plus }
      G'.Fits ∧ ∀ (ρ : Rule) A t (m : G'.Mem ρ) j l,
        (∀ c, (m.claim A t j l c).all.length ≤ cap ∧ (m.claim A t j l c).products.length ≤ span) → Capped (m.claim A t j l)
/-- At most `2^128` calls of each kind, at most `2^140` offers, and at most `2^100` steps, roots, lists, accounts and answers. -/
def Engine.Counts.Usual (n : Counts) : Prop := n.chains ≤ 2 ^ 128 ∧ n.leaves ≤ 2 ^ 128 ∧ n.tops ≤ 2 ^ 128 ∧ n.summaries ≤ 2 ^ 128 ∧
  n.steps ≤ 2 ^ 100 ∧ n.offers ≤ 2 ^ 140 ∧ n.roots ≤ 2 ^ 100 ∧ n.lists ≤ 2 ^ 100 ∧ n.accounts ≤ 2 ^ 100 ∧ n.answers ≤ 2 ^ 100
/-- **The size of the bound.** At these sizes and counts it is below `2^-122`, which the coins of the checks decide. -/
def BoundSize : Prop := ∀ (Γ : Profile) (G : Engine Γ) (n : Counts), Γ.Valid → G.Sized → n.Usual → G.bound n < 1 / 2 ^ 122

/-- **From points down to FIPS 204 as written,** for one key, where `Q` attempts go on. -/
def AsWritten : Prop := ∀ (X : Xof) (b : Bound) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (strong : Bool) (Q L M : ℕ)
    (B : G.Forger ρ (plain X b)) (n : Counts) (pre : Bytes) (solver : LowBits.Solver), G.Fits → (∀ pk, n.Bound (B pk)) →
    Γ.σ.delta < 1 → b.tries = L + 1 → b.ball ≤ 256 →
  let W := plain X b
  let S := Γ.setting
  let F : Fixed.Forger := toReal X b (LowBits.reduce W pre solver M (toStock W S L (toOnline W Γ ρ G.corrupt Q (G.toValues ρ W B))))
  let derived : ℝ :=
    - advantage X b strong false F (Q + M) + (Q + M) ^ 2 / 2 ^ 256 + matrixFails X.G b + runsOut X b strong false F
  let hidden : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (G.game ρ W Q strong B) ≤ G.bound n + S.theta ^ Q * (Fixed.chance X b strong false F + derived + hidden +
    (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S L else S.term) (matrixOf X.G b rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + M)
/-- **At the design:** its test slots and sizes, `f ≤ 12`, usual counts, 814 passes, `2^38` further signatures and `5.14 · 2^64` attempts. So the
forger of the standard may make more than `2^64` requests. `Q` counts all attempts that go on, where section 5 of `proofs/exact-robust.md` derives it from a cap for each
holder, and the rule for batches (`Rule`) is free. -/
def AtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (strong : Bool) (Q : ℕ) (B : G.Forger ρ (plain X .least))
    (n : Counts) (pre : Bytes) (solver : LowBits.Solver), G.Fits → G.Sized → Γ.σ = design → Γ.f ≤ 12 → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    (∀ pk, n.Bound (B pk)) → n.Usual →
  let W := plain X .least
  let S := Γ.setting
  let F : Fixed.Forger :=
    toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (toStock W S 813 (toOnline W Γ ρ G.corrupt Q (G.toValues ρ W B))))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (G.game ρ W Q strong B) ≤ 1 / 2 ^ 122 + 1.07 * (hard + premises + 1 / 2 ^ 123)
end ExactSeeds.Robust
