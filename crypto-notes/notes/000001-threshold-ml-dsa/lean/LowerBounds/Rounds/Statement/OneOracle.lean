import LowerBounds.Rounds.Statement.Network
import LowerBounds.Rounds.Statement.Fresh
import LowerBounds.Rounds.Statement.Balance
/-! # One round on FIPS 204, with SHAKE256 as one random oracle

This file states the bound on rounds for the standard's own verifier, Algorithm 3 of FIPS 204 for ML-DSA-65, on messages
of 64 bytes with no context. SHAKE256 is one uniform table `O` on all strings of at most `ℓ` bytes, and a call returns
`nb` bytes. The digest of a message, the commitment hash, the stream of SampleInBall and every other hash of the protocol
are values of this table, and each query of the protocol counts as a call. SHAKE128, which expands the matrix, is any
fixed function. No row of the oracle is kept apart, and balance is no hypothesis.
SHAKE128, longer inputs and other fixed
functions are free to the protocol. A design that hashes elsewhere must be recast with SHAKE256, and calls that expand
its commitments must lie in the set-up, since the conversion below makes none.

**The class.** A protocol on a network (`Signer`) that signs by a deadline below each triangle through two hosts other
than the coordinator's, as one round does. Its bounds `Q` and `q` on calls (`Bounded`) have $Q + q \le 2^{90}$, and the coordinator's host with `f`
other hosts may be corrupt.

**The forgers.** Two are written out. The forger with a guess holds the coordinator alone, and feeds it the hash value
of a second message. The birthday forger holds the coordinator and `f` hosts, follows the protocol, and picks the message
of one session. It applies a given conversion (`Move`), which makes no call and reads the coalition's view after the
set-up. Nothing bounds the work of the conversion,
and one that finds the key puts all commitments in one class, so the claim says something about a protocol when the
conversion is efficient. The plain conversion changes nothing. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

/-! ## The oracle -/

/-- The inputs of SHAKE256: strings of at most `ℓ` bytes. -/
abbrev Input (ℓ : ℕ) := {x : Bytes // x.length ≤ ℓ}
instance (ℓ : ℕ) : Fintype (Input ℓ) := (List.finite_length_le (Fin 256) ℓ).fintype
/-- One answer: the first `nb` bytes of the output. -/
abbrev Answer (nb : ℕ) := Fin nb → Fin 256
/-- An encoded commitment $\mathbf{w}_1$ and a public key of ML-DSA-65. -/
abbrev W1 := Str (w1Len ml65)
abbrev Pk := Str 1952

variable {ℓ nb : ℕ} {L A : Type}

/-- The hash functions of the standard: SHAKE256 reads the table `O`, and SHAKE128 is that of `X₀`. -/
def shake (X₀ : Xof) (O : Input ℓ → Answer nb) : Xof where
  H x i := if h : x.length ≤ ℓ then stream (O ⟨x, h⟩) i else X₀.H x i
  G := X₀.G
/-- The first `k` bytes of an answer. -/
def Answer.first (a : Answer nb) (k : ℕ) : Str k := List.Vector.ofFn fun i => stream a i
/-- One call, which returns the answer. A string that is too long for the table is answered by zeros. -/
def call (x : Bytes) : Tree Unit (Input ℓ) (Answer nb) (Answer nb) :=
  if h : x.length ≤ ℓ then .ask () ⟨x, h⟩ .ret else .ret fun _ => 0
/-- The input as a point $\mu \Vert \mathbf{w}_1$, if it has 832 bytes. -/
def asPoint (x : Input ℓ) : Option (Str 64 × W1) :=
  if h : x.1.length = 64 + w1Len ml65 then some (⟨x.1.take 64, by simp [h]⟩, ⟨x.1.drop 64, by simp [h]⟩) else none
/-- The message representative $\mu$ of Algorithm 3, with no context. -/
def digest (X : Xof) (pk : Pk) (M : Str 64) : Str 64 := ⟨digestOf X pk.1 M.1 [], by simp [digestOf, Xof.h]⟩
/-- Algorithm 3 accepts the signature $(\tilde{c}, \text{rest})$ on `M`. -/
def Accepts (X : Xof) (b : Bound) (pk : Pk) (M : Str 64) (σ : Str 48 × Bytes) : Prop :=
  verify ml65 X b pk.1 M.1 (σ.1.1 ++ σ.2) [] = some (some true)

/-! ## The protocol -/

/-- A signing protocol for ML-DSA-65 on a network, as in `Network`. The set-up holds all steps before the message. It gives
the public key, the state of each host with the coins of later steps, and the messages of earlier sessions. -/
structure Signer (n ℓ nb : ℕ) (Ω St Msg : Type) where
  G : SimpleGraph (Fin n)
  connected : G.Connected
  coord : Fin n
  setup : Ω → Tree Unit (Input ℓ) (Answer nb) ((Pk × (Fin n → St)) × List (Str 64))
  step : Str 64 → Fin n → St → (Fin n → Option Msg) → Tree Unit (Input ℓ) (Answer nb) (St × (Fin n → Option Msg))
  out : St → Option (Str 48 × Bytes)

/-- How a coalition with view `v` moves a signature to another commitment. Some commitments have a class, and each class
has one target. A response `z` at `w` under the challenge `c` becomes `conv v (c, z)`, meant for the target under the
challenge `φ v w c`. This is `Convert` on the standard's types. -/
abbrev Move (V Cl : Type) := Convert V W1 Chal Bytes Cl

namespace Signer
variable {n : ℕ} {Ω St Msg Cl : Type} [Inhabited St] (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal)
  (T : Move (Pk × (Fin n → St)) Cl)

/-- The ticks, useful and clean steps and triangles are those of `Network`. -/
def net : Network n Unit Unit St Msg (Str 64) (Input ℓ) (Answer nb) Unit Unit where
  G := S.G
  connected := S.connected
  coord := S.coord
  key _ := ()
  init _ _ := default
  fmt _ := ⟨fun _ => (), fun _ _ => none⟩
  step := S.step
  out _ := none
/-- The session on `M` up to tick `D`, with the coordinator's output. -/
def session (M : Str 64) (acts : ℕ → Fin n → Prop) (st : Fin n → St) (D : ℕ) :
    Tree (Fin n) (Input ℓ) (Answer nb) (Option (Str 48 × Bytes)) :=
  (S.net.upTo M acts st (D + 1)).map fun x => S.out (x.st S.coord)
/-- The hosts outside the coalition of the coordinator and `F`. -/
def outside (F : Finset (Fin n)) (h : Fin n) : Prop := h ≠ S.coord ∧ h ∉ F
/-- The coalition's view: the key, and the states of its hosts. -/
def view (F : Finset (Fin n)) (s : Pk × (Fin n → St)) : Pk × (Fin n → St) :=
  (s.1, fun h => if S.outside F h then default else s.2 h)
/-- The sets of `f` hosts other than the coordinator's. -/
def sets (f : ℕ) : Finset (Finset (Fin n)) := (univ.erase S.coord).powersetCard f

/-- The set-up makes at most `Q` calls and holds at most `Q` sessions. From any states a session makes at most `Q` calls,
and at most `q` in useful steps. Each set of `f` hosts makes at most `K` of these at points of the message with a class. -/
def Bounded (D f Q q K : ℕ) : Prop :=
  (∀ ω O, ((S.setup ω).tr O).length ≤ Q ∧ ((S.setup ω).run O).2.length ≤ Q) ∧
  ∀ (s : Pk × (Fin n → St)) M O, ((S.session M (fun _ _ => True) s.2 D).tr O).length ≤ Q ∧
    ((S.session M (S.net.Useful D) s.2 D).tr O).length ≤ q ∧
    ∀ F ∈ S.sets f, ((S.session M (S.net.Useful D) s.2 D).tr O).countP (fun e => e.2 ∈ F ∧
      ∃ w, asPoint e.1 = some (digest (shake X₀ O) s.1 M, w) ∧ T.cls (S.view F s) w ≠ none) ≤ K

/-- The conversion moves the response `z` at `w` under `c`: the verifier recomputes the target of the class of `w`. -/
def Moves (v : Pk × (Fin n → St)) (w : W1) (c : Chal) (z : Bytes) : Prop :=
  ∃ π, T.cls v w = some π ∧ (ballFmt X₀ b c₀ v.1.1).commit (T.φ v w c) (T.conv v (c, z)) = some (T.target v π)

/-- The chance that a session on a uniform message gives, by tick `D`, a signature that Algorithm 3 accepts, and that each
coalition with a host that queries its point in a useful step can move. -/
def signs [Fintype Ω] (D f : ℕ) : ℝ :=
  pr fun x : Str 64 × Ω × (Input ℓ → Answer nb) =>
    let (M, ω, O) := x
    let X := shake X₀ O
    let s := ((S.setup ω).run O).1
    ∃ σ, (S.session M (fun _ _ => True) s.2 D).run O = some σ ∧ Accepts X b s.1 M σ ∧
      ∃ w : W1, commitmentOf ml65 X b s.1.1 (σ.1.1 ++ σ.2) = some w.1 ∧ ∀ F ∈ S.sets f,
        (∃ e ∈ (S.session M (S.net.Useful D) s.2 D).tr O, e.2 ∈ F ∧ asPoint e.1 = some (digest X s.1 M, w)) →
        Moves X₀ b c₀ T (S.view F s) w (chalOf X b c₀ σ.1) σ.2
end Signer

/-! ## The forger with a guess -/

/-- The hash values $\tilde{c}$ at all points. -/
def points (O : Input ℓ → Answer nb) (μ : Str 64) (w : W1) : Str 48 := ((call (μ.1 ++ w.1)).run O).first 48
/-- The answer `a` with its first bytes taken from `y`. -/
def Answer.splice {k : ℕ} (a : Answer nb) (y : Str k) : Answer nb := fun i => if h : i.1 < k then y.get ⟨i, h⟩ else a i
/-- The program `P` as one that asks for the hash values at points. All else comes from `O`. -/
def expose (O : Input ℓ → Answer nb) : Tree L (Input ℓ) (Answer nb) A → Tree L (Str 64 × W1) (Str 48) A
  | .ret a => .ret a
  | .ask l x k => match asPoint x with
    | some p => .ask l p fun y => expose O (k ((O x).splice y))
    | none => expose O (k (O x))

namespace Signer
variable {n : ℕ} {Ω St Msg Cl : Type} [Inhabited St] (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal)
  (T : Move (Pk × (Fin n → St)) Cl)

/-- The chance that the forger with guess `t` wins. It holds the coordinator, draws two messages, and takes part in a
session on `M`. At the coordinator's query number `t` among those at points of `M`, and at each repeat, it feeds its own
code the hash value of `M'` at that commitment (`redirect`). It ignores steps that come too late to matter, and presents
the output as a signature on `M'`. Its calls are those of the changed run, for which the claim takes `Q + q` as given, and four more: the key's hash, two digests and the
value for `M'`. -/
def guess [Fintype Ω] (D t : ℕ) : ℝ :=
  pr fun x : Str 64 × Str 64 × Ω × (Input ℓ → Answer nb) =>
    let (M, M', ω, O) := x
    let X := shake X₀ O
    let s := (S.setup ω).run O
    let μ := digest X s.1.1 M
    ∃ σ, redirect (· ≠ S.coord) (points O μ) (points O (digest X s.1.1 M')) t
        (onRow μ (points O) (expose O (S.session M (S.net.Useful D) s.1.2 D))) = some σ ∧
      M' ≠ M ∧ M' ∉ s.2 ∧ Accepts X b s.1.1 M' σ

/-! ## The birthday forger -/

/-- The digest of `M`, by one call, from the key's hash `tr`. -/
def digestCall (tr : Str 64) (M : Str 64) : Tree Unit (Input ℓ) (Answer nb) (Str 64) :=
  (call (tr.1 ++ [0, 0] ++ M.1)).map (·.first 64)
/-- The challenge of a hash value, by one call for its stream. -/
def chalCall (y : Str 48) : Tree Unit (Input ℓ) (Answer nb) Chal :=
  (call y.1).map fun a => chalOf ⟨fun _ => stream a, X₀.G⟩ b c₀ y

/-- The list for a request `M`. The coalition runs the steps that are useful and clean from its view, with no word from an
honest host, keeps the points of `M` with a class that hosts of `F` query, and finds the challenge at each. -/
def list (D : ℕ) (F : Finset (Fin n)) (v : Pk × (Fin n → St)) (tr M : Str 64) :
    Tree Unit (Input ℓ) (Answer nb) (List (W1 × Chal)) :=
  (digestCall tr M).bind fun μ =>
  ((S.session M (fun r h => S.net.Useful D r h ∧ S.net.Clean (S.outside F) r h) v.2 D).logged.relabel
    (fun _ => ()) id).bind fun r =>
  let l := r.2.filterMap fun e => (asPoint e.1).bind fun p =>
    if p.1 = μ ∧ e.2.1 ∈ F ∧ T.cls v p.2 ≠ none then some (p.2, e.2.2.first 48) else none
  (Tree.all l.length fun k => chalCall X₀ b c₀ l[k].2).map fun cs => List.ofFn fun k => (l[k].1, cs k)

/-- The search. It lists for each request, and hashes the target of class `π u` for each target message. It takes the
first target whose challenge is the image of a listed challenge of that class, and the first list that holds one. -/
def search (D : ℕ) (F : Finset (Fin n)) {m m' : ℕ} (Ms : Fin m ⊕ Fin m' → Str 64) (π : Fin m' → Cl)
    (v : Pk × (Fin n → St)) : Tree Unit (Input ℓ) (Answer nb) (Option (Fin m × Fin m' × Str 48)) :=
  (call v.1.1).bind fun a =>
  (Tree.all m fun i => S.list X₀ b c₀ T D F v (a.first 64) (Ms (.inl i))).bind fun lists =>
  (Tree.all m' fun u => (digestCall (a.first 64) (Ms (.inr u))).bind fun μ' =>
    (call (μ'.1 ++ (T.target v (π u)).1)).bind fun y => (chalCall X₀ b c₀ (y.first 48)).map (y.first 48, ·)).map fun ys =>
  match (univ.filter fun p : Fin m' ×ₗ Fin m => ∃ e ∈ lists (ofLex p).2,
      T.cls v e.1 = some (π (ofLex p).1) ∧ T.φ v e.1 e.2 = (ys (ofLex p).1).2).min with
  | (p : Fin m' ×ₗ Fin m) => some ((ofLex p).2, (ofLex p).1, (ys (ofLex p).1).1)
  | ⊤ => none

/-- The chance that the birthday forger of the coordinator and `F` wins, with `m` requests and `m'` targets. After the
search it requests a signature on the chosen message, follows the protocol, finds the signature's challenge by one more
call and converts the response. It wins if Algorithm 3 accepts the result on the target message, on which no session
was held. -/
def success [Fintype Ω] [Fintype Cl] (D : ℕ) (F : Finset (Fin n)) (m m' : ℕ) : ℝ :=
  pr fun x : (Fin m ⊕ Fin m' → Str 64) × (Fin m' → Cl) × Ω × (Input ℓ → Answer nb) =>
    let (Ms, π, ω, O) := x
    let s := (S.setup ω).run O
    let v := S.view F s.1
    ∃ i u y σ, (S.search X₀ b c₀ T D F Ms π v).run O = some (i, u, y) ∧
      (S.session (Ms (.inl i)) (fun _ _ => True) s.1.2 D).run O = some σ ∧
      Ms (.inr u) ≠ Ms (.inl i) ∧ Ms (.inr u) ∉ s.2 ∧
      Accepts (shake X₀ O) b s.1.1 (Ms (.inr u)) (y, T.conv v ((chalCall X₀ b c₀ σ.1).run O, σ.2))
end Signer

/-- **One round on FIPS 204.** Let SampleInBall read at most `b.ball` bytes, at least the 221 of Appendix C. Let a protocol on
`n` hosts sign by a deadline `D` below each triangle, with chance at least `σ`, and with $Q + q \le 2^{90}$ for the bounds of `Bounded`. Let `f`
hosts beside the coordinator's be corrupt, and one at least stay honest. Put $p = f (\sigma - 2^{-11})/(n - 1)$ and
$\Gamma = \sqrt{K q P B}/p$ for `P` classes and `B` challenges, and let $\Gamma \le 2^{200}$. Then either a forger with a
guess costs under $2^{192}$ calls for each success, or some birthday forger costs at most $4.02\,\Gamma$. Here the digest,
the hash value and the stream of one point count as one call (`units`). Counted apart they take at most three times as
many (`calls`). So level 192 needs $K q P / p^2$ above $2^{154.6}$ in the first count, and above $2^{151.4}$ in the second. -/
def OneOracle65 : Prop :=
  ∀ (n ℓ nb : ℕ) (Ω St Msg Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype Cl] [Nonempty Cl]
    (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl)
    (D f Q q K : ℕ) (σ : ℝ),
    let P := Fintype.card Cl
    let B := ballSize 49
    let m := requests K q P B
    let m' := targets K q P B
    let p := f * (σ - 1 / 2 ^ 11) / (n - 1)
    let Γ := √(K * q * P * B) / p
    let units : ℝ := 2 * Q + m * q + m'
    let calls : ℝ := 2 * Q + (1 + m * (q + K + 1) + 3 * m' : ℕ) + 1
    1952 ≤ ℓ → 221 ≤ b.ball → b.ball ≤ nb → 0 < f → f + 1 < n →
    (∀ j g, j ≠ S.coord → g ≠ S.coord → j ≠ g → D < S.net.triangle j g) →
    S.Bounded X₀ T D f Q q K → 0 < K → K ≤ q → Q + q ≤ 2 ^ 90 → 1 / 2 ^ 11 < σ → σ ≤ S.signs X₀ b c₀ T D f →
    Γ ≤ 2 ^ 200 →
    (∃ t ≤ q, (Q + q + 4 : ℝ) < 2 ^ 192 * S.guess X₀ b D t) ∨
    ∃ F ∈ S.sets f,
      (∀ Ms π s O, ((S.search X₀ b c₀ T D F (m := m) (m' := m') Ms π (S.view F s)).tr O).length ≤
        1 + m * (q + K + 1) + 3 * m') ∧
      units ≤ 4.02 * Γ * S.success X₀ b c₀ T D F m m' ∧
      (K * q * P / p ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) → units < 2 ^ 192 * S.success X₀ b c₀ T D F m m') ∧
      (K * q * P / p ^ 2 ≤ (2 : ℝ) ^ (151.4 : ℝ) → calls < 2 ^ 192 * S.success X₀ b c₀ T D F m m')

end LowerBounds.Rounds
