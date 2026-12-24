import Seed.Statement.Dealing
/-! # One dealing on a log, in the random-oracle model

A dealer shares U values at degree d among the members and adds k blinding polynomials. Member j gets its point through
a capsule and a public part: the point is H(stream; j, κ_j) plus the part, where κ_j is the capsule's key. The hash
H(weigh; ·) of the posts gives the Hankel weights g, and the dealer posts the response Z = blind + Hankel(g) F, which
has k polynomials of degree d. Member j accepts if Z(j) = blind(j) + Hankel(g) F(j).

There are two games. In the first the dealer is corrupt, and the claim is that the points of the members that accept
lie on polynomials of degree d. In the second it is honest, and the claim is that a simulator plays all posts from the
points of corrupted members alone, as the ideal dealing of Seed.Statement.Game gives them.

Capsules are ideal: a capsule shows nothing of its key, and it fixes the key that its receiver holds. So the session's
KEM keys, the process seed, their erasure and a dealer's search for a decryption failure are outside, and real capsules
add an IND-CCA term and a failure rate each. Left to the
session are signatures, the log's order, digests in the place of parts, missing parts, the count of dealers and the
joining of many dealings. A complaint and its answer add nothing here: the answer opens the capsule of the complainer,
whose point the header fixes (first game), and an honest dealer gets complaints from corrupted members alone, whose
keys are shown already (second game, with HonestPasses). -/
noncomputable section
namespace Seed.DealingGame
open Classical Finset Polynomial Common Seed.Dealing
variable {F K : Type} [Field F]

/-- A member's point: its U dealt values and its k blinds. -/
abbrev Point (F : Type) (U k : ℕ) := (Fin U → F) × (Fin k → F)
abbrev Weights (F : Type) (U k : ℕ) := Fin (k + U - 1) → F
/-- The check of member j on its point y. -/
def Accepts {U k : ℕ} (g : Weights F U k) (Z : Fin k → F[X]) (j : F) (y : Point F U k) : Prop :=
  ∀ c, (Z c).eval j = y.2 c + hankel k g y.1 c

/-! ## A corrupt dealer: binding -/
namespace Corrupt
variable {U k : ℕ}
/-- What the dealer posts for each member: a capsule, named here by its key, and a public part. -/
abbrev Header (F K : Type) (U k : ℕ) := F → K × Point F U k
/-- The random oracles H(stream; ·) and H(weigh; ·). -/
abbrev Draws (F K : Type) (U k : ℕ) := (F → K → Point F U k) × (Header F K U k → Weights F U k)
/-- The point of member j under the header h. -/
def point (ω : Draws F K U k) (h : Header F K U k) (j : F) : Point F U k := ω.1 j (h j).1 + (h j).2

variable (F K U k) in
/-- The adversary calls the oracles, and posts a header h and a response Z together with a set A of members. -/
inductive Call
  | stream (j : F) (κ : K) | weigh (h : Header F K U k) | post (h : Header F K U k) (Z : Fin k → F[X]) (A : Finset F)
abbrev Call.Reply : Call F K U k → Type | .stream .. => Point F U k | .weigh _ => Weights F U k | .post .. => Unit
def reply (ω : Draws F K U k) : (x : Call F K U k) → x.Reply
  | .stream j κ => ω.1 j κ | .weigh h => ω.2 h | .post .. => ()

/-- A post is loose if all of A, a set of members, accept a response of degree at most d, and the points of some value
on A lie on no polynomial of degree at most d. The adversary picks A last, so A may be the members that it has left
honest. -/
def Loose (ω : Draws F K U k) (M : Finset F) (d : ℕ) (h : Header F K U k) (Z : Fin k → F[X]) (A : Finset F) : Prop :=
  A ⊆ M ∧ (∀ c, (Z c).natDegree ≤ d) ∧ (∀ j ∈ A, Accepts (ω.2 h) Z j (point ω h j)) ∧
    ∃ i, ¬ OnPoly d A fun j => (point ω h j).1 i

/-- The same for sharings of zero: the response has the constant 0, and the points lie on no polynomial of degree at
most d with the constant 0. -/
def LooseZero (ω : Draws F K U k) (M : Finset F) (d : ℕ) (h : Header F K U k) (Z : Fin k → F[X]) (A : Finset F) : Prop :=
  A ⊆ M ∧ (∀ c, (Z c).natDegree ≤ d ∧ (Z c).eval 0 = 0) ∧ (∀ j ∈ A, Accepts (ω.2 h) Z j (point ω h j)) ∧
    ∃ i, ¬ ∃ P : F[X], P.natDegree ≤ d ∧ P.eval 0 = 0 ∧ ∀ j ∈ A, P.eval j = (point ω h j).1 i

variable (F K) [Fintype F] [Fintype K]
instance : Finite (Draws F K U k) := by
  have : Finite (F → K → Point F U k) := inferInstance
  have : Finite (Header F K U k → Weights F U k) := inferInstance
  exact Finite.instProd
instance : Fintype (Draws F K U k) := .ofFinite _
/-- Binding. Over n calls of H(weigh; ·) and posts, some post is loose with chance at most n times the number of sets
of d + 2 members, over |F|^k. The state is the list of calls. -/
def Binds : Prop := ∀ (U k d : ℕ) (M : Finset F) (𝒜 : Prog (Call F K U k) Call.Reply Unit) (n : ℕ),
  𝒜.Calls (· matches .weigh _ | .post ..) n →
    chance (fun (ω : Draws F K U k) x xs => (reply ω x, x :: xs)) [] 𝒜
      (fun _ ω xs => ∃ h Z A, Call.post h Z A ∈ xs ∧ Loose ω M d h Z A) ≤
        n * (#M).choose (d + 2) / Fintype.card F ^ k
/-- Binding for sharings of zero, where the point 0 counts as one more member. -/
def BindsZero : Prop := ∀ (U k d : ℕ) (M : Finset F) (𝒜 : Prog (Call F K U k) Call.Reply Unit) (n : ℕ), 0 ∉ M →
  𝒜.Calls (· matches .weigh _ | .post ..) n →
    chance (fun (ω : Draws F K U k) x xs => (reply ω x, x :: xs)) [] 𝒜
      (fun _ ω xs => ∃ h Z A, Call.post h Z A ∈ xs ∧ LooseZero ω M d h Z A) ≤
        n * (#M + 1).choose (d + 2) / Fintype.card F ^ k
end Corrupt

/-! ## An honest dealer: completeness, simulation and hiding -/
/-- The members that receive points, the d streamed ones among them, and the sizes. For sharings of zero (zero = true)
the blinds have the constant 0 too. At most limit members are corrupted, and shown says whether the adversary may read
the dealt polynomials themselves, as later steps of a session open functions of them. -/
structure Plan (F : Type) where
  (members streamed : Finset F)
  (U k d limit : ℕ)
  (zero shown : Bool)

namespace Plan
variable (p : Plan F)
abbrev Pt := Point F p.U p.k
def Ok : Prop := 0 ∉ p.members ∧ p.streamed ⊆ p.members ∧ #p.streamed = p.d

/-- Capsule keys, the two oracles (the weights hash the parts, since ideal capsules show nothing) and k constants. The
last three fields serve the ideal world alone: the ideal dealing's coefficients, and the simulator's response and parts. -/
structure Draws (K : Type) where
  key : F → K
  stream : F → K → p.Pt
  weigh : (F → p.Pt) → Weights F p.U p.k
  const : Fin p.k → F
  coef : Fin p.U → Fin p.d → F
  resp : Fin p.k → Fin p.d → F
  part : F → p.Pt

/-- What a dealing consists of: the dealt polynomials, each member's point, the public parts and the response. -/
structure Dealt where
  value : Fin p.U → F[X]
  point : F → p.Pt
  part : F → p.Pt
  resp : Fin p.k → F[X]

variable {p} (x : Fin p.U → F) (ω : p.Draws K)
/-- The polynomial of degree at most d with the constant c that takes the value y j at each streamed member j. -/
def through (c : F) (y : F → F) : F[X] := Lagrange.interpolate (insert 0 p.streamed) id fun j => if j = 0 then c else y j
/-- The honest dealer. The streams of the streamed members are their points, so their parts are zero. -/
def real : p.Dealt :=
  let pad j := ω.stream j (ω.key j)
  let value i := through (p := p) (x i) fun j => (pad j).1 i
  let blind c := through (p := p) (if p.zero then 0 else ω.const c) fun j => (pad j).2 c
  let point j : p.Pt := (fun i => (value i).eval j, fun c => (blind c).eval j)
  let part j := if j ∈ p.members then point j - pad j else 0
  ⟨value, point, part, fun c => blind c + ∑ i : Fin p.U, C (weight (ω.weigh part) c i) * value i⟩
/-- The ideal dealing draws uniform polynomials with the constants x. The simulator draws uniform parts and a uniform
response without reading them, and sets a member's blinds so that its check holds. -/
def ideal : p.Dealt :=
  let value i := poly (x i) (ω.coef i)
  let part j := if j ∈ p.members \ p.streamed then ω.part j else 0
  let resp c := poly (if p.zero then 0 else ω.const c) (ω.resp c)
  let point j : p.Pt := (fun i => (value i).eval j,
    fun c => (resp c).eval j - hankel p.k (ω.weigh part) (fun i => (value i).eval j) c)
  ⟨value, point, part, resp⟩

variable (p K) in
inductive Call | posts | stream (j : F) (κ : K) | weigh (h : F → p.Pt) | corrupt (j : F) | values
abbrev Call.Reply : p.Call K → Type
  | .posts => (F → p.Pt) × (Fin p.k → F[X]) | .stream .. => p.Pt | .weigh _ => Weights F p.U p.k
  | .corrupt _ => Option K | .values => Option (Fin p.U → F[X])
/-- The state is the set of corrupted members. -/
def step : p.Call K → Finset F → Finset F
  | .corrupt j, W => if j ∈ p.members ∧ #W < p.limit then insert j W else W
  | _, W => W
/-- The answer on the state that the call leaves. A corrupted member shows its capsule's key, which gives its point. In
the ideal world the simulator answers H(stream; j, κ_j) from the point of j once j is corrupted, and this is its only
read of the dealt polynomials. A dealer that is corrupted later shows the polynomials and all keys, which are the calls
values and corrupt. -/
def reply (isReal : Bool) (W : Finset F) : (y : p.Call K) → y.Reply :=
  let D := if isReal then real x ω else ideal x ω
  fun
  | .posts => (D.part, D.resp)
  | .stream j κ => if ¬ isReal ∧ j ∈ W ∧ κ = ω.key j then D.point j - D.part j else ω.stream j κ
  | .weigh h => ω.weigh h
  | .corrupt j => if j ∈ W then some (ω.key j) else none
  | .values => if p.shown then some D.value else none

variable [Fintype F] [Fintype K] [Nonempty K]
instance : Finite (p.Draws K) := by
  have : Finite (F → K → p.Pt) := inferInstance
  have : Finite ((F → p.Pt) → Weights F p.U p.k) := inferInstance
  have : Finite (Fin p.U → Fin p.d → F) := inferInstance
  have : Finite (Fin p.k → Fin p.d → F) := inferInstance
  have : Finite (F → p.Pt) := inferInstance
  exact .of_injective (fun ω => (ω.key, ω.stream, ω.weigh, ω.const, ω.coef, ω.resp, ω.part))
    fun a b h => by cases a; cases b; simp_all
instance : Fintype (p.Draws K) := .ofFinite _
instance : Nonempty (p.Draws K) := ⟨⟨fun _ => Classical.choice ‹_›, 0, 0, 0, 0, 0, 0⟩⟩
/-- The chance that the adversary says true. -/
def play (isReal : Bool) (𝒜 : Prog (p.Call K) Call.Reply Bool) : ℝ :=
  chance (fun (ω : p.Draws K) y W => (reply x ω isReal (step y W) y, step y W)) ∅ 𝒜 fun a _ _ => a = true

variable (p K)
/-- An honest member never complains of an honest dealer: the response has degree at most d, and the point that the
member computes from its key and its part is the dealer's, lies on the dealt polynomials and passes the check. -/
def HonestPasses : Prop := ∀ (x : Fin p.U → F) (ω : p.Draws K), let D := real x ω
  (∀ i, (D.value i).natDegree ≤ p.d ∧ (D.value i).eval 0 = x i) ∧ (∀ c, (D.resp c).natDegree ≤ p.d) ∧
  ∀ j ∈ p.members, ω.stream j (ω.key j) + D.part j = D.point j ∧ (∀ i, (D.point j).1 i = (D.value i).eval j) ∧
    Accepts (ω.weigh D.part) D.resp j (D.point j)
/-- Simulation, for any number of corrupted members, corrupted at any time. The honest dealer's world and the ideal one
differ by n/|K| at most, where n bounds the calls of H(stream; ·), each a guess of a hidden key. -/
def Simulates : Prop := ∀ (x : Fin p.U → F) (𝒜 : Prog (p.Call K) Call.Reply Bool) (n : ℕ), (p.zero → x = 0) →
  𝒜.Calls (· matches .stream ..) n → |play x true 𝒜 - play x false 𝒜| ≤ n / Fintype.card K
/-- Hiding. With at most d members corrupted and the polynomials not shown, two dealt vectors look alike. -/
def Hides : Prop := p.limit ≤ p.d → p.zero = false → p.shown = false →
  ∀ (x x' : Fin p.U → F) (𝒜 : Prog (p.Call K) Call.Reply Bool) (n : ℕ),
    𝒜.Calls (· matches .stream ..) n → |play x true 𝒜 - play x' true 𝒜| ≤ n / Fintype.card K
end Plan

variable (F K) [Fintype F] [Fintype K] [Nonempty K]
def Claim : Prop := Corrupt.Binds F K ∧ Corrupt.BindsZero F K ∧ ∀ p : Plan F, p.Ok → p.HonestPasses K ∧ p.Simulates K ∧ p.Hides K
end Seed.DealingGame
