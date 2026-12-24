import Seed.Statement.Values
/-! # Varve on an ideal dealing: the game and the claims

The adversary corrupts parties at any time. A corrupt party shows its long-term secret. Each party erases its state of a
session in two steps: first all but its points of the tails, which the keys phase needs, then these too. A party that
was corrupted before its first erasure is exposed in that session: it shows its points, its own polynomials and the
keys of the capsules that it made. One corrupted between the two erasures shows its points of the tails, and the game adds the tails of its own polynomials. The
adversary picks the counted dealers, the base and the listed helpers, hands in the polynomials and files of corrupt
parties, sees each opened value as a whole polynomial, and has honest parties vote on any row of any session in any
order. A vote shows the key of every listed helper, whether or not it fits. Votes count by row, so the views that read
one row open together.

What is ideal: the dealing (honest points stay hidden, all points lie on polynomials of degree f, and openings give
true values, which the protocol gives while at most f parties are corrupt until the table's root is final), one record
of each kind in a session, and helpers' capsules, which show nothing of their keys. Seed.Statement.Capsules puts a real
KEM in the place of these capsules. Seed.Statement.Dealing holds the algebra of the dealing and the openings, and
Seed.Statement.DealingGame one dealing in the random-oracle model. Signatures, digests and consensus are outside.
Adversaries are classical. -/
noncomputable section
namespace Seed.Setup
open Classical Finset Common
variable {F S U V P K Y α : Type} [Field F] (p : Setup F S U V P)

variable (K) in
inductive Call
  | hashKey (s : S) (v : V) (j h : F) (κ : K) | hashPad (s : S) (v : V) (j h : F) (k : K)
  | hashSeed (s : S) (u : U) (y : p.Head)
  | corrupt (a : P) | secret (n : Name F S P) | inspect (s : S) (h : F)
  | deal (s : S) (D : p.Deal) | fix (s : S) (X : p.Fix K) | erase (s : S) (h : F) (all : Bool)
  | vote (s : S) (v : V) (j : F) | tail (s : S) (v : V) | testSeed (s : S) (u : U) | testTail (s : S) (v : V)

variable {p} (Y) in
abbrev Call.Reply : p.Call K → Type
  | .hashKey .. => K | .hashPad _ v .. => p.Pair v | .hashSeed .. => Y
  | .corrupt _ => Unit | .secret _ => Option K
  | .inspect s _ => Option ((F → p.Row) × (Fin (p.f s) → p.Row) × p.Coin)
  | .deal .. => Option ((v : V) → F → F → p.Pair v)
  | .fix .. => Option ((F → p.Coin) × ((v : V) → F → F → p.Pair v))
  | .erase .. => Unit | .vote .. => F → Option K
  | .tail _ v => Option (p.Tail v) | .testSeed .. => Option Y | .testTail _ v => Option (p.Tail v)

variable (K) in
/-- sound holds the sessions with at most f corrupt parties when the coin opened. wiped and cleared hold the parties that
made their first and their second erasure, and exposed and exposedTail those corrupted before them. asked holds the
calls of H(pad; ·). -/
structure State where
  corrupt : Finset P := ∅
  deal : S → Option p.Deal := fun _ => none
  fix : S → Option (p.Fix K) := fun _ => none
  sound : Finset S := ∅
  wiped : S → Finset F := fun _ => ∅
  cleared : S → Finset F := fun _ => ∅
  exposed : S → Finset F := fun _ => ∅
  exposedTail : S → Finset F := fun _ => ∅
  votes : Finset (S × V × F) := ∅
  tails : Finset (S × V) := ∅
  seedTests : Finset (S × U) := ∅
  tailTests : Finset (S × V) := ∅
  asked : Finset (S × V × F × F × K) := ∅

variable {p} (σ : p.State K)
def corruptIn (s : S) : Finset F := {j ∈ p.committee s | p.party s j ∈ σ.corrupt}
/-- The adversary may read this secret. -/
def Known : Name F S P → Prop
  | .own a => a ∈ σ.corrupt
  | .capsule s j h => p.party s j ∈ σ.corrupt ∨ h ∈ σ.exposed s
def DealOk (s : S) (D : p.Deal) : Prop := D.dealers ⊆ p.committee s ∧ D.base ⊆ D.dealers ∧ #D.base = p.T s ∧
  D.forged ⊆ corruptIn σ s
def FixOk (s : S) (X : p.Fix K) : Prop := X.listed ⊆ p.committee s ∧ #X.listed = 2 * p.f s + 1 ∧
  X.forged ⊆ corruptIn σ s
/-- A row is safe for a test of seeds (tail = false) or tails while at most f parties are exposed for it, and corrupt
parties and voters on the row number less than T. -/
def Safe (s : S) (v : V) (tail : Bool) : Prop :=
  #(if tail then σ.exposedTail s else σ.exposed s) ≤ p.f s ∧
    #{j ∈ p.committee s | p.party s j ∈ σ.corrupt ∨ (s, v, j) ∈ σ.votes} < p.T s
/-- The points of a row that the keys phase keeps: the tails alone. -/
def tailsOf (y : p.Row) : p.Row := (fun v => (((0 : p.Head), (y.1 v).1.2), 0), 0)

/-- A session takes one dealing and then one record of files with the coin. A party may erase at any time. -/
def move : p.Call K → p.State K
  | .hashPad s v j h k => { σ with asked := insert (s, v, j, h, k) σ.asked }
  | .corrupt a => { σ with
      corrupt := insert a σ.corrupt
      exposed := fun s => σ.exposed s ∪ (p.committee s \ σ.wiped s).filter (p.party s · = a)
      exposedTail := fun s => σ.exposedTail s ∪ (p.committee s \ σ.cleared s).filter (p.party s · = a) }
  | .deal s D => if σ.deal s = none ∧ DealOk σ s D then { σ with deal := Function.update σ.deal s D } else σ
  | .fix s X => if σ.deal s ≠ none ∧ σ.fix s = none ∧ FixOk σ s X then { σ with
      fix := Function.update σ.fix s X, sound := if #(corruptIn σ s) ≤ p.f s then insert s σ.sound else σ.sound } else σ
  | .erase s h all => { σ with
      wiped := Function.update σ.wiped s (insert h (σ.wiped s))
      cleared := if all then Function.update σ.cleared s (insert h (σ.cleared s)) else σ.cleared }
  | .vote s v j => if σ.fix s ≠ none ∧ j ∈ p.committee s then { σ with votes := insert (s, v, j) σ.votes } else σ
  | .tail s v => if σ.deal s ≠ none ∧ (s, v) ∉ σ.tailTests then { σ with tails := insert (s, v) σ.tails } else σ
  | .testSeed s u => if σ.deal s ≠ none then { σ with seedTests := insert (s, u) σ.seedTests } else σ
  | .testTail s v => if σ.deal s ≠ none ∧ (s, v) ∉ σ.tails then
      { σ with tailTests := insert (s, v) σ.tailTests } else σ
  | _ => σ
/-- A call that would leave a tested view outside the rule changes nothing. The claims take the rule Safe, and
controls take weaker rules. -/
def step (rule : p.State K → S → V → Bool → Prop) (x : p.Call K) : p.State K :=
  if (∀ y ∈ (move σ x).seedTests, rule (move σ x) y.1 (p.row y.2) false) ∧
    ∀ y ∈ (move σ x).tailTests, rule (move σ x) y.1 y.2 true then move σ x else σ

/-- The answer to a call, on the state that the call leaves. The dealing shows each honest helper's file. The record of
files shows the coin, each offset and each check value, as polynomials. -/
def reply (real : Bool) (ω : p.Draws K Y) : (x : p.Call K) → x.Reply Y
  | .hashKey s v j h κ => ω.key s v j h κ
  | .hashPad s v j h k => ω.pad s v j h k
  | .hashSeed s v y => ω.seed s v y
  | .corrupt _ => ()
  | .secret n => if Known σ n then some (ω.secret n) else none
  | .inspect s h => if h ∈ σ.exposed s then
      some (fun i => if i ∈ p.committee s then honest ω s i h else 0, ω.coef s h, ω.part s h)
    else if h ∈ σ.exposedTail s then
      some (fun i => if i ∈ p.committee s then tailsOf (honest ω s i h) else 0, fun k => tailsOf (ω.coef s h k), 0)
    else none
  | .deal s _ => (σ.deal s).map fun D v j h =>
      if j ∈ p.committee s \ D.dealers ∧ h ∈ p.committee s then trueFile ω s D v j h else 0
  | .fix s _ => (σ.deal s).bind fun D => (σ.fix s).map fun _ => (coin ω s D, fun v j x =>
      if j ∈ D.dealers then ((column ω s D v j x - (dealt ω s D j x).1 v).1, check ω s D v ((dealt ω s D j x).1 v))
      else if j ∈ p.committee s then (0, check ω s D v (column ω s D v j x)) else 0)
  | .erase .. => ()
  | .vote s v j => fun h => (σ.deal s).bind fun D => (σ.fix s).bind fun X =>
      if (s, v, j) ∈ σ.votes ∧ h ∈ places D X j then some (derived ω s X v j h) else none
  | .tail s v => (σ.deal s).bind fun D => if (s, v) ∈ σ.tails then some (point ω s D v 0).2 else none
  | .testSeed s u => (σ.deal s).bind fun D => if (s, u) ∈ σ.seedTests then
      some (if real then ω.seed s u (point ω s D (p.row u) 0).1 else ω.freshSeed s u) else none
  | .testTail s v => (σ.deal s).bind fun D => if (s, v) ∈ σ.tailTests then
      some (if real then (point ω s D v 0).2 else ω.freshTail s v) else none

/-- In a sound session, the fields of T parties pass on keys that H(pad; ·) was called on, and open another value than
P_v(0). The signers may all be corrupt by now. -/
def OtherValue (ω : p.Draws K Y) : Prop := ∃ s ∈ σ.sound, ∃ D ∈ σ.deal s, ∃ X ∈ σ.fix s, ∃ v signers J ks,
  signers ⊆ p.committee s ∧ #signers = p.T s ∧
  (∀ j ∈ signers, Passes ω s D X v j (J j) (ks j) ∧ ∀ h ∈ J j, (s, v, j, h, ks j h) ∈ σ.asked) ∧
  opened ω s D X v signers J ks ≠ point ω s D v 0

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
instance : Finite (Name F S P) := .of_injective (β := P ⊕ S × F × F)
  (fun | .own a => .inl a | .capsule s j h => .inr (s, j, h)) fun a b h => by cases a <;> cases b <;> simp_all
instance : Finite (p.Draws K Y) := by
  have h1 : ∀ n, Finite (Fin n → p.Row) := fun _ => inferInstance
  have h2 : ∀ s : S, Finite (F → Fin (p.f s) → p.Row) := fun s => @Pi.finite _ _ _ fun _ => h1 (p.f s)
  have : Finite ((s : S) → F → Fin (p.f s) → p.Row) := @Pi.finite _ _ _ h2
  have h3 : ∀ v : V, Finite (K → p.Pair v) := fun _ => inferInstance
  have h4 : ∀ v : V, Finite (F → F → K → p.Pair v) := fun v =>
    @Pi.finite _ _ _ fun _ => @Pi.finite _ _ _ fun _ => h3 v
  have : Finite ((v : V) → F → F → K → p.Pair v) := @Pi.finite _ _ _ h4
  have : Finite ((v : V) → p.Tail v) := Pi.finite
  have : Finite (Name F S P → K) := Pi.finite
  have : Finite (S → U → p.Head → Y) := Pi.finite
  have : Finite (S → V → F → F → K → K) := Pi.finite
  exact .of_injective (fun ω => (ω.secret, ω.part, ω.coef, ω.key, ω.pad, ω.seed, ω.freshSeed, ω.freshTail))
    fun ω ω' h => by cases ω; cases ω'; simp_all
instance : Fintype (p.Draws K Y) := .ofFinite _
instance : Nonempty (p.Draws K Y) := ⟨⟨fun _ => choice ‹_›, 0, 0, fun _ _ _ _ k => k, fun _ _ _ _ _ => 0,
  fun _ _ _ => choice ‹_›, fun _ _ => choice ‹_›, 0⟩⟩

abbrev Adversary (p : Setup F S U V P) (K Y α : Type) := Prog (p.Call K) (Call.Reply Y) α
def play (rule : p.State K → S → V → Bool → Prop) (real : Bool) (𝒜 : p.Adversary K Y α)
    (E : α → p.Draws K Y → p.State K → Prop) : ℝ :=
  chance (fun ω x σ => (reply (step σ rule x) real ω x, step σ rule x)) {} 𝒜 E

variable (p K Y)
/-- ε is a chance, no party sits at the point 0, committees have at most N parties, f < T, and mac is ε-universal. -/
def Ok (N : ℕ) (ε : ℝ) : Prop := 0 ≤ ε ∧
  (∀ s, 0 ∉ p.committee s ∧ #(p.committee s) ≤ N ∧ p.f s < p.T s) ∧ ∀ v, Universal (p.mac v) ε
/-- Uniqueness. n bounds the adversary's calls of H(pad; ·), verifiers' calls among them, and the second term counts the
calls of honest dealers and helpers. -/
def Unique (N : ℕ) (ε : ℝ) : Prop := ∀ rule real (𝒜 : p.Adversary K Y Unit) (n : ℕ),
  𝒜.Calls (· matches .hashPad ..) n →
    play rule real 𝒜 (fun _ ω σ => OtherValue σ ω) ≤ (n + Fintype.card S * Fintype.card V * N ^ 2) * ε
/-- Secrecy. The adversary tests any views that keep the rule, and gets their seeds and tails or uniform values. n bounds
its calls of H(key; ·) and H(pad; ·), and m those of H(seed; ·). The second term pays for the keys of forged capsules,
each of which is one guess of a secret. -/
def Hidden (N : ℕ) (rule : p.State K → S → V → Bool → Prop) : Prop := ∀ (𝒜 : p.Adversary K Y Bool) (n m : ℕ),
  𝒜.Calls (· matches .hashKey .. | .hashPad ..) n → 𝒜.Calls (· matches .hashSeed ..) m →
    |play rule true 𝒜 (fun b _ _ => b = true) - play rule false 𝒜 (fun b _ _ => b = true)| ≤
      (n + Fintype.card S * N ^ 2) / Fintype.card K + m / Fintype.card F ^ p.a
/-- Completeness, on any draws. A party that dealt honestly or is missing derives a field that passes and gives P_v(j). -/
def Complete : Prop := ∀ (ω : p.Draws K Y) s (D : p.Deal) (X : p.Fix K) v j, #X.listed = 2 * p.f s + 1 →
  0 ∉ X.listed → #X.forged ≤ p.f s → j ∉ D.forged →
    ∃ J, Passes ω s D X v j J (derived ω s X v j) ∧ read ω s D X v j J (derived ω s X v j) = point ω s D v j
/-- The signed seed. A finalization is T votes on one seed y'. If honest parties sign y alone and fewer than T keys are
corrupt, then y' is y. This is a count alone. That honest parties name one seed is a premise, which in Theorem 1 of proofs/varve.md follows
from Unique if at most f parties were corrupt while the table was made and while the view ran, and all honest voters read one chain. -/
def SignedSeed (P Y : Type) : Prop := ∀ (T : ℕ) (signers corrupt : Finset P) (named : P → Y) y y',
  T ≤ #signers → #corrupt < T → (∀ j ∉ corrupt, named j = y) → (∀ j ∈ signers, named j = y') → y' = y
/-- The claims on the ideal dealing. -/
def Claim : Prop := ∀ N ε, p.Ok N ε → p.Unique K Y N ε ∧ p.Hidden K Y N Safe ∧ p.Complete K Y
end Seed.Setup
