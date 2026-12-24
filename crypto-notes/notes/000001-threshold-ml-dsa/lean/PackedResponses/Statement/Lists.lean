import PackedResponses.Statement.Game
/-! # Second listings: the coin and the marks

Section 4 of proofs/packed-responses.md: the coin of a list, and parts (a) to (c) and the single response of (e) of Lemma 4 on the histories of honest
signers. The coin lies in any field F, finite in the claim Coin, where that file has the prime 2^255 - 19. -/
noncomputable section
namespace PackedResponses
open Classical Finset Function Polynomial Common
variable {P F : Type} [Fintype P] [LinearOrder P] [Field F]

/-! ## The coin -/
section
variable (num : P → F) {f : ℕ} (τ : {U : Finset P // #U = f} → F)
/-- The polynomial φ_U of degree f, with the value 1 at 0 and zeros on U. -/
def phiZero (U : Finset P) : F[X] := ∏ u ∈ U, Lagrange.basisDivisor 0 (num u)
/-- The coin ∑ φ_U τ_U. -/
def coin : F[X] := ∑ U, C (τ U) * phiZero num U.1
/-- The point of l, from the sets that miss l. -/
def ownPoint (l : P) : F := ∑ U with l ∉ U.1, τ U * (phiZero num U.1).eval (num l)
/-- The message of l at List: for each of the f + 1 coefficients its term of the interpolation from the points of S, under pads. -/
def terms (pad : P → P → Fin (f + 1) → F) (S : Finset P) (l : P) : Fin (f + 1) → F :=
  (fun r : Fin (f + 1) => (Lagrange.basis S num l).coeff r * ownPoint num τ l) + pairs pad S l
end
/-- **The coin.** Numbers are distinct and not 0. The coin has degree at most f and meets each own point, and the messages of
all members of a signer set of f + 1 or more sum to its coefficients. A point outside a set U₀ takes each value for one piece τ(U₀). With uniform pads
for honest pairs, the messages of all honest signers but one, who is fixed ahead, are uniform whatever the pieces are. The
chance of the stop in Lemma 4 against adaptive guesses is left out. -/
def Coin : Prop := ∀ (P F : Type) [Fintype P] [LinearOrder P] [Field F] [Fintype F] (num : P → F), Injective num → (∀ l, num l ≠ 0) →
  ∀ (f : ℕ) (τ : {U : Finset P // #U = f} → F) (S : Finset P),
  (coin num τ).degree ≤ f ∧ (∀ l, (coin num τ).eval (num l) = ownPoint num τ l) ∧
  (f < #S → ∀ pad, ∑ l ∈ S, terms num τ pad S l = fun r : Fin (f + 1) => (coin num τ).coeff r) ∧
  (∀ U₀ l, l ∉ U₀.1 → Bijective fun x => ownPoint num (update τ U₀ x) l) ∧
  ∀ (C : Finset P) (known : P → P → Fin (f + 1) → F), ∀ g ∈ S \ C,
    (unif (P → P → Fin (f + 1) → F)).map (fun pad (l : ↥((S \ C).erase g)) =>
      terms num τ (fun i j => if i ∉ C ∧ j ∉ C then pad i j else known i j) S l) = unif _

/-! ## Histories -/
/-- A key with lists. Att holds the attempts and D the names d₁ of lists. The name of a stock fixes its sets (S, W), its home.
The name of a list fixes S, W, the approvers V, the attempts by position and the true coin. A worker holds the attempts of the
stocks that it has bound, whose sets passed the tests of Commit. That a state binds one stock, so that a nonce is one attempt,
is not modelled, and approval is a fixed predicate on a party and a list. -/
structure ListKey (P F : Type) [Field F] where
  (Att D : Type) (f T T₀ J : ℕ) (C : Finset P) (num : P → F) (home : Att → Finset P × Finset P)
  (S W V : D → Finset P) (att : D → List Att) (coin : D → F[X]) (approves : P → D → Prop) (holds : P → Att → Prop)
namespace ListKey
variable (Λ : ListKey P F)
/-- The tests of Commit on the sets: S has T members and holds W, which has more than f. -/
def Sets (S W : Finset P) : Prop := #S = Λ.T ∧ W ⊆ S ∧ Λ.f < #W
structure Fits : Prop where
  few : #Λ.C ≤ Λ.f
  majority : 2 * Λ.f + 1 ≤ Λ.T
  approvers : Λ.f < Λ.T₀
  apart : Injective Λ.num
  degree : ∀ d, (Λ.coin d).degree ≤ Λ.f
  bound : ∀ i x, Λ.holds i x → i ∈ (Λ.home x).2 ∧ Λ.Sets (Λ.home x).1 (Λ.home x).2
/-- The label lb of a Stage. The set O and the challenges, which it also hashes, only refine it. -/
structure Label where (d : Λ.D) (κ : F[X]) (places : Finset ℕ)
inductive Mark | free | listed | spent
/-- What a worker keeps: counts and marks of attempts, the lists that it holds with their kept coefficients, and the label of
each staged position that has no response yet. -/
structure Memory where
  (count : Λ.Att → ℕ) (mark : Λ.Att → Mark) (held : Λ.D → Option (Option F[X])) (staged : Λ.D → ℕ → Option Λ.Label)
inductive Event | list (i : P) (d : Λ.D) | stage (i : P) (lb : Λ.Label) | tag (i : P) (d : Λ.D) (κ : F[X])
  | respond (i : P) (lb : Λ.Label) (a : ℕ) | close (i : P) (d : Λ.D)
variable {Λ}
def Event.party : Λ.Event → P | list i _ | stage i _ | tag i .. | respond i .. | close i _ => i
/-- The label names the attempt x at one of its positions. -/
def Label.Names (lb : Λ.Label) (x : Λ.Att) : Prop := ∃ a ∈ lb.places, (Λ.att lb.d)[a]? = some x
/-- The coefficients κ are f + 1 values whose polynomial meets the point of i. -/
def Meets (i : P) (d : Λ.D) (κ : F[X]) : Prop := κ.degree ≤ Λ.f ∧ κ.eval (Λ.num i) = (Λ.coin d).eval (Λ.num i)
/-- The tests of Table C on an event, at the memory m of its party and after the history h. All flags count as set, and the caps
of 64 attempts and four responses are dropped, which only widens the histories. A tag counts if its sender is corrupt or has
sent it. -/
def Tests (h : List Λ.Event) (m : Λ.Memory) : Λ.Event → Prop
  | .list i d => (Λ.V d ⊆ Λ.S d ∧ #(Λ.V d) = Λ.T₀) ∧ (i ∈ Λ.V d → Λ.approves i d) ∧ if i ∈ Λ.W d then Λ.att d ≠ [] ∧ (Λ.att d).Nodup ∧
      ∀ x ∈ Λ.att d, Λ.holds i x ∧ Λ.home x = (Λ.S d, Λ.W d) ∧ m.mark x = .free ∧ m.count x < Λ.J
    else i ∈ Λ.S d ∧ Λ.Sets (Λ.S d) (Λ.W d)
  | .stage i lb => (m.held lb.d = some none ∧ Meets i lb.d lb.κ ∨ m.held lb.d = some (some lb.κ)) ∧
      ∀ a ∈ lb.places, ∃ x, (Λ.att lb.d)[a]? = some x ∧ m.mark x = .listed
  | .tag i d κ => i ∈ Λ.S d \ Λ.W d ∧ Λ.Sets (Λ.S d) (Λ.W d) ∧ Meets i d κ
  | .respond _ lb a => m.staged lb.d a = some lb ∧
      (#(Λ.W lb.d) < 2 * Λ.f + 1 → ∀ l ∈ Λ.S lb.d \ Λ.W lb.d, l ∈ Λ.C ∨ .tag l lb.d lb.κ ∈ h)
  | .close _ d => m.held d ≠ none
/-- What an event does to the memory of its party. A failed test that closes a list is an event close. -/
def after (m : Λ.Memory) : Λ.Event → Λ.Memory
  | .list i d => if i ∈ Λ.W d then ⟨fun x => if x ∈ Λ.att d then m.count x + 1 else m.count x,
      fun x => if x ∈ Λ.att d then .listed else m.mark x, update m.held d (some none), m.staged⟩ else m
  | .stage _ lb => ⟨m.count, fun x => if lb.Names x then .spent else m.mark x, update m.held lb.d (some (some lb.κ)),
      update m.staged lb.d fun a => if a ∈ lb.places then some lb else m.staged lb.d a⟩
  | .tag .. => m
  | .respond _ lb a => { m with staged := update m.staged lb.d (update (m.staged lb.d) a none) }
  | .close _ d => ⟨m.count, fun x => if x ∈ Λ.att d ∧ m.mark x = .listed then .free else m.mark x, update m.held d none,
      update m.staged d fun _ => none⟩
/-- The histories of steps that passed at honest parties, newest first, with all memories. -/
inductive Run : List Λ.Event → (P → Λ.Memory) → Prop
  | start : Run [] fun _ => ⟨0, fun _ => .free, fun _ => none, fun _ _ => none⟩
  | step {h m} (e : Λ.Event) : Run h m → e.party ∉ Λ.C → Tests h (m e.party) e →
      Run (e :: h) (update m e.party (after (m e.party) e))
/-- All honest members of S have sent List on d, and there is one. -/
def Opened (h : List Λ.Event) (d : Λ.D) : Prop := (∃ l, .list l d ∈ h) ∧ ∀ l ∈ Λ.S d \ Λ.C, .list l d ∈ h
/-- All honest workers have responded under one label at one position, and there is one. -/
def Released (h : List Λ.Event) (lb : Λ.Label) (a : ℕ) : Prop :=
  (∃ i, .respond i lb a ∈ h) ∧ ∀ i ∈ Λ.W lb.d \ Λ.C, .respond i lb a ∈ h
/-- The stop of Lemma 4 did not occur: no Stage held the true coin of a list before the list opened. -/
def Unstopped (h : List Λ.Event) : Prop := ∀ i lb h', .stage i lb :: h' <:+ h → lb.κ = Λ.coin lb.d → Opened h' lb.d
end ListKey
open ListKey in
/-- **Lemma 4 (a), (b), (c) and the single response of (e).** (a) At most J lists that name an attempt of an honest worker open,
and all honest workers of an opened list hold its attempts. That the stock is sound is left out. (b) A worker stages an
attempt once. (e) It responds on an attempt once. (c) A release lies on the true coin, at a position that all honest workers
staged. With no stop, which is a premise here, it lies in an opened list that all honest approvers approved, and there is one. -/
def Marks : Prop := ∀ (P F : Type) [Fintype P] [LinearOrder P] [Field F] (Λ : ListKey P F), Λ.Fits → ∀ h m, Run (Λ := Λ) h m →
  (∀ i x, i ∉ Λ.C → Λ.holds i x → {d | x ∈ Λ.att d ∧ Opened h d}.encard ≤ Λ.J) ∧
  (∀ d, Opened h d → ∀ x ∈ Λ.att d, ∀ g ∈ Λ.W d \ Λ.C, Λ.holds g x) ∧
  (∀ i x, h.countP (fun e => ∃ lb, e = .stage i lb ∧ lb.Names x) ≤ 1) ∧
  (∀ i x, h.countP (fun e => ∃ lb a, e = .respond i lb a ∧ (Λ.att lb.d)[a]? = some x) ≤ 1) ∧
  ∀ lb a, Released h lb a → lb.κ = Λ.coin lb.d ∧ a ∈ lb.places ∧ (∀ g ∈ Λ.W lb.d \ Λ.C, .stage g lb ∈ h) ∧
    (Unstopped h → Opened h lb.d ∧ (Λ.V lb.d \ Λ.C).Nonempty ∧ ∀ v ∈ Λ.V lb.d \ Λ.C, Λ.approves v lb.d)
end PackedResponses
