import PackedResponses.Statement.Points
/-! # Packed responses: messages, locks and the simulator

Sections 1 and 2 of proofs/packed-responses.md on values: Open, the three parts of a response, Carry and the coordinator's
decoding, then Lemma 2 as a game against a written simulator. The order of messages is that of Rime in turns and of the ramp,
where each worker locks the points of all others. Pingo's keepers are left out.

What the game takes as given.
* Labels do not collide, so a label is a value that fixes its fields.
* The streams of hidden sets and of honest pairs are uniform, and all other streams are any fixed values, as (Z2) allows. A lock
  is ideal: a party that sends a lock seed shows the stream of this seed, and nothing else reads it. Statement/Locks.lean puts
  seeds and a random oracle under the streams of sets and under the covers. Masks stay uniform, as after the step to random functions under pair keys (Lemma 1
  (f) of proofs/rime.md, and on a ramp Game 3 of proofs/rime-wider.md).
* Single use (Lemma 2 of proofs/rime.md) is a rule of the game. Part (c) of Lemma 2 in proofs/packed-responses.md is this rule read on labels, so it
  is assumed and not proved.
* A game has one universe, and corruption is static.
* Whole tables of uniform values stand for lazy draws, in the games, the simulator and the reduction. No claim states their
  lazy form. -/
set_option synthInstance.maxSize 2048
noncomputable section
namespace PackedResponses
open Classical Finset Function Common
open scoped ENNReal
variable {P α : Type} [Fintype P] [LinearOrder P]

/-- The labels in use. Cls holds the labels (cm, j, e) of classes, Lab the labels (lb, j) of responses and Mask the names of
lasting masks. A label of a response fixes the workers W, the senders O, the label of the class at each place, the challenge
and the name of the mask. -/
structure Labels (ρ : Row P) where
  (Cls Lab Mask : Type) [fin₁ : Fintype Cls] [fin₂ : Fintype Lab] [fin₃ : Fintype Mask]
  (workers : Finset P → Prop) (W O : Lab → Finset P) (cls : Lab → P → Cls) (c : Lab → Fin 256 → ℤ) (mask : Lab → Mask)
  many : ∀ W, workers W → ρ.f < #W
attribute [instance] Labels.fin₁ Labels.fin₂ Labels.fin₃
variable {ρ : Row P} {L : Labels ρ}
/-- The tests on the sets of a label: W is a worker set, and O holds W and has T_O members. -/
def Labels.Ok (L : Labels ρ) (x : L.Lab) : Prop := L.workers (L.W x) ∧ L.W x ⊆ L.O x ∧ #(L.O x) = ρ.f + ρ.k

/-- All streams: the pieces m(i, label, U) of classes, the lasting masks σ(name, U), the pairwise masks of Open and of high
parts, and the covers (label, l, g) that g holds for the point of l. -/
abbrev Streams (L : Labels ρ) := (P → L.Cls → ρ.Sets → ρ.Low) × (L.Mask → ρ.Sets → ρ.Low) ×
  (L.Mask → Finset P → P → P → ρ.Low) × (L.Lab → P → P → ρ.High) × (L.Lab → P → P → ρ.Point)
/-- The mask of i among W: the stream of each pair, added by its lower end and taken off by its upper end. -/
def pairs {G : Type} [AddCommGroup G] (t : P → P → G) (W : Finset P) (i : P) : G :=
  ∑ g ∈ W with i < g, t i g - ∑ g ∈ W with g < i, t g i
namespace Streams
variable (τ : Streams L)
abbrev piece := τ.1
abbrev lasting := τ.2.1
abbrev openMask := τ.2.2.1
abbrev highMask := τ.2.2.2.1
abbrev cover := τ.2.2.2.2
/-- The class of worker i under a label. -/
def classOf (i : P) (n : L.Cls) : ρ.Low := ∑ U with i ∉ U.1, τ.piece i n U
/-- The message of Open: the share, each σ_U for which i is the first member of W₀ outside U, and the masks. -/
def opened (share : Vec 5 ℤ) (ν : L.Mask) (W₀ : Finset P) (i : P) : ρ.Low :=
  ρ.frac _ share + ∑ U with i ∉ U.1 ∧ ∀ j ∈ W₀ \ U.1, i ≤ j, τ.lasting ν U + pairs (τ.openMask ν W₀) W₀ i
/-- The vectors a_U of a label. -/
def sums (x : L.Lab) (U : ρ.Sets) : ρ.Low :=
  ∑ i ∈ L.W x \ U.1, τ.piece i (L.cls x i) U - scale (L.c x) (τ.lasting (L.mask x) U)
/-- The locked point of l: its point, plus one cover for each worker other than l. -/
def locked (x : L.Lab) (l : P) : ρ.Point := ρ.point (τ.sums x) l + ∑ g ∈ (L.W x).erase l, τ.cover x l g
/-- The response of worker i with the nonce y: the high part, the covers for the other members of O, and its locked point. -/
def response (y share : Vec 5 ℤ) (x : L.Lab) (i : P) : ρ.High × (P → ρ.Point) × ρ.Point :=
  (res _ y + scale (L.c x) (ρ.frac _ share) + pairs (τ.highMask x) (L.W x) i,
    fun l => if l ∈ (L.O x).erase i then τ.cover x l i else 0, τ.locked x i)
end Streams
/-- The coordinator removes the covers, reads the lanes, adds c ŝ, joins this with the sum of the high parts, adds the public
terms pub / D in both moduli and centres the result. -/
def combine (h : ρ.Fits) (x : L.Lab) (s : ρ.Low) (r : P → ρ.High × (P → ρ.Point) × ρ.Point) (carried : P → ρ.Point)
    (pub : Vec 5 ℤ) : Vec 5 ℤ :=
  let Z l := (if l ∈ L.W x then (r l).2.2 else carried l) - ∑ g ∈ (L.W x).erase l, (r g).2.1 l
  ρ.join h.coprime (ρ.lanes (L.O x) Z + scale (L.c x) s + ρ.frac _ pub) (∑ i ∈ L.W x, (r i).1 + ρ.frac _ pub)
/-- **The packed response decodes.** Let each worker's nonce lie on its class, let the shares of W and of the set W₀ that ran
Open have one sum, and let z be the integer vector ∑ y_i + c ∑ shares + public terms, with shares and terms over D. If z is
shorter than γ₁ - β, then on all streams the coordinator's result from honest messages is z. -/
def Decodes : Prop := ∀ (P : Type) [Fintype P] [LinearOrder P] (ρ : Row P) (h : ρ.Fits) (L : Labels ρ) (τ : Streams L) (x : L.Lab)
  (W₀ : Finset P) (y share share₀ : P → Vec 5 ℤ) (pub z : Vec 5 ℤ), L.Ok x → L.workers W₀ →
  (∀ i ∈ L.W x, res _ (y i) = τ.classOf i (L.cls x i)) → ∑ i ∈ W₀, share₀ i = ∑ i ∈ L.W x, share i →
  ρ.D • z = ρ.D • ∑ i ∈ L.W x, y i + scale (L.c x) (∑ i ∈ L.W x, share i) + pub → size z < 524288 - 196 →
  combine h x (∑ i ∈ W₀, τ.opened (share₀ i) (L.mask x) W₀ i) (fun i => τ.response (y i) (share i) x i) (τ.locked x) pub = z

/-! ## The game -/
/-- What is fixed before the game. C is the corrupt set and U₀ a set of f members that holds it. Shares are over D, and in each
worker set the shares of the honest workers sum to the hidden vector s plus a known value. The honest states, each a party
with the label of its class, are St. The streams that a corrupt party holds are those of κ. -/
structure Setting (L : Labels ρ) where
  (C : Finset P) (U₀ : ρ.Sets) (holds : C ⊆ U₀.1)
  (known : Finset P → Vec 5 ℤ) (St : Finset (P × L.Cls)) (honest : ∀ t ∈ St, t.1 ∉ C) (κ : Streams L)
/-- The secrets: the hidden vector, the shares and the first part of the nonce of each state. -/
structure Secrets (L : Labels ρ) where (s : Vec 5 ℤ) (share : Finset P → P → Vec 5 ℤ) (y : P × L.Cls → Vec 5 ℤ)
/-- The calls at honest parties, in any order and number. -/
inductive Call (L : Labels ρ) | openMask (ν : L.Mask) (W₀ : Finset P) (i : P) | respond (x : L.Lab) (i : P) | carry (x : L.Lab) (l : P)
abbrev Call.Value : Call L → Type
  | openMask .. => ρ.Low | respond .. => ρ.High × (P → ρ.Point) × ρ.Point | carry .. => ρ.Point
/-- The adversary is the coordinator with the corrupt parties. It may know all nonces, shares and streams of κ. -/
abbrev Adversary (L : Labels ρ) (α : Type) := Prog (Call L) (fun x => Option x.Value) α
/-- The log holds the responses that left, newest first. -/
abbrev Log (L : Labels ρ) := List (L.Lab × P)
namespace Setting
variable (G : Setting L) (K : Secrets L)
def Shares : Prop := ∀ W, L.workers W → ∑ i ∈ W \ G.C, K.share W i = ρ.D • K.s + G.known W
/-- The streams in use: those of ω under hidden sets and honest pairs, and those of κ elsewhere. -/
def mix (ω : Streams L) : Streams L :=
  let set {β : Type} (a b : ρ.Sets → β) (U : ρ.Sets) := if G.C ⊆ U.1 then a U else b U
  let pair {β : Type} (a b : P → P → β) (i g : P) := if i ∉ G.C ∧ g ∉ G.C then a i g else b i g
  (fun i n => set (ω.piece i n) (G.κ.piece i n), fun ν => set (ω.lasting ν) (G.κ.lasting ν),
    fun ν W => pair (ω.openMask ν W) (G.κ.openMask ν W), fun x => pair (ω.highMask x) (G.κ.highMask x),
    fun x => pair (ω.cover x) (G.κ.cover x))
/-- The tests of a step. A worker responds from a state of its own whose class the label names, and a state responds once.
Open and Carry keep nothing and answer as often as they are asked. No worker carries. -/
def Passes (log : Log L) : Call L → Prop
  | .openMask _ W₀ i => i ∉ G.C ∧ L.workers W₀ ∧ i ∈ W₀
  | .respond x i => L.Ok x ∧ i ∈ L.W x ∧ (i, L.cls x i) ∈ G.St ∧ ∀ x', (x', i) ∈ log → L.cls x' i ≠ L.cls x i
  | .carry x l => l ∉ G.C ∧ L.Ok x ∧ l ∈ L.O x \ L.W x
def next (log : Log L) : Call L → Log L | .respond x i => (x, i) :: log | _ => log
/-- The joint law of the adversary's result and the log, when steps that pass return these values. -/
def play (value : Log L → (x : Call L) → x.Value) (A : Adversary L α) : PMF (α × Log L) :=
  lawWith (fun x log => pure (if G.Passes log x then (some (value log x), next log x) else (none, log))) A []
/-- The honest parties' code on the streams in use. -/
def code (ω : Streams L) (_ : Log L) : (x : Call L) → x.Value
  | .openMask ν W₀ i => (G.mix ω).opened (K.share W₀ i) ν W₀ i
  | .respond x i => (G.mix ω).response (K.y (i, L.cls x i)) (K.share (L.W x) i) x i
  | .carry x l => (G.mix ω).locked x l
/-- The real game after Game 6: the hidden streams are uniform, given that each state's nonce lies on its class. -/
def real (A : Adversary L α) : PMF (α × Log L) :=
  (given (unif (Streams L)) fun ω => ∀ t ∈ G.St, res _ (K.y t) = (G.mix ω).classOf t.1 t.2).bind fun ω => G.play (G.code K ω) A

/-- All honest workers of the label, but perhaps i, have responded on it. -/
def Others (log : Log L) (x : L.Lab) (i : P) : Prop := ∀ g ∈ (L.W x \ G.C).erase i, (x, g) ∈ log
/-- The one value of the secrets that a release shows: ∑ y_i + c s over the honest workers, modulo p₁ p₂. -/
def shown (x : L.Lab) : Vec 5 (ZMod (ρ.p₁ * ρ.p₂)) := res _ (∑ i ∈ L.W x \ G.C, K.y (i, L.cls x i) + scale (L.c x) K.s)
end Setting
/-- The simulator's uniform values: a sum h for each name of a mask, and a value for each message of Open, high part, locked
point, cover and a_U. -/
abbrev Fresh (L : Labels ρ) := (L.Mask → ρ.Low) × (L.Mask → Finset P → P → ρ.Low) × (L.Lab → P → ρ.High) ×
  (L.Lab → P → ρ.Point) × (L.Lab → P → P → ρ.Point) × (L.Lab → ρ.Sets → ρ.Low)
namespace Setting
variable (G : Setting L) (K : Secrets L)
/-- The simulator reads no secret. It gets the value v at a release and at no other step.
(a) Messages of Open are fresh, but for that of the last honest member, which makes the sum h plus known values.
(b) With no release, a high part, a locked point and each cover of an honest pair are fresh.
(d) At a release the a_U of hidden sets are fresh but for their sum, and the last worker's message follows. -/
def simulate (φ : Fresh L) : (x : Call L) → Option (Vec 5 (ZMod (ρ.p₁ * ρ.p₂))) → x.Value :=
  let (h, opening, high, point, cover₀, a₀) := φ
  let κ := G.mix 0
  let cover x l g := if l ∉ G.C ∧ g ∉ G.C then cover₀ x l g else κ.cover x l g
  fun
  | .openMask ν W₀ i, _ => if ∀ g ∈ W₀ \ G.C, g ≤ i then
      h ν + ρ.frac _ (G.known W₀) + ∑ g ∈ W₀ \ G.C, κ.opened 0 ν W₀ g - ∑ g ∈ (W₀ \ G.C).erase i, opening ν W₀ g
    else opening ν W₀ i
  | .carry x l, _ => point x l
  | .respond x i, none => (high x i, fun l => if l ∈ (L.O x).erase i then cover x l i else 0, point x i)
  | .respond x i, some v =>
    let H := L.W x \ G.C
    let total : ρ.Low := (fun ι => ZMod.cast (v ι)) - scale (L.c x) (h (L.mask x)) - ∑ g ∈ H, κ.classOf g (L.cls x g)
    let a U := if U = G.U₀ then total - ∑ U' with G.C ⊆ U'.1 ∧ U' ≠ G.U₀, a₀ x U' else if G.C ⊆ U.1 then a₀ x U else κ.sums x U
    ((fun ι => ZMod.cast (v ι)) + scale (L.c x) (ρ.frac _ (G.known (L.W x))) + ∑ g ∈ H, pairs (κ.highMask x) (L.W x) g
        - ∑ g ∈ H.erase i, high x g,
      fun l => if l ∈ (L.O x).erase i then (if l ∈ G.C then κ.cover x l i else
        point x l - ρ.point a l - ∑ g ∈ ((L.W x).erase l).erase i, cover x l g) else 0,
      ρ.point a i + ∑ g ∈ (L.W x).erase i, cover x i g)
/-- The ideal game hands the simulator the shown value when the last honest worker responds on a label. -/
def ideal (A : Adversary L α) : PMF (α × Log L) := (unif (Fresh L)).bind fun φ => G.play (fun log x => G.simulate φ x
  (match x with | .respond x i => if G.Others log x i then some (G.shown K x) else none | _ => none)) A
end Setting

/-- **Lemma 2 (a), (b) and (d).** Against each adversary, the real game and the ideal game have one law. Part (b) in proofs/packed-responses.md says
more in one way: uniform also given each hidden σ_U, which this adversary is not shown. -/
def Simulated : Prop := ∀ (P : Type) [Fintype P] [LinearOrder P] (ρ : Row P), ρ.Fits → ∀ (L : Labels ρ) (G : Setting L)
  (K : Secrets L), G.Shares K → ∀ (α : Type) (A : Adversary L α), G.real K A = G.ideal K A
end PackedResponses
