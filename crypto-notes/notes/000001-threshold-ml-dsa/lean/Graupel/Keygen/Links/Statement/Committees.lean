import Graupel.Keygen.Links.Statement.Own
/-! # Many committees

Each place has a KEM key and a secret hk of its own, so committees share the public oracles and the fixed strings of the engine
alone. A system is the game of one committee, or two systems side by side. The bound is a sum over named reductions, one for each
committee, and each runs the other committees itself, with their capsules. So the terms for the hash, the PRF and the guesses are paid
once for each committee, where proofs/graupel-keygen.md pays them once. In this model the engine's calls of G name their committee. All else is as
Own lists it, and no witness plays more than one committee. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open Moulin.Engine (Setup Crs nth)
open MoulinUnaided MoulinUnaided.EngineWire
open Program (rest rules)
open Cut (session)
variable {α : Type}

/-! ## Systems -/
/-- The fixed strings, with one escrow matrix for each index, and what a committee reads of them. -/
abbrev Strings := Crs (Program.setup 0 0 ∅ 0) × Matrices
def Strings.draw {Q : Type} {R : Q → Type} : Prog Q R Strings := do pure (← constants, ← sample (each 128 fun _ => matrix))
def Strings.at (x : Strings) (G : Setup) : Crs G := ⟨x.1.a, x.1.ka, x.1.ca, x.1.cb, x.1.cm, x.1.Ae, fun j => nth x.2 (G.point j - 1)⟩
abbrev Open := Prog Public Public.Ans
structure System (α : Type) : Type 1 where
  (Q S : Type) (R : Q → Type) (init : Strings → Open S) (answer : Strings → (x : Q) → S → Open (R x × S)) (last : α → S → Open Prop)
namespace System
variable (S S' : System α)
abbrev Adversary := Strings → Prog (Public ⊕ S.Q) (Two Public.Ans S.R) α
def chance (A : S.Adversary) : ℝ := (Env.random Public.dist).Pr do
  let x ← Strings.draw
  let r ← (A x).serve (fun | .inl z, s => .ask z fun r => .ret (r, s) | .inr y, s => S.answer x y s) (← S.init x)
  S.last r.1 r.2
/-- Two systems side by side. The adversary wins if it wins in one of them. -/
@[reducible] def both : System α where
  Q := S.Q ⊕ S'.Q
  S := S.S × S'.S
  R := Two S.R S'.R
  init x := do pure (← S.init x, ← S'.init x)
  answer x | .inl y, s => (fun r => (r.1, r.2, s.2)) <$> S.answer x y s.1 | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> S'.answer x y s.2
  last a s := do pure ((← S.last a s.1) ∨ (← S'.last a s.2))
variable {S S'} (A : (S.both S').Adversary)
/-- The adversary against one system, which runs the other itself. -/
def left : S.Adversary := fun x => do
  Prod.fst <$> (A x).serve (fun
    | .inl z, s => .ask (.inl z) fun r => .ret (r, s) | .inr (.inl y), s => .ask (.inr y) fun r => .ret (r, s)
    | .inr (.inr y), s => (S'.answer x y s).via fun z => .ask (.inl z) .ret) (← (S'.init x).via fun z => .ask (.inl z) .ret)
def right : S'.Adversary := fun x => do
  Prod.fst <$> (A x).serve (fun
    | .inl z, s => .ask (.inl z) fun r => .ret (r, s) | .inr (.inr y), s => .ask (.inr y) fun r => .ret (r, s)
    | .inr (.inl y), s => (S.answer x y s).via fun z => .ask (.inl z) .ret) (← (S.init x).via fun z => .ask (.inl z) .ret)
/-- A list of systems side by side, and the sum of the chances of the reductions. -/
@[reducible] def all : List (System α) → System α
  | [] => ⟨Empty, Unit, Empty.elim, fun _ => pure (), fun _ x => x.elim, fun _ _ => pure False⟩
  | S :: l => S.both (all l)
def total : (l : List (System α)) → (all l).Adversary → ℝ | [], _ => 0 | S :: l, A => S.chance (left A) + total l (right A)
end System

/-! ## One committee -/
section
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (Q : ℕ) (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) (Φ : Rooted J.late)
abbrev Exchange := Crossed.Asks J.plan κ σ (Written.Sender (OnKem.format J) κ)
abbrev Exchange.Ans : Exchange J (κ := κ) (σ := σ) → Type := Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key
/-- What each side holds and whether the run is lost, the keys and capsules of the KEM, the strings of runs and the keys hk. -/
abbrev Below := ((Crossed.Side J.plan → Option (Crossed.Held κ σ)) × Prop) × ((Fin σ.U → κ.EK × κ.DK) × (Fin σ.n → κ.CT × K₀)) ×
  (J.late.Name × Party → Option Digest) × (Party → Option Digest)
/-- The keys under a program of the network, as Own.reading, Crossed.real and derived lay them. -/
def keying {β : Type} (p : Named.Open (Own.Later J loads F Q) J.engine (Exchange.Ans J (κ := κ) (σ := σ)) β) (u : Below J (κ := κ) (σ := σ)) :
    Open (β × Below J (κ := κ) (σ := σ)) := let keys := u.2.1.1; let cap := u.2.1.2; let F₀ := OnKem.half party G; let Λ := J.late
  let key (s : Λ.Name) (i : Party) (a : Fin 3) (f : Digest → Coins) : Prog ((Public ⊕ Party × (Digest × Digest × Fin 3 ⊕ CoinInput)) ⊕ Λ.Name × Party)
      (Two (Two Public.Ans fun _ => Coins) fun _ => Digest) Coins := .ask (.inr (s, i)) fun st =>
    .ask (.inl (.inr (i, .inl (st, Λ.sid s, a)))) fun y => .ret (f y.2.2.1)
  (fun r => (r.1.1.1, r.1.1.2, u.2.1, r.1.2, r.2)) <$> (((((p.via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret
    | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
    | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
    | .inr (.inl z) => .ask (.inl (.inr z)) .ret
    | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1).serve
      (Crossed.gate (O := Outer J) (RO := Outer.Ans) (Y := Broad) party) u.1).via fun
    | .inl (.inl y) => call y
    | .inl (.inr .keys) => pure fun j => (keys j).1
    | .inl (.inr (.send a)) => pure (cap a).1
    | .inl (.inr (.half j c z)) => pure (F₀ (κ.decaps (keys j).2 c) (.inr (.inl (z, j, c))))
    | .inr ((s, b), p, stored, x) => pure (Crossed.stream J.prf J.flat (‹AddCommGroup Key›.add (F₀ (cap p.slot).2 (.inr (.inr (J.plan.origin s, b, p.both))))
        (F₀ (κ.decaps (keys p.host).2 (p.from !b)) (.inr (.inr (J.plan.origin s, !b, p.both))))) s stored x)).via fun
    | .inl z => .ask (.inl (.inl z)) .ret
    | .inr (.masks s i) => key s i 0 (Λ.own · .masks)
    | .inr (.errors s i h) => key s i 1 fun k => Λ.own (Λ.own k (.errorKey (Λ.digest h))).2.2.1 .errors
    | .inr (.opening s i h x) => key s i 2 (Λ.own · (.opening (Λ.digest h) x))
    | .inr (.coinKey i h x) => .ask (.inl (.inr (i, .inr (.coinKey (Λ.digest h) x)))) .ret).serve
      (keeps fun _ : Λ.Name × Party => unif Digest) u.2.2.1).serve (underKeys Φ.F) u.2.2.2
/-- **The game of Own as a system.** -/
@[reducible] def committee : System (Forgery types) := let K := Own.Later J loads F Q; let G₀ := Program.setup T N C R
  { Q := (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ Exchange J (κ := κ) (σ := σ)
    S := Own.State J loads F Q × Below J (κ := κ) (σ := σ)
    R := Two (Asking (J.face loads F Q) J.engine) (Exchange.Ans J)
    init x := (fun w => (((Program.Fixed.start L (x.at G₀), (J.late.neN.default, []), []), fun _ => none), (fun _ => none, False), w,
      fun _ => none, fun _ => none)) <$> sample drawAll
    answer x y s := (fun r => (r.1.1, r.1.2, r.2)) <$> keying J loads F Q party G Φ (Own.host J loads F Q L n (x.at G₀) y s.1) s.2
    last a s := (fun r => r.1 = true ∧ ¬ r.2.1.2) <$> keying J loads F Q party G Φ ((K.last a s.1.1.2).via fun y => .ask (.inl y) .ret) s.2 }
variable {J loads F Q L n party G Φ}
/-- The adversary of Own. It draws the matrices that the committee does not read, and it calls the public oracles by moves. -/
def seated (A : (committee J loads F Q L n party G Φ).Adversary) : Player J loads F Q (Exchange.Ans J (κ := κ) (σ := σ)) := fun y => do
  let c : Matrices ← sample (each 128 fun _ => matrix); let s := y.2
  (A (⟨s.a, s.ka, s.ca, s.cb, s.cm, s.Ae, nofun⟩, fun k => if h : k.val < N then s.W ⟨k, h⟩ else c k)).via fun
    | .inl z => .ask (.inl (.inl (.base (.inl (.pub z))))) fun r => .ret (r.getD z.dist.support_nonempty.some)
    | .inr y => .ask y .ret
end

/-! ## A list of committees -/
/-- All that fixes the game of one committee. -/
structure Committee : Type 1 where
  (T N : ℕ) (C : Finset Party) (R : ℕ) (J : Joint (Program.setup T N C R)) (loads : Table → Prop) (E : Evaluator) (F : Primitives E) (Q : ℕ)
  (L : Limits) (n : ℕ) (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [add : AddCommGroup Key] [fin : Fintype K₀] [ne : Inhabited K₀]
  (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key) (Φ : Rooted J.late)
namespace Committee
variable (c : Committee)
@[reducible] def system : System (Forgery types) := letI := c.add; committee c.J c.loads c.F c.Q c.L c.n c.party c.G c.Φ
def Ok (ε : ℝ) (m : ℕ) : Prop := Program.Sized c.T c.N c.C ∧ Injective c.party ∧ IdealKeygen.Blind c.E ∧ IdealKeygen.Correct c.E ε ∧ m ≤ c.R
/-- The bound of Own.Holds. -/
def bound (b : Program.Dealerless.Bound) (ε : ℝ) (qH q₂ M m q₁ : ℕ) (A : c.system.Adversary) : ℝ := letI := c.add; letI := c.fin; letI := c.ne
  let B := OnKem.alone c.party c.G (Own.passed (seated A))
  total c.L c.n B m q₁ (summed c.L c.n b ε B qH q₂ M) + Own.keyTerms c.L c.n c.party c.G (seated A) c.Φ M + 512 * m / 2 ^ 256
abbrev all (l : List Committee) := System.all (l.map system)
/-- A mark on the moves of each committee, read on the moves of all. -/
def marks (f : (c : Committee) → c.system.Q → Bool) : (l : List Committee) → (all l).Q → Bool
  | [], x => x.elim | c :: l, x => x.elim (f c) (marks f l)
def later (o : ∀ c : Committee, Call c.J.late c.T c.N c.F ⊕ Names → Bool) (b : Bool) (c : Committee) : c.system.Q → Bool :=
  Sum.elim (Program.wireMark (among' (o c) ∘ .inl) b) fun _ => false
/-- The caps of Bounded, summed over all committees and with the direct calls of the public oracles. -/
structure Capped (l : List Committee) (A : (all l).Adversary) (qH q₂ M m q₁ : ℕ) : Prop where
  oracles : ∀ x, Law.Calls (Sum.elim Sum.isLeft (marks (later (fun _ => isOracle) false) l)) (A x) qH
  vows : ∀ x, Law.Calls (Sum.elim Sum.isRight (marks (later (fun _ => isHash) false) l)) (A x) q₂
  moves : ∀ x, Law.Calls (Sum.elim (fun _ => false) (marks (later (fun _ => isMessage) true) l)) (A x) M
  messages : ∀ x, (A x).Calls (Sum.elim (fun _ => false)
    (marks (fun _ y => y matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) l)) m
  hashes : ∀ x, (A x).Calls (Sum.elim (fun _ => false) (marks (fun _ y => y matches .inl (.inl (.G _)) | .inl (.inr _)) l)) q₁
/-- The sum of f over the reductions, and a property of each. -/
def sum (f : (c : Committee) → c.system.Adversary → ℝ) : (l : List Committee) → (all l).Adversary → ℝ
  | [], _ => 0 | c :: l, A => f c (System.left A) + sum f l (System.right A)
def Each (p : (c : Committee) → c.system.Adversary → Prop) : (l : List Committee) → (all l).Adversary → Prop
  | [], _ => True | c :: l, A => p c (System.left A) ∧ Each p l (System.right A)

/-! ## Claims -/
/-- **One system counts.** -/
def All : Prop := ∀ (α : Type) (l : List (System α)) A, (System.all l).chance A ≤ System.total l A
/-- **The system of a committee is the game of Own.** -/
def Seated : Prop := ∀ (c : Committee) A, c.N ≤ 128 → c.system.chance A = letI := c.add; Own.forgery c.L c.n c.party c.G (seated A) c.Φ
/-- **Calls of the reductions.** A message in another committee costs 8,960 calls of oracles and 128 calls of G at most, and no other move
costs more than the call that it is. So Own.Counts applies. No claim counts the solvers for the KEM, the PRF and the hash here. -/
def Caps : Prop := ∀ l A qH q₂ M m q₁, Capped l A qH q₂ M m q₁ → (∀ c ∈ l, m ≤ c.R) →
  Each (fun c B => letI := c.add; Bounded (seated B) (qH + 8960 * M) (q₂ + 128 * M) M m q₁) l A
/-- The claim for a bound b over ideal channels. -/
def Holds (b : Program.Dealerless.Bound) : Prop := ∀ l A qH q₂ M m q₁ (ε : ℝ), Capped l A qH q₂ M m q₁ → 0 ≤ ε → (∀ c ∈ l, c.Ok ε m) →
  (all l).chance A ≤ sum (fun c => c.bound b ε (qH + 8960 * M) (q₂ + 128 * M) M m q₁) l A
/-- **Theorem 1 for many committees, in a coarser form.** -/
def Secure : Prop := Holds Program.Dealerless.plain
/-- The same with the terms of Dealerless.FromStandard. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ Graupel.keyTerms, Holds (Program.Dealerless.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Program.Dealerless.replaced x (advStock passes pre S))
end Committee
end Graupel.Keygen.Links
