import Graupel.Keygen.Links.Statement.Joined
import Graupel.Keygen.Program.Statement.Dealerless
import MoulinUnaided.Statement.Written
/-! # Graupel with no dealer, on real messages in all rounds

Theorem 1 of proofs/graupel-keygen.md for one committee, in a coarser form, on the game of Joined. The adversary is classical and
corrupts fewer than T parties before the game. A message counts as signed once all honest signers have answered one attempt on
the same pad inputs. Own removes the hand-over of rows, and Committees takes many committees.

*Keys.* OnKeys gives each honest pair a uniform key for each session. OnKem makes it as round 1 does: each party encapsulates to
the KEM key of its peer, decapsulates what the coordinator hands it, and adds the PRF under both secrets on the two numbers and both
capsules as it saw them. The hash of the committee enters this input and the name of the session by the number that the task cites,
which is free at L = ⟨0, 0⟩ and which the coordinator names once it has seen the KEM keys. The coordinator may hand on, change, forge or cross capsules. The caps and premises are those of
MoulinUnaided.Statement.Crossed: capsules are laid out by host before the game, a run is lost if a party reads before it has a key, and the
KEM calls no oracle and has no input checks. The coordinator starts an exchange at any time before the first read, and it names
the key that an honest party uses with a corrupt one.
*Ideal or left out:* nonces, the coins of rounds 0 to 22 and of the KEM, the fixed strings (so the one write of Game 2 is missing), pads
on early openings and the ranges of C3, as Program.Statement.Fixed lists them. The three keys of a run's coins and hk are uniform
here, and Own derives the three. KEM keys are authentic. The engine's calls of G and those of rounds 30 and 31 are two random oracles.
The hash and G are read on encodings that are one to one on all inputs of the model, which has fields with no bytes in the specification.
*Terms.* The engine's terms count the n runs of all honest parties and stand outside the sum over the Q sessions, where proofs/graupel-keygen.md guesses
one run of the least honest party. They are about h times those of that file if each of h honest parties starts as few runs as the
least one, and at 2 ^ 64 runs they pass 2 ^ (-67). There are 8,192 trapdoor terms, where that file has 4,096. The later guesses and the
term for the PRF of signing stand inside the sum, where that file pays them once. There is one term for IND-CCA for each
capsule that is laid out, used or not, and Prices ties the first term for the PRF to G.
*Figures* (computed). With one session and no restart, all advantages 0, ε = 2 ^ (-131), 2 ^ 100 calls of each kind and 2 ^ 64 messages, and
without the faults of the KEM, the bound is near 2 ^ (-128.8) at h = 1, 2 ^ (-125.8) at 25 and 2 ^ (-123.6) at 128, where proofs/graupel-keygen.md has
2 ^ (-128.8). At 2 ^ 128 calls it is near 2 ^ (-125.3) at h = 1. A call for one part counts as one in q₁, so a block of cSHAKE256 counts as
544, and at 2 ^ 180 blocks the early guesses cost 2 ^ (-131.2), where that file has 2 ^ (-146).
*Content.* A key serves one session, so runs may be grouped after they start at no cost. The claims have content for L.first = 0, a
host for each honest party and enough slots, and L = ⟨0, 0⟩ is the specification's case. Each solver runs the whole game, so the terms
have content only if loads, the evaluator, the PRFs and the hashes are feasible programs. No claim counts work.
Witness/JoinedSpec plays both games to a store along one path, with honest parties alone and no test on loading. -/
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Common.Channels Whole
open Moulin.Engine (soundnessError)
open MoulinUnaided MoulinUnaided.EngineWire
open MoulinUnaided.Engine.Shared (trapdoorTerms hidingTerms simulator)
open Program (rest rules everyChance draw Sized wireMark)
open Program.Dealerless (Bound)
open Cut (session)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator}
  {F : Primitives E} {Q : ℕ} (L : Limits) (n : ℕ) {X K₀ : Type} {RX : X → Type}
instance : Inhabited Broad := ⟨0⟩

/-! ## From cut sides to the ideal engine -/
/-- Programs that cut sides of sessions. -/
abbrev Cutting (J : Joint (Program.setup T N C R)) (loads) (F : Primitives E) (Q) := Player J loads F Q fun _ : Crossed.Side J.plan => Unit
/-- Passes each cut on. In the order to begin, it names the key of a pair by the party if its side is cut, and else by none. -/
def relabel : (x : (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ Crossed.Side J.plan) → (Crossed.Side J.plan → Prop) →
    Prog ((Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ Cut.Sides (Program.setup T N C R))
      (Two (Asking (J.face loads F Q) J.engine) fun _ => Unit) (Two (Asking (J.face loads F Q) J.engine) (fun _ => Unit) x × (Crossed.Side J.plan → Prop))
  | .inr s, c => .ask (.inr fun i h => (h, decide (i = h.2.2)) = s) fun _ => .ret ((), fun t => c t ∨ t = s)
  | .inl (.inl (.base (.inl (.within s (.inr (.inr (.inr (i, .begin name past _ keys)))))))), c =>
      .ask (.inl (.inl (ordered J loads F Q s i (.begin name past (fun j =>
        if ∃ h ∈ pairIn (G := Program.setup T N C R) name i j, c (h, decide (j < i)) then some i else none) keys)))) fun r => .ret (r, c)
  | .inl x, c => .ask (.inl x) fun r => .ret (r, c)
/-- The adversary in the engine's network, for a program B that has the layer of Joined inside. -/
def compiled (B : Cutting J loads F Q) := Program.Fixed.compileParts L
  (Cut.guarded J.wider fun y => Prod.fst <$> (B y).serve relabel fun _ => False)
/-- The adversary over the ideal engine. -/
def lowered (B : Cutting J loads F Q) : (many J.late T N C loads F Q).Adversary := Program.translate _ T N C R
  ((simulator (F := J.face loads F Q) (naming L (Program.setup T N C R)) (rules T N C R n)).run (compiled L B))
/-- The engine's terms around the chance x over the ideal engine, and the guesses in rounds 0 to 22 for m messages and q calls of G. -/
def total (B : Cutting J loads F Q) (m q : ℕ) (x : ℝ) : ℝ :=
  let ν := naming L (Program.setup T N C R); let ρ := rules T N C R n; let P := (draw (many J.late T N C loads F Q) T N C R).after Program.layout
  trapdoorTerms ν ρ P (compiled L B) + soundnessError n + Moulin.Engine.factor n * (hidingTerms ν ρ P (compiled L B) + x) +
    EngineWire.guesses J.engine m q + 256 * m / 2 ^ 256
/-- The sum over the guesses of the session, for a bound b over ideal channels. -/
def summed (b : Bound) (ε : ℝ) (B : Cutting J loads F Q) (qH q M : ℕ) : ℝ := ∑ g ∈ range Q,
  (b T N C loads F ε (simulate T N C F (atRun g (lowered L n B))) (qH + 8963 * M) M + guesses (q + 128 * M) M)

/-! ## The hash -/
variable (J) in
/-- The inputs of the hash that serve an input of a stream. -/
def Hashes (y : Hashed (Program.setup T N C R)) : J.Plain → Prop
  | .inl (.inl x) => ∃ z, y = Joint.early z ∧ J.engine.Hashes z x
  | .inl (.inr (i, j, d)) => ∃ z, y = Joint.early z ∧ J.engine.Hashes z (.inl (.one, i, j, d, []))
  | .inr x => ∃ h, Reads h (.inl (default, x)) ∧ ∃ l ∈ h.2.tails, y = J.later (lastInput J.late.hash h.1 l)
/-- The chance that a solver finds a collision. It runs p on a random function and looks among the hashes of two inputs that clash. -/
def collisions (p : Prog (Outer J ⊕ Option Bool × J.Plain) (Two Outer.Ans fun _ => Broad) Prop) : ℝ :=
  Common.collision (.random Outer.dist) (fun y => pure (J.hash y)) <|
    (fun x => if h : ∃ y : _ × _, Hashes J y.1 x.1 ∧ Hashes J y.2 x.2 ∧ y.1 ≠ y.2 ∧ J.hash y.1 = J.hash y.2 then h.choose
      else (.inr closingReply, .inr closingReply)) <$> Crossed.toClash (π := J.plan) J.flat p (.inr (0, 0, .stored J.late.neN.default))

/-! ## Counts -/
/-- The adversary makes qH calls of oracles and streams, q₂ calls of G in rounds 30 and 31 and M moves in rounds 23 to 32, in signing or
for a pass, and it hands m ≤ R messages to parties and makes q₁ calls of G in rounds 0 to 22, as Asks counts them. -/
structure Bounded (A : Player J loads F Q RX) (qH q₂ M m q₁ : ℕ) : Prop where
  oracles : ∀ y, Law.Calls (Sum.elim (wireMark (among' isOracle ∘ .inl) false) fun _ => false) (A y) qH
  vows : ∀ y, Law.Calls (Sum.elim (wireMark (among' isHash ∘ .inl) false) fun _ => false) (A y) q₂
  moves : ∀ y, Law.Calls (Sum.elim (wireMark (among' isMessage ∘ .inl) true) fun _ => false) (A y) M
  messages : ∀ y, (A y).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m
  hashes : ∀ y, (A y).Calls (· matches .inl (.inl (.G _)) | .inl (.inr _)) q₁
  tosses : m ≤ R

/-! ## Uniform keys -/
namespace OnKeys
variable (A : Player J loads F Q (Empty.elim : Empty → Type))
/-- The game with each stream under the key of its session. This is the solver against the PRF. -/
def toPrf : Prog (Outer J ⊕ J.plan.S × Flat (Program.setup T N C R)) (Two Outer.Ans fun _ => Broad) Prop := (reading L n A).via fun
  | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr z) => z.elim
  | .inr y => (J.plan.root y.2).elim (pure default) fun k => .ask (.inr (k.1, J.flat y.2)) .ret
def real : Prog (Outer J) Outer.Ans Prop := Prod.fst <$> (toPrf L n A).serve (underKeys fun k x => (J.prf k (.inl x)).1) fun _ => none
/-- **The chance of a forgery on real messages**, under uniform keys. -/
def forgery : ℝ := (Env.random Public.dist).Pr (owned (real L n A))
def alone : Cutting J loads F Q := fun y => (kept A y).via fun | .inl x => .ask (.inl x) .ret | .inr z => z.elim
def keyTerms : ℝ := coinTerms (asReader (real L n A)) (.random Public.dist) +
  prfMany (.random Outer.dist) (fun k x => (J.prf k (.inl x)).1) (toPrf L n A) + collisions ((reading L n A).via fun
    | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr z) => z.elim | .inr y => .ask (.inr (none, y.2)) .ret)
end OnKeys

/-! ## Keys from the KEM -/
namespace OnKem
variable (J) in
/-- The context of a key in the shape of the specification: the number that the task cites, sender, receiver and both capsules. -/
@[reducible] def format : Written.Format J.plan := ⟨ℕ, ℕ, id, Prod.fst, fun _ i => i.val + 1, (· ∈ (Program.setup T N C R).C), 0⟩
variable {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (format J) κ → Key) (A : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (format J) κ) Key))
abbrev half := Written.onInput (format J) party G
def real : Prog (Outer J) Outer.Ans Prop := Crossed.real party (half party G) J.prf J.flat (reading L n A)
/-- **The chance of a forgery on real messages**, under keys from the KEM. -/
def forgery : ℝ := (Env.random Public.dist).Pr (owned (real L n party G A))
/-- Runs the ideal exchange, and cuts a side that gets its key after its peer on other capsules. -/
def alone : Cutting J loads F Q := fun y => KeyChain.sided (O := Move (J.face loads F Q) J.engine ⊕ Small J.engine) (half party G) <|
  (Prod.fst <$> ((kept A y).via fun
    | .inl x => .ask (.inl (.inl x)) .ret | .inr z => .ask (.inl (.inr z)) .ret).serve (Crossed.judge (Y := Unit) party) fun _ => none).via fun
    | .inl z => .ask (.inl z) .ret | .inr (.inl s) => .ask (.inr s) .ret | .inr (.inr _) => pure ()
def keyTerms : ℝ := coinTerms (asReader (real L n party G A)) (.random Public.dist) + Crossed.faults κ σ +
  Crossed.terms party (half party G) J.prf J.flat (reading L n A) (.random Outer.dist) +
  collisions (Crossed.apart (Crossed.judged party (half party G) (reading L n A)))
end OnKem

/-! ## Claims -/
/-- What a claim says of the chance of a forgery, the terms of the keys and the program that is left. -/
abbrev Both (p : ∀ T N C R (J : Joint (Program.setup T N C R)) loads (E : Evaluator) (F : Primitives E) Q (_ : Limits) (_ : ℕ),
    (forgery keyTerms : ℝ) → Cutting J loads F Q → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ T N C R J loads E F Q L n qH q₂ M m q₁, Sized T N C →
    (∀ A, Bounded A qH q₂ M m q₁ → p T N C R J loads E F Q L n (OnKeys.forgery L n A) (OnKeys.keyTerms L n A) (OnKeys.alone A) qH q₂ M m q₁) ∧
    ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) G A,
      Injective party → Bounded A qH q₂ M m q₁ → p T N C R J loads E F Q L n (OnKem.forgery (κ := κ) L n party G A)
        (OnKem.keyTerms L n party G A) (OnKem.alone party G A) qH q₂ M m q₁
/-- **Games 1 and 3, with the trapdoors of Game 2**: from real messages to many sessions over the ideal engine, on a random function. -/
def ToEngine : Prop := Both fun T N C _ J loads _ F Q L n forgery keyTerms B _ _ _ m q₁ =>
  forgery ≤ total L n B m q₁ (everyChance (many J.late T N C loads F Q) N C (lowered L n B)) + keyTerms
/-- **Calls of the adversaries over ideal channels**, so that Whole.Costs and Whole.Solvers count the calls of their solvers. -/
def Counts : Prop := Both fun T N C _ _ loads _ F _ L n _ _ B qH _ M _ _ => ∀ g,
  Whole.Counted T N C loads F (simulate T N C F (atRun g (lowered L n B))) (qH + 8963 * M) M
/-- The claim for a bound b over ideal channels. -/
def Holds (b : Bound) : Prop := Both fun _ _ _ _ _ _ E _ _ L n forgery keyTerms B qH q₂ M m q₁ => ∀ ε : ℝ, 0 ≤ ε → IdealKeygen.Blind E →
  IdealKeygen.Correct E ε → forgery ≤ total L n B m q₁ (summed L n b ε B qH q₂ M) + keyTerms
/-- **Theorem 1 for one committee, in a coarser form**, down to the problems of the signing claim. -/
def Secure : Prop := Holds Program.Dealerless.plain
/-- The same with the terms of Dealerless.FromStandard. -/
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ Graupel.keyTerms, Holds (Program.Dealerless.replaced x y)) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → Holds (Program.Dealerless.replaced x (advStock passes pre S))
end Graupel.Keygen.Links
