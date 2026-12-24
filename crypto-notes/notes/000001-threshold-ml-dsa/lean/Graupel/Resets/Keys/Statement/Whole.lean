import Graupel.Resets.Keys.Statement.Claim
/-! # Graupel under copies, after influenced keys: shares that the adversary names whole

In the game of Game a change adds a vector to each dealt share. Key generation gives another form: party i holds a named
value plus the multiple away i of the opening key, and no other coefficient stays hidden. The game here reads both forms,
as Tamper.Game and IdealKeygen.Game do. All else is as in Game.

The layer narrow takes an adversary of this game to an adversary of Game at the threshold #C + 1, with the same chance and
no more moves. There the dealt shares lie on a polynomial of degree #C, which the key and the corrupt shares fix. For a
change in the second form the layer takes off the part that the corrupt shares give. For a change in the first form it
adds a polynomial of degree below T that is 0 at 0 and at the corrupt parties. It refuses a start on fewer than T signers
by itself. So the bounds of Claim hold for both forms, with their premises and limits, and their terms are those of the
solvers at this threshold, run on the adversary that narrow gives. The claims of Costs range over all thresholds and
adversaries, so their counts and names hold for these solvers too. No claim puts standard problems into the bounds here.
The second claim is still not Lemma 0 of proofs/graupel-keygen.md, for the other reasons that Claim gives.

The work of narrow is not counted. It draws T - 1 ring elements and evaluates their polynomial at each party. For each
change that the adversary names, it hashes the changed table and takes #C products for each share, about 2 ^ 29 products
modulo Q at most (computed). Only the first change after the choice is read below. -/
noncomputable section
namespace Graupel.Resets.After.Whole
open Classical Finset Function Common
open Common (Game Layer Nothing)
open Graupel.Tamper.Release (Answered Opens Clear)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-- The vectors that take the dealt shares to the shares that d names, in the form that d chooses. -/
def resolve (d : Change) (s : Play E) : Change := let x (i : Party) := (s.world.dealt i).secrets.share
  { d with shares := fun i => d.share C (ringElement s.κ.ok) i (x i) - x i }
/-- The game of Game, which reads a change in both forms. -/
def game (signed : Rule E) : Game (Given E) (Reply S) (Bytes × Sig) :=
  let answer := answering S F T N C call fun p x (u : Unit) => (·, u) <$> primitives F p.keys x
  .on Oracle.dist ((fun y => (y.1, y.2, ())) <$> opening F T N C call)
    (fun | .inl (.inr d), g => answer (.inl (.inr (resolve C d g.1))) g | x, g => answer x g) fun f g => verdict C call signed f g.1
/-- The chance that A forges under the rule. -/
def forge (signed : Rule E) (A : Adversary S E) : ℝ := (game S F T N C signed).chance A

/-- The value at the point of party i of the polynomial of degree #C that is 0 at 0 and v j at each party j of C. -/
def joining (v : Party → RQ) (i : Party) : RQ := let x (k : Party) : ZQ := (k.val + 1 : ℕ)
  ∑ j ∈ C, (x i * Ring.inverse (x j) * ∏ k ∈ C.erase j, (x i - x k) * Ring.inverse (x j - x k)) • v j
/-- One move of the game below. -/
def pass (x : Call S) : Prog (Call S ⊕ Empty) (Two (Reply S) Nothing) (Reply S x) := call (Sum.inl x)
/-- **To the threshold #C + 1.** The layer keeps the table, the corrupt shares and a random polynomial u with u 0 = 0. -/
def narrow : Layer (Given E) (Reply S) (Bytes × Sig) (Given E) (Reply S) (Bytes × Sig) where
  σ := Table × (Party → RQ) × (Party → RQ)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := (fun (b : Fin (T - 1) → RQ) => ((y.1, fun i => (y.2 i).map fun s => { s with secrets := { s.secrets with T := T } }),
    y.1, fun i => (y.2 i).elim 0 (·.secrets.share), fun i => ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • b k)) <$> sample (unif _)
  host
    | .inl (.inl (.start x)), s => if T ≤ #x.task.signers then (·, s) <$> pass S (.inl (.inl (.start x))) else pure (.refused, s)
    | .inl (.inr d), s => (·, s) <$> pass S (.inl (.inr { d with
        handle := some (handle F T N d (d.table s.1))
        shares := fun i => d.shares i + if d.whole then - joining C s.2.1 i else s.2.2 i - joining C s.2.2 i }))
    | .inr c, s => (fun (r : Option Bodies) => (r, r.elim s.1 (fill · s.1), s.2)) <$> pass S (.inr c)
    | x, s => (·, s) <$> pass S x
  last f _ := pure f

/-- The layer keeps the chance at the five counts, and it makes no more moves. -/
def Narrowed : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C (A : Adversary S E), #C < T →
  (∀ r ∈ [opened F C, answered F C, passed F C Answered, passed F C Opens, passed F C Clear],
    forge S F T N C r A = After.forge S F (#C + 1) N C r ((narrow S F T N C).run A)) ∧
  ∀ qH M, Bounded A qH M → Bounded ((narrow S F T N C).run A) qH M
/-- An adversary that names each change in the first form has the chance that it has in Game. -/
def Same : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C r (A : Adversary S E),
  (∀ y, Law.Calls (fun | .inl (.inr d) => d.whole | _ => false) (A y) 0) → forge S F T N C r A = After.forge S F T N C r A
variable {S} (D : Drift S) (table : Bool → Caller S → ℝ)
/-- The five counts, under the premise Correct on the evaluator. -/
def Bounds (Correct : Evaluator → ℝ → Prop) : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary S E) ε qH M,
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → Correct E ε → Bounded A qH M →
  let limit (rel : Bool) (ε : ℝ) := limit F (#C + 1) N C ((narrow S F T N C).run A) D table rel ε qH M
  forge S F T N C (opened F C) A ≤ limit false ε ∧ forge S F T N C (answered F C) A ≤ limit true ε ∧
  forge S F T N C (passed F C Answered) A ≤ limit true ε ∧ forge S F T N C (passed F C Opens) A ≤ limit true ε ∧
  forge S F T N C (passed F C Clear) A ≤ limit true (2 * ε)
/-- The bounds after a dealer whose output is altered, and after the ideal key generation. -/
def Altered : Prop := Bounds Adaptive.After.dealt Adaptive.After.Dealt.table Tamper.Correct
def AfterIdeal : Prop := Bounds Adaptive.After.drawn Adaptive.After.Ideal.table IdealKeygen.Correct
end Graupel.Resets.After.Whole
