import Refine.Graupel.Statement.Release
import Graupel.KeySeed.Statement
/-! # The crate's calls on keys that the model's dealer did not make

The tie at a true release holds from each start at which all parties rest on one table, with any shares and any keys of
pairs, with one mark and one report, and with the handle that is a fixed function of the published table, T and N. Handles
from a key generation or a resharing, mixed marks and restarts are not covered. Both games read the record under all named
shares, so off a true sharing it counts no true release. The model's game from such a start has a bound for two dealers
alone: that of Statement/Release, and the dealer that expands ρ and the signing key from seeds, as in
Graupel/KeySeed/Statement, for each number n of seeds. Its floor is 2 ^ (-125.4) in the setting of that file (computed), with all advantages at zero.

The two oracles for the expansion are apart from H, while the crate's dealer reads SHAKE256, which also stands for H. No
claim takes this step: qS must be read as the calls of SHAKE256 on 34 and on 66 bytes. The crate's dealer is not translated. It
takes all its draws from one seed of 64 bytes, the seeds of 32 bytes among them, and here these draws are ideal. No control
shows that the term in qS is needed in this game. The limits of Statement/Release and of Graupel/KeySeed/Statement apply. -/
noncomputable section
namespace Refine.Graupel
open Classical Common Common.Threshold _root_.Graupel Finset Function MeasureTheory
open _root_.Graupel.KeySeed (Expand expand keyFrom atRelease unseeded loss)
namespace Deployment
variable (D : Deployment)
/-- The parties at rest on the table t, with the shares x and the keys k. -/
def resting (t : Table) (x : Party → RQ) (k : Party → Party → Key) : Table × (Party → State D.E) :=
  (t, fun i => ⟨⟨i, D.T, D.N, t, D.F.hash (.sharing t.toPublished D.T D.N), x i, k i⟩, fun _ => .idle, fun _ => none⟩)
/-- The game of forgeReleasedAt from the start d on. -/
def fromStart (C : Finset Party) (A : D.Attacker) (O : Table') (d : Table × (Party → State D.E)) : Prog Oracle Oracle.Ans Prop := do
  let f := D.step (D.X O); let r ← D.recorded f C A d
  (D.modelWith f).forged 4 (fun w x => ∀ y z, (D.modelWith f).New w (D.Released f d.2 r.2.2 w y z) true 4 x) r.1 r.2.1
/-- An adversary that also calls the oracles of the expansion. -/
abbrev Searcher := Table × (Party → Option D.Machine) → Prog (D.Moves ⊕ Expand) (Two Move.Reply Expand.Ans) (Forgery types)
/-- The chance of a forgery with at most n seeds, at a table W of all oracles. The adversary wins if no seed passes. -/
def forgeSeeded (n : ℕ) (C : Finset Party) (A : D.Searcher) (W : (z : Oracle ⊕ Expand) → Two Oracle.Ans Expand.Ans z) : ℝ :=
  let O : Table' := fun z => W (.inl z)
  (Env.fixed O).Pr do
    let k ← (firstSome expand n).via fun z => pure (W (.inr z))
    k.elim (pure True) fun k => do
      let κ ← keyFrom k.1 k.2; let a ← sample (unif (Fin (D.T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
      D.fromStart C (fun v => (A v).via fun | .inl x => call x | .inr z => pure (W (.inr z))) O (D.resting κ.table
        (fun i => ringElement κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k) fun i j => K (min i j, max i j))
/-- The relay of Statement/Game, which passes the calls on seeds on. -/
def relaySearcher (A : D.Searcher) : KeySeed.Searcher (Move.Reply (S := scheme D.F D.T D.N)) (Table × (Party → Option (State D.E)))
    (Forgery types) := fun v => Prod.fst <$> (A (v.1, fun i => (v.2 i).map fun s => D.machine s.secrets)).serve
  (fun | .inl x, w => (D.host x w).via fun y => call (Sum.inl y) | .inr z, w => (·, w) <$> call (Sum.inr z))
  ⟨fun i => (v.2 i).isSome, [], fun _ _ => .idle, fun _ _ => none, D.file v.1⟩
end Deployment
instance (z : Oracle ⊕ Expand) : MeasurableSpace (Two Oracle.Ans Expand.Ans z) := ⊤
/-- Each entry of both families is drawn from its distribution, apart from all others. -/
def bothTables : Measure ((z : Oracle ⊕ Expand) → Two Oracle.Ans Expand.Ans z) :=
  Measure.infinitePi fun z => (laws Oracle.dist Expand.dist z).toMeasure
/-- From each such start whose matrix is that of ρ, the adversary forges on the crate's calls at most as often as the
relayed one in the model's game. -/
def AnyStart : Prop := ∀ (D : Deployment) C A O t x k, t.A = O (.expandA t.ρ) → let d := D.resting t x k
  (Env.fixed O).Pr (D.fromStart C A O d) ≤ (Env.fixed O).Pr ((D.relay A (t, fun i => if i ∈ C then some (d.2 i) else none)).serve
    (Release.answer D.F D.T D.N) (⟨⟨t, C.toList.map .corrupt⟩, d.2, ()⟩, []) >>= fun r => Release.goal D.F D.T D.N r.2.2 r.1 r.2.1)
/-- The same for each set-up program, which may hand the adversary a view, with the mean over tables. -/
def AnySetup : Prop := ∀ (D : Deployment) (C : Finset Party) (V : Type) (A : V → D.Attacker)
  (S : Prog Oracle Oracle.Ans (V × Table × (Party → RQ) × (Party → Party → Key))),
  (∀ O, ∀ s ∈ (Common.fixed O S).support, s.2.1.A = O (.expandA s.2.1.ρ)) →
  let model := S >>= fun s => let d := D.resting s.2.1 s.2.2.1 s.2.2.2
    (D.relay (A s.1) (d.1, fun i => if i ∈ C then some (d.2 i) else none)).serve
      (Release.answer D.F D.T D.N) (⟨⟨d.1, C.toList.map .corrupt⟩, d.2, ()⟩, []) >>= fun r => Release.goal D.F D.T D.N r.2.2 r.1 r.2.1
  let g (O : Table') := (Env.fixed O).Pr model
  (∀ O, (Env.fixed O).Pr (S >>= fun s => D.fromStart C (A s.1) O (D.resting s.2.1 s.2.2.1 s.2.2.2)) ≤ g O) ∧ Measurable g ∧
    ∫ O, g O ∂tables = (Env.random Oracle.dist).Pr model
/-- The seeded game on the crate's calls is carried to the model's game, and the relayed adversary keeps the caps. -/
def CarriedSeeded : Prop := ∀ (D : Deployment) (C : Finset Party) (A : D.Searcher) (qH qS M n : ℕ),
  (∀ v, (A v).Calls (Sum.elim Move.isOracle fun _ => false) qH ∧ (A v).Calls (Sum.elim (!Move.isOracle ·) fun _ => false) M ∧
    (A v).Calls Sum.isRight qS) → let B := unseeded (D.relaySearcher A)
  Bounded D.F D.T D.N B qH M ∧ ∃ g, Integrable g bothTables ∧ (∀ W, D.forgeSeeded n C A W ≤ g W) ∧
    ∫ W, g W ∂bothTables ≤ Release.forge D.F D.T D.N C B + loss qS n
/-- The bound of Graupel.KeySeed.unforgeable on ciphertexts, on the crate's calls. qS counts the calls on seeds. -/
def SeededAtRelease : Prop := ∀ (D : Deployment) (C : Finset Party) (ε : ℝ) (A : D.Searcher) (qH qS M n : ℕ), #C < D.T → 0 ≤ ε →
  D.E.Correct ε → (∀ v, (A v).Calls (Sum.elim Move.isOracle fun _ => false) qH ∧ (A v).Calls (Sum.elim (!Move.isOracle ·) fun _ => false) M ∧
    (A v).Calls Sum.isRight qS) → let B := unseeded (D.relaySearcher A)
  ∃ g, Integrable g bothTables ∧ (∀ W, D.forgeSeeded n C A W ≤ g W) ∧ ∫ W, g W ∂bothTables ≤
    bound (calls qH M) ε (Release.advPrf D.F D.T D.N C B + advCollision D.F D.T D.N C B) (Release.machinery D.F D.T D.N C B)
      (2 ^ (1.21 : ℝ) * Release.advForgery D.F D.T D.N C B) + loss qS n
/-- The seeded bound with the two terms replaced. -/
def SeededWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ (D : Deployment) (C : Finset Party) (ε : ℝ) (A : D.Searcher) (qH qS M n : ℕ), #C < D.T → 0 ≤ ε →
  D.E.Correct ε → (∀ v, (A v).Calls (Sum.elim Move.isOracle fun _ => false) qH ∧ (A v).Calls (Sum.elim (!Move.isOracle ·) fun _ => false) M ∧
    (A v).Calls Sum.isRight qS) → let B := unseeded (D.relaySearcher A)
  ∃ g, Integrable g bothTables ∧ (∀ W, D.forgeSeeded n C A W ≤ g W) ∧ ∫ W, g W ∂bothTables ≤
    bound (calls qH M) ε (Release.advPrf D.F D.T D.N C B + advCollision D.F D.T D.N C B)
      (Release.advOpening D.F D.T D.N C B + Release.advCircular D.F D.T D.N C B + x ((Release.Solver.generator D.F D.T D.N C).run B ()) +
        Release.advLock D.F D.T D.N C B) (2 ^ (1.21 : ℝ) * y ((Release.Solver.forger D.F D.T D.N C).run B)) + loss qS n
/-- The classical forms of Graupel.release_from_standard, with seeds. -/
def SeededFromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, SeededWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → SeededWith x (_root_.Graupel.advStock passes pre S)
/-- fromStart is the game of Statement/Release after the dealer, and the seeded game can be won. -/
def StartTied : Prop := ∀ D : Deployment, (∀ C A O, D.forgeReleasedAt C A O = (Env.fixed O).Pr (deal D.F D.T D.N >>= D.fromStart C A O)) ∧
  ∃ A : D.Searcher, (∀ v, (A v).Calls (fun _ => true) 4 ∧ (A v).Calls Sum.isRight 0) ∧
    ∀ n W, (∀ d, W (.inr (.key d)) ∈ Stock.key.support) → D.forgeSeeded n ∅ A W = 1
end Refine.Graupel
