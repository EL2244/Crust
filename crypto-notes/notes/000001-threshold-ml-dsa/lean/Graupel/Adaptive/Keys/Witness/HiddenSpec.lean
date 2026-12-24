import Graupel.Adaptive.Keys.Statement.Hidden
import Graupel.Adaptive.Keys.Witness.Spec
import Graupel.Adaptive.Whole.Witness.BoundSpec
/-! # Graupel under adaptive corruption, the form with hidden keys: the game can be won

The first two claims tie the game to that of Game for adversaries that run no step and never call the PRF, and show that the
forger with unbounded time wins with no step. The third plays one honest step. It shows that the private table opens at a
corruption, and that a call at the true coin key before it reads another table. Pairs shows the same rule for the key of two
parties, on single calls. Collides tests the abort in both directions and on one input that is hashed twice, after two honest steps. Small shows that the bound has
content. No claim plays an honest run to a signature in this game, and the claims Counts, Releases, Steals, Whole, Served, Readings,
Weaker and Covers of Spec and MoreSpec have no form here. Pairs reads the copy of the smaller party, and no claim runs a step or
calls the PRF after a fall that comes before the change. -/
noncomputable section
namespace Graupel.Adaptive.After.Hidden
open Classical Finset Common Common.Threshold
open Graupel.Adaptive.After.Control (around passes)
open Graupel.Control (breaker)

/-- Marks the steps of parties and the calls of the PRF. -/
def touches {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} : Call S F T N → Bool
  | .inl (.inl (.step ..)) | .inl (.inl (.oracle (.inr _))) => true
  | _ => false
/-- With no such move, the two games give the same chance. -/
def Alike : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N) test new, (∀ y, Law.Calls touches (A y) 0) →
  chance S F T N test new A = After.chance S F T N test new A
/-- After corruptions before and after the change, fewer than T in all and each served, the forger with unbounded time wins
at each count exactly if the keys pass the test on errors. -/
def Won : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (C C' : Finset Party) c d msg, Disjoint C C' → #C + #C' < T →
  let A : Adversary S F T N := around S F T N C c d fun t r => do
    let r' ← Adaptive.Control.falls F T N C'.toList
    (fun f => if (∀ j ∈ C, (r j).isSome) ∧ ∀ j ∈ C', (r' j).isSome then f else { f with sig := Reuse.void }) <$>
      Adaptive.Control.lifted F T N (breaker F T N t.pk msg)
  (∀ moment, forge S F T N moment A = passes S c d) ∧ ∀ test, forgeBy S F T N test A = passes S c d
section
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (c : S.Choice) (d : Change) (j : Party) (t : Task) (fall : Bool)
/-- Makes the choice and the change, asks j for a batch, and then corrupts j if fall holds. -/
def begins : Control.Player S F T N (Option (Control.History E)) := do
  let _ ← call (Sum.inr c); let _ ← call (Sum.inl (Sum.inr d))
  let _ ← call (R := Reply S F T N) (Sum.inl (Sum.inl (Move.step j 0 (.inl (.other (.inl t))))))
  if fall then call (Sum.inl (Sum.inl (Move.corrupt j))) else pure none
/-- An oracle call at the coin key, the string and the context of j gives the opener that j holds. After a corruption these
values stand in the state that was shown. With no corruption the caller is handed them. -/
def recalls (r : Option (Control.History E) × Kept F T N) : Prog Cell Cell.Ans Prop :=
  let h : Control.History E := r.2.play.g.state j
  match h.1.run 0 with
  | .coinCommitted _ string tid o _ => (fun (a : Opener × Kept F T N) => (fall → r.1 = some h) ∧ a.1 = o) <$>
      answer S F T N Tamper.Release.Opens (.inl (.inl (.oracle (.inr (h.1.secrets.keys j, .coins j string .coinOpener ⟨tid, 0, 0⟩))))) r.2
  | _ => pure False
/-- The chance of this event. -/
def again : ℝ := (Env.random (laws PrfInput.dist Query.law)).Pr do
  let y ← (opening F T N).via shared
  let r ← (begins S F T N c d j t fall).serve (answer S F T N Tamper.Release.Opens) ⟨⟨false, false, y.2.1, y.2.2, []⟩, ∅, []⟩
  recalls S F T N j fall r
end
/-- After the corruption the call surely gives the opener. Before it, the call does so with the chance of a guess of 48 bytes. -/
def Opens : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N c d j (t : Task), 2 ≤ T → T ≤ #t.signers → j ∈ t.signers →
  (∀ k ∈ t.signers, k.val < N) → again S F T N c d j t true = 1 ∧ again S F T N c d j t false = 1 / 2 ^ 384
/-- For two parties that were honest at the change, an honest step reads the private table. An oracle call at their key reads
the same cell once one of them has fallen, and the public oracle before. -/
def Pairs : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (g : Config (scheme F T N)) (i j : Party) view l x run k', i < j → i ∉ C → j ∉ C →
  let y : PrfInput := .gate i j view l; let k := (g.state i : Control.History E).1.secrets.keys j
  reads F T N C g (.step j run x) (.inr (k', y)) = call (Sum.inl y) ∧
  (g.log.Corrupt i ∨ g.log.Corrupt j → reads F T N C g (.oracle (.inr (k, y))) (.inr (k, y)) = call (Sum.inl y)) ∧
  (¬ (g.log.Corrupt i ∨ g.log.Corrupt j) → reads F T N C g (.oracle (.inr (k, y))) (.inr (k, y)) = shared (.inr (k, y)))
/-- Makes the choice and the change, asks j for two batches, and then forges with unbounded time. -/
def twice (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (c : S.Choice) (d : Change) (j : Party) (t t' : Task) (msg : Bytes) :
    Adversary S F T N := fun y => do
  let b : Option Bodies ← call (Sum.inr c); let _ ← call (Sum.inl (Sum.inr d))
  let _ ← call (R := Reply S F T N) (Sum.inl (Sum.inl (Move.step j 0 (.inl (.other (.inl t))))))
  let _ ← call (R := Reply S F T N) (Sum.inl (Sum.inl (Move.step j 1 (.inl (.other (.inl t'))))))
  Control.moves S F T N (Adaptive.Control.lifted F T N (breaker F T N (d.table (fill (b.getD 0) y.1)).pk msg))
/-- If the two tasks are one, or the hash parts them, this forger wins exactly if the keys pass the test on errors. If not, it
never wins. So an input that is hashed twice does not lose the game. -/
def Collides : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N c (d : Change) h j (t t' : Task) msg, d.handle = some h → 1 ≤ T →
  (∀ u ∈ [t, t'], T ≤ #u.signers ∧ j ∈ u.signers ∧ ∀ k ∈ u.signers, k.val < N) →
  forge S F T N .opened (twice S F T N c d j t t' msg) =
    if t = t' ∨ F.hash (.task h t') ≠ F.hash (.task h t) then passes S c d else 0
/-- For the thief of Spec each limit is at most the size in Adaptive.Whole.Witness.BoundSpec. -/
def Small : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (C C' : Finset Party) c d msg rel ε qH M, Disjoint C C' → 1 ≤ T → #C + #C' = T →
  limit F T N (Control.thief ideal F T N C C' c d msg) drawn Ideal.table rel ε qH M ≤ Sizes.size qH M ε 0
end Graupel.Adaptive.After.Hidden
