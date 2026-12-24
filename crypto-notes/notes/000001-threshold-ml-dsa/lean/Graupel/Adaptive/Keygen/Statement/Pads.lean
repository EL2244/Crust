import Graupel.Adaptive.Keygen.Statement.Claim
/-! # Key generation under adaptive corruption: the protocol with its pads

The parties of Game send their shares with no pad. The layer below stands between them and the adversary, and it adds the
pads of the specification. Each pair of parties has one uniform value for each round and view, which one of the two adds and
the other takes off. The adversary may read a value once one of the pair has fallen. All other parts stay as ideal as in Game,
and each bound for Game holds for this game. Such a bound holds for each layer with these counts, so it tests nothing of the
pads. Witness/PadSpec plays this game. As written, the layer draws and keeps 2 ^ 25 values at each reply, up to 2 ^ 89 at 2 ^ 64
moves, and 2 ^ 18 values at each look at a pad (counted by hand). -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Pads
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names View Reply Message Padded checks price)
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count)

/-- The pair, the round and the view that name a pad. -/
abbrev Edge := (Party × Party) × ℕ × View
/-- The calls of Game and of the engine, and a look at a pad. -/
abbrev Call := (Keygen.Call T N F ⊕ Names) ⊕ Edge
abbrev Call.Ans : Call T N F → Type := Two (Tamper.Named (Keygen.Call.Ans T N D F) Names) fun _ => Option Padded
abbrev Adversary := Unit → Prog (Call T N F) (Call.Ans T N D F) (Forgery types)
/-- The layer calls Game and a private random oracle for the pads. -/
abbrev Under := Prog ((Keygen.Call T N F ⊕ Names) ⊕ Edge) (Two (Tamper.Named (Keygen.Call.Ans T N D F) Names) fun _ => Padded)
def game (x : Keygen.Call T N F) : Under T N D F (x.Ans T N D F) := call (Sum.inl (Sum.inl x))
/-- The round and the view of each party, its pad on the check share, the fallen parties, and what is added to the pads of
round 23 and to a party's message in this round. Both additions are 0 in the protocol, and the proof of Theorem B (b) in proofs/adaptive-graupel.md uses them. -/
structure Cover where
  (round : Party → ℕ) (view : Party → View) (check : Party → Moulin.F) (fallen : Finset Party)
  (moved : Party × Party → Padded) (adds : Finset Party → Party → Padded)
variable (k : Cover)
def pad (z : Edge) : Under T N D F Padded := (· + if z.2.1 = 23 then k.moved z.1 else 0) <$> call (Sum.inr z)
/-- The sum of the signed pads of party i. -/
def total (i : Party) (ι : ℕ) (v : View) : Under T N D F Padded := (∑ j, · j) <$> each 128 fun j =>
  if j.val < N ∧ j ≠ i then (fun u => if i < j then u else -u) <$> pad T N D F k ((min i j, max i j), ι, v) else pure 0
/-- The message m of round ι under the pad u. Rounds 24 and 30 have no padded field, and round 31 opens the padded check share. -/
def covered (i : Party) (ι : ℕ) (u : Padded) (m : Message) : Message := { m with
  padded := m.padded + if ι = 24 ∨ ι = 30 then 0 else if ι = 31 then (0, 0, 0, k.check i) else u + if ι = 23 then k.adds k.fallen i else 0 }
/-- The answers, where fell gives the state after a fall. The layer follows each view by its own calls of the oracles. The value
u in the adversary's reply is not read. -/
def answer (fell : Party → Cover → Cover) : (x : Call T N F) → Cover → Under T N D F (x.Ans T N D F × Cover)
  | .inr z, k => if z.1.1 ∈ k.fallen ∨ z.1.2 ∈ k.fallen then (fun u => (some u, k)) <$> pad T N D F k z else pure (none, k)
  | .inl (.inl (.reply i r O _)), k => ((k.view i).take (k.round i) r).elim (pure (none, k)) fun p => do
      let v ← p.via fun | .inl z => game T N D F (.move (.oracle (.inl z))) | .inr z => game T N D F (.stream z)
      let ι := k.round i + 1; let u ← total T N D F k i ι v
      (·.elim (none, k) fun m => (some (covered k i ι u m), { k with
        round := update k.round i ι, view := update k.view i v
        check := if ι = 30 then update k.check i u.2.2.2 else k.check })) <$> game T N D F (.reply i r O u.2.2.2)
  | .inl (.inl (.fall i)), k => (fun y => (y, if y.isSome then fell i k else k)) <$> game T N D F (.fall i)
  | .inl x, k => (·, k) <$> call (Sum.inl x)
def Cover.start (adds : Finset Party → Party → Padded) : Cover := ⟨fun _ => 22, fun _ => .start, 0, ∅, 0, adds⟩
def Cover.fell (i : Party) (k : Cover) : Cover := { k with fallen := insert i k.fallen }
/-- The adversary of Game that the layer makes of A. -/
def padding (A : Adversary T N D F) : Keygen.Adversary T N loads D F c := fun _ =>
  aside (fun _ => unif Padded) (Prod.fst <$> (A ()).serve (answer T N D F Cover.fell) (.start 0))
/-- The chance that A forges against the protocol with its pads. -/
def forge (A : Adversary T N D F) : ℝ := Keygen.forge T N loads D F c (padding T N loads D F c A)
/-- A makes at most qH calls of oracles, streams and pads, and at most M other moves. -/
def isOracle : Call T N F → Bool := Sum.elim (Keygen.isOracle T N F) fun _ => true
def Counted (A : Adversary T N D F) (qH M : ℕ) : Prop :=
  Law.Calls (isOracle T N F) (A ()) qH ∧ Law.Calls (!isOracle T N F ·) (A ()) M
/-- The adversary of Game keeps these counts, so the claims on Game apply with qH + 3 M calls. -/
def Costs : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Adversary T N D F) qH M, Counted T N D F A qH M →
  Keygen.Counted T N loads D F c (padding T N loads D F c A) (qH + 3 * M) M
/-- **Part (a) with pads.** -/
def Unforgeable : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Adversary T N D F) qH M ε, 2 ≤ T → T ≤ N → N ≤ 128 →
  0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Counted T N D F A qH M →
  forge T N loads D F c A ≤ ∑ h : Party with h.val < T, (checks (qH + 9 * M) + price (After.limit F T N
    (forger T N loads D F c h (padding T N loads D F c A)) After.drawn After.Ideal.table c.late ε (qH + 9 * M) (M + 1)))
/-- The bound with x in place of the generator's term and y in place of the chance of the key-only forger. -/
def UnforgeableWith (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) : Prop :=
  ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Adversary T N D F) qH M ε, 2 ≤ T → T ≤ N → N ≤ 128 →
  0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → Counted T N D F A qH M →
  forge T N loads D F c A ≤ ∑ h : Party with h.val < T,
    let B := forger T N loads D F c h (padding T N loads D F c A); let S := After.central F T N B; let n := calls (qH + 9 * M) (M + 1)
    checks (qH + 9 * M) + price (bound n ε (After.advCollision F T N B + n / 2 ^ 256)
      (After.Ideal.table c.late S + x ((After.Solver.generator After.drawn F T N c.late).run B ()) + After.advLock c.late After.drawn S)
      ((if c.late then 2 ^ (1.21 : ℝ) else 1) * y ((After.Solver.forger After.drawn F T N c.late).run B)))
def FromStandard : Prop := ∀ x ∈ generatorTerms, (∀ y ∈ keyTerms, UnforgeableWith x y) ∧
  ∀ passes pre S, 814 ≤ passes → passes ≤ 2 ^ 64 → UnforgeableWith x (advStock passes pre S)
end Graupel.Adaptive.Keygen.Pads
