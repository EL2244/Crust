import Graupel.Proof.Top.Plan
import Graupel.Resets.Proof.WidePlan
import Graupel.Resets.Statement.Costs
/-! # Graupel under copies: the upper hops, the counts, and the join -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common Graupel.Proof Graupel.Falls
open Common (Game Sends)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## The game on random functions, with lists that no step reads -/
/-- The inputs of the hash, the calls of the coin's commitment oracle with their commitments, and the coin openers with
the points at which they were read. -/
structure Notes (E : Evaluator) where
  (hashed : List (HashInput E)) (sealed : List ((Digest × Party × Opener) × Digest)) (drawn : List ((Party × Seed × Context) × Opener))
/-- The lists after a call with its answer. -/
def Notes.after (n : Notes E) : (x : Call E) → x.Ans → Notes E
  | .hash y, _ => { n with hashed := y :: n.hashed }
  | .oracle (.coinCommit tid j o), y => { n with sealed := ((tid, j, o), y.1) :: n.sealed }
  | .prf _ (.coins i s .coinOpener x), o => { n with drawn := ((i, s, x), o) :: n.drawn }
  | _, _ => n
/-- An oracle of the game. -/
def ora (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
/-- The answers to a party's calls, with random functions under the keys that no corrupt party holds. -/
def answers (p : Secrets) : (x : Call E) → Prog Cell Cell.Ans x.Ans
  | .oracle z => ora z
  | .hash x => pure (F.hash x)
  | .prf j x => keyed F C (fun c => call (Sum.inr c)) p j x
def noting (p : Secrets) (x : Call E) (n : Notes E) : Prog Cell Cell.Ans (x.Ans × Notes E) :=
  (fun y => (y, n.after x y)) <$> answers F C p x
/-- No commitment to a coin has two openers. -/
def Notes.Binding (n : Notes E) : Prop :=
  ∀ a ∈ n.sealed, ∀ b ∈ n.sealed, a.1.1 = b.1.1 → a.1.2.1 = b.1.2.1 → a.2 = b.2 → a.1.2.2 = b.1.2.2
/-- No two points gave one coin opener. -/
def Notes.Distinct (n : Notes E) : Prop := ∀ a ∈ n.drawn, ∀ b ∈ n.drawn, a.2 = b.2 → a.1 = b.1
/-- The world, the lists, and the messages of all requests to sign. -/
structure Real (E : Evaluator) where (world : World E) (notes : Notes E) (msgs : List Bytes)
def host (x : Move) (s : Real E) : Prog Cell Cell.Ans (x.Reply × Real E) :=
  (fun r => (r.1, ⟨r.2.1, r.2.2, match x with | .feed _ _ (.sign _ _ _ msg) => msg :: s.msgs | _ => s.msgs⟩)) <$>
    hosting C ora (noting F C) x (s.world, s.notes)
/-- The verdict, lost at a collision of the hash, at two openers for one commitment, at one opener from two points, and if
another requested message has the same μ. -/
def last (k : Count) (f : Bytes × Sig) (s : Real E) : Prog Cell Cell.Ans Bool := do
  let ok ← verdict F C ora k f s.world
  let μ (m : Bytes) := digest (fun x => ora (.H x)) s.world.table.pk m
  let own ← μ f.1; let os ← (s.msgs.filter (· ≠ f.1)).mapM μ
  pure (ok && decide (Apart F s.notes.hashed ∧ s.notes.Binding ∧ s.notes.Distinct ∧ own ∉ os))
def checked (k : Count) : Game (Given E) Move.Reply (Bytes × Sig) :=
  .on Cell.dist ((fun y => (y.1, (⟨y.2, ⟨[], [], []⟩, []⟩ : Real E))) <$> opening F T N C ora) (host F C) (last F C k)

/-! ## The hops -/
/-- One statement for all committees and bounded adversaries. -/
def Always (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Finset Party), Adversary E → ℕ → ℕ → Prop) : Prop :=
  ∀ E F T N C A q M, #C < T → T ≤ N → N ≤ 128 → Bounded A q M → p E F T N C A q M
/-- The PRF, collisions of the hash, equal openers, equal commitments and two messages with one μ. -/
def Outer : Prop := Always fun _ F T N C A q M => ∀ k, let n : ℝ := q + 2 ^ 15 * (M + 2)
  forge F T N C k A ≤ advPrf F T N C A k + advCollision F T N C A + 1 / 2 ^ 257 + 2 * (n * (n - 1) / 2 / 2 ^ 512) +
    (checked F T N C k).chance A
/-- The simulation by the layer front. -/
def Mirrors : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary E) k, #C < T → T ≤ N → N ≤ 128 →
  (checked F T N C k).chance A ≤ Shifted.loose.chance ((Wide.gated F T N C k.late).run ((front F T N C).run A))
/-- The oracle calls and the other calls below front. -/
def Fronted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary E) q M, Bounded A q M →
  (∀ i, Law.Calls Wide.Call.isOra ((front F T N C).run A i) (q + 3)) ∧ Sends Wide.Call.isOra ((front F T N C).run A) (2 ^ 13 * M)
/-- The weight of the calls below imitate, for a caller with q oracle calls and m other calls. -/
def Imitated : Prop := ∀ (E : Evaluator) (F : Primitives E) n N C (B : Wide.Caller E) q m d s g, (∀ i, Law.Calls Wide.Call.isOra (B i) q) →
  Sends Wide.Call.isOra B m → ∀ i, Proof.Whole.Costs (Sums.Call.rate d s g) ((Wide.imitate F n N C).run B i)
    (d * q + (40 * d + 3 * g) * m + (3 * d + 128 * g))
/-- No layer lets a signature with more than 55 hints through. -/
def Hinted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C A i, Leaves Key.Hinted (central F T N C A i)
/-- The calls of the reduction to the PRF. -/
def Keyed : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C (A : Adversary E) q M k, Bounded A q M →
  Asks ((toPrf F T N C k).run A ()) (2 ^ 14 * (M + 2))
/-- All hops of the plan. -/
structure Hops : Prop where
  (outer : Outer) (mirrors : Mirrors) (fronted : Fronted) (imitated : Imitated) (hinted : Hinted) (entered : Wide.Entered)
  (gates : Wide.Gates) (seals : Wide.Seals) (waits : Wide.Waits) (tosses : Wide.Tosses) (pads : Wide.Pads') (joins : Wide.Joins)
  (smudged : Sums.Smudged) (paid : Sums.Paid) (chain : Signer.Chain)
def Joined : Prop := Hops → Unforgeable
def Counted : Prop := Fronted → Imitated → Keyed → Sums.Paid → Costs
end Graupel.Resets
