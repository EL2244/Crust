import Graupel.Adaptive.Keys.Proof.Plan
import Graupel.Resets.Keys.Statement.Claim
import Graupel.Resets.Proof.Plan
/-! # Graupel under copies, after influenced keys: the games above the sums, their hops, the counts and the join -/
noncomputable section
namespace Graupel.Resets.After
export Graupel.Adaptive.After (put blank rate Right sums sign Chain)
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Common (Game Layer Nothing Sends)
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law)
open Graupel.Resets.Wide (Setting Memory Dealt Handed Top Waiting Sealed table box setting)
open Graupel.Tamper (any above)
variable {Q Z σ π : Type} {R : Q → Type} {V : Z → Type} (S : Source) {E : Evaluator}
  (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool)

/-! ## The games on single attempts -/
/-- The replies to requests in three stages, and their callers. -/
abbrev Asked (E : Evaluator) := Staged (Wide.Call.Reply (E := E)) Change S.Choice
abbrev Asker (E : Evaluator) := Handed → Prog _ (Asked S E) Wide.Output
/-- The keys, the shares and the keys of pairs after the change. -/
def moved (d : Change) (κ : Dealt) : Dealt := ⟨d.low κ.keys, κ.share + d.shares, picked C d κ.K⟩
/-- The layer vault in three stages. At the change it tests the errors, and it moves the keys, the shares and the handle. -/
def vault (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (code : Setting E → Dealt → Wide.Code (Two R V) E σ) (s₀ : σ) (ok : σ → Prop) : Layer Handed (Asked S E) Wide.Output Unit R Bool :=
  let L (h : Digest) := Wide.vault (named F h) n N C rel ν up code s₀ ok
  staged (σ := Digest × Dealt × Memory E × σ) (τ := Dealt × Memory E × σ) ν
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2) (fun o s => (L s.1).last o s.2) false
    (fun _ => (fun y => ((blank y.1.1, y.1.2), y.2)) <$> (Wide.vault F n N C rel ν up code s₀ ok).first ())
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> beforeChange (setting F n N C s.1) (code (setting F n N C s.1) s.1) x s.2)
    (fun c s => (fun y => (y.1, { s.1 with keys := put s.1.keys y }, s.2)) <$> sample (S.draw c (above s.1.keys)))
    fun d s => pure (d.passes s.1.keys, handle F n N d (d.table (.above s.1.keys.table)), moved C d s.1, s.2)
def gated : Layer Handed (Asked S E) Wide.Output Unit Shifted.Call.Reply Bool :=
  vault S F n N C rel Table'.law (fun z => table (.top z)) Wide.plain () fun _ => True
def committed : Layer Handed (Asked S E) Wide.Output Unit Sealed Bool :=
  vault S F n N C rel Table'.law (fun z => box (.ora (.inl z))) Wide.sealing .start fun _ => True
def tossing : Layer Handed (Asked S E) Wide.Output Unit (fun _ : Toss.Call Wide.coins => Digest) Bool :=
  vault S F n N C rel Table'.law (fun z => table (.top z))
    (fun P κ => Wide.waiting (π := Book (Wide.Input E)) P κ (Pad.realHost (Wide.pads P) fun z => table (.pad z))
      fun x _ => (·, ()) <$> call (Sum.inl x))
    (.start .start ()) fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad
def padded (s₀ : π) (good : π → Prop)
    (pad : (P : Setting E) → (x : Pad.Call (Wide.pads P)) → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π)) :
    Game Handed (Asked S E) Wide.Output :=
  vault S F n N C rel Table'.law (fun z => table (.top z))
    (fun P κ => Wide.waiting P κ (pad P) (Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u)))))
    (.start s₀ (.start _)) fun s => ¬ s.seals.clash ∧ good s.pads ∧ ¬ s.coins.bad
def realPads := padded S F n N C rel (.start : Book (Wide.Input E)) (¬ ·.bad) fun P => Pad.realHost (Wide.pads P) fun z => table (.pad z)
def idealPads := padded S F n N C rel ((.start, fun _ => none, 0) : Wide.Ideal E) (¬ ·.1.bad) fun P x s =>
  (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (Wide.pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩

/-! ## Their hops -/
/-- Marks the oracle calls among the requests. -/
abbrev isOra : (Wide.Call E ⊕ Change) ⊕ S.Choice → Bool := onBelow (onBelow Wide.Call.isOra)
/-- One statement for all sources, settings and callers. -/
def Each (p : ∀ (S : Source) (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Finset Party) (_ : Bool), Asker S E → Prop) : Prop :=
  ∀ S E F n N C rel B, #C < n → n ≤ N → N ≤ 128 → p S E F n N C rel B
def Entered : Prop := Each fun S _ F n N C rel B =>
  Shifted.loose.chance ((gated S F n N C rel).run B) ≤ Shifted.real.chance ((gated S F n N C rel).run B)
def Gates : Prop := Each fun S _ F n N C rel B => ∀ q m : ℕ, (∀ i, Law.Calls (isOra S) (B i) q) → Sends (isOra S) B m →
  Shifted.real.chance ((gated S F n N C rel).run B) ≤ (Commit.real _).chance ((committed S F n N C rel).run B) + (q + 112 * m) / 2 ^ 256
def Seals : Prop := Each fun S _ F n N C rel B => ∀ q m : ℕ, (∀ i, Law.Calls (isOra S) (B i) q) → Sends (isOra S) B m →
  let k : ℝ := q + 2 ^ 8 * (m + 2)
  (Commit.real _).chance ((committed S F n N C rel).run B) ≤ (Commit.last _).chance ((committed S F n N C rel).run B) +
    (k / 2 ^ 319 + 1 / 2 ^ 250 + k * (k - 1) / 2 / 2 ^ 512)
def Waits : Prop := Each fun S _ F n N C rel B =>
  (Commit.last _).chance ((committed S F n N C rel).run B) ≤ (Toss.real Wide.coins).chance ((tossing S F n N C rel).run B)
def Tosses : Prop := Each fun S _ F n N C rel B => ∀ k : ℕ, (∀ i, Law.Calls (fun _ => true) (B i) k) →
  (Toss.real Wide.coins).chance ((tossing S F n N C rel).run B) ≤ (realPads S F n N C rel).chance B + k / 2 ^ 441
def Padding : Prop := Each fun S _ F n N C rel B => (realPads S F n N C rel).chance B ≤ (idealPads S F n N C rel).chance B
def Joins : Prop := Each fun S E F n N C rel B =>
  (idealPads S F n N C rel).chance B ≤ (sums S E n rel).chance ((imitate S F n N C).run B)

/-! ## The upper hops -/
variable (T : ℕ)
/-- The state of the game, the lists, and the messages of all requests to sign after the change. -/
structure Real (E : Evaluator) where (play : Play E) (notes : Notes E) (msgs : List Bytes)
def host (x : Call S) (s : Real E) : Prog Cell Cell.Ans (Reply S x × Real E) :=
  (fun r => (r.1, ⟨r.2.1, r.2.2, match x with
    | .inl (.inl (.feed _ _ (.sign _ _ _ msg))) => if s.play.changed then msg :: s.msgs else s.msgs
    | _ => s.msgs⟩)) <$> answering S F T N C ora (noting F C) x (s.play, s.notes)
/-- The verdict, lost at the four rare events of Resets.last. -/
def last (signed : Rule E) (f : Bytes × Sig) (s : Real E) : Prog Cell Cell.Ans Bool := do
  let ok ← verdict C ora signed f s.play
  let μ (m : Bytes) := digest (fun x => ora (.H x)) s.play.world.table.pk m
  let own ← μ f.1; let os ← (s.msgs.filter (· ≠ f.1)).mapM μ
  pure (ok && decide (Apart F s.notes.hashed ∧ s.notes.Binding ∧ s.notes.Distinct ∧ own ∉ os))
def checked (signed : Rule E) : Game (Given E) (Reply S) (Bytes × Sig) :=
  .on Cell.dist ((fun y => (y.1, (⟨y.2, ⟨[], [], []⟩, []⟩ : Real E))) <$> opening F T N C ora) (host S F N C T) (last F C signed)
/-- One statement for all sources, committees and bounded adversaries. -/
def Always (p : ∀ (S : Source) (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Finset Party), Adversary S E → ℕ → ℕ → Prop) : Prop :=
  ∀ S E F T N C A q M, #C < T → T ≤ N → N ≤ 128 → Bounded A q M → p S E F T N C A q M
def Outer : Prop := Always fun S _ F T N C A q M => ∀ rel, let n : ℝ := q + 2 ^ 15 * (M + 2)
  forge S F T N C (rule F C rel) A ≤ advPrf F T N C A rel + advCollision F T N C A + 1 / 2 ^ 257 + 2 * (n * (n - 1) / 2 / 2 ^ 512) +
    (checked S F N C T (rule F C rel)).chance A
def Mirrors : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C (A : Adversary S E) rel, #C < T → T ≤ N → N ≤ 128 →
  (checked S F N C T (rule F C rel)).chance A ≤ Shifted.loose.chance ((gated S F T N C rel).run ((front S F T N C).run A))
/-- A rule that counts more messages as signed gives a smaller chance. -/
def Later : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C A (r r' : Rule E), (∀ κ w m, r' κ w m → r κ w m) →
  forge S F T N C r A ≤ forge S F T N C r' A
/-- The count in the clear costs ε more. -/
def Cleared : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C A ε, 0 ≤ ε → Right S E ε →
  forge S F T N C (passed F C Tamper.Release.Clear) A ≤ forge S F T N C (passed F C Tamper.Release.Opens) A + ε
def Fronted : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C (A : Adversary S E) q M, Bounded A q M →
  (∀ i, Law.Calls (isOra S) ((front S F T N C).run A i) (q + 3)) ∧ Sends (isOra S) ((front S F T N C).run A) (2 ^ 13 * M)
def Imitated : Prop := ∀ S (E : Evaluator) (F : Primitives E) n N C (B : Asker S E) q m d s g, (∀ i, Law.Calls (isOra S) (B i) q) →
  Sends (isOra S) B m → ∀ i, Proof.Whole.Costs (rate (Sums.Call.rate d s g) g) ((imitate S F n N C).run B i)
    (d * q + (40 * d + 3 * g) * m + (3 * d + 128 * g))
def Hinted : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C (A : Adversary S E) i, Leaves Key.Hinted (central F T N C A i)
def Keyed : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N C (A : Adversary S E) q M r, Bounded A q M →
  Asks ((toPrf S F T N C r).run A ()) (2 ^ 14 * (M + 2))
/-- All hops above the ideal signer. -/
structure Hops : Prop where
  (outer : Outer) (mirrors : Mirrors) (later : Later) (cleared : Cleared) (fronted : Fronted) (imitated : Imitated) (hinted : Hinted)
  (entered : Entered) (gates : Gates) (seals : Seals) (waits : Waits) (tosses : Tosses) (pads : Padding) (joins : Joins)
  (paid : Adaptive.After.Paid) (ranged : Adaptive.After.Ranged) (smudged : Adaptive.After.Smudged)
/-- They give the bounds for each source, if the chain below holds and the two terms on the table are not negative. -/
def Joined : Prop := Hops → ∀ S (D : Drift S) table, (∀ rel B, 0 ≤ table rel B) → Chain D table → Bounds D table (Right S)
end Graupel.Resets.After
