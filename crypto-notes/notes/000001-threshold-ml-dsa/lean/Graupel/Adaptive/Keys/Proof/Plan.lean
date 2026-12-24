import Graupel.Adaptive.Keys.Proof.SignPlan
import Graupel.Adaptive.Whole.Proof.HopTools
import Graupel.Adaptive.Whole.Proof.Plan
/-! # After influenced keys: the games above the ideal signer, their hops, the counts and the join -/
noncomputable section
namespace Graupel.Adaptive.After
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Common (Game Layer Nothing Sends)
open Common.Hop (Keyed.Call Keyed.early)
open Graupel.Falls.Wide (Setting Memory Dealt Table' Ground Tools Edge Pads Waiting Sealed table names pair)
open Graupel.Tamper (any above)
variable {Q Z X σ π : Type} {R : Q → Type} {V : Z → Type} (S : Source) {E : Evaluator}

/-! ## The game on sums -/
variable (E) in
/-- At the change the game tests the errors, moves the keys and adds the named vectors to the shares. -/
def sums (n : ℕ) (rel : Bool) : Game (Public engine) (Staged Sums.Call.Reply Change S.Choice) Sign.Output := let G := Sums.sums E n rel
  staged (τ := G.σ) G.ν G.host G.last false (fun _ => (fun y => (blank y.1, y.2)) <$> G.first ())
    (fun x s => if isEarly x then G.host x s else pure (any x, s))
    (fun c s => (fun y => (y.1, (put s.1.1 y, s.1.2), s.2)) <$> sample (S.draw c (above s.1.1)))
    fun d s => pure (d.passes s.1.1, (d.low s.1.1, s.1.2 + d.shares), s.2)
variable (E) in
/-- The keys for which some draw and change pass the test and miss the bounds on phases have chance at most e. -/
def Rare (n : ℕ) (e : ℝ) : Prop := Graupel.chance (Two.Actual.keys engine) (fun κ => ∃ c, ∃ y ∈ (S.draw c (above κ)).support,
  ∃ d : Change, d.passes (put κ y) ∧ ¬ (setup E n 128 ∅).Exact (d.low (put κ y))) ≤ .ofReal e
/-- The premise on the evaluator, in one form for both sources. -/
def Right (E : Evaluator) (ε : ℝ) : Prop := keyGenDist.toOuterMeasure {κ | ∃ c, ∃ y ∈ (S.draw c κ).support, ∃ d : Change,
  Short (d.moved (withParts κ y)) ∧ ¬ E.Right (d.moved (withParts κ y))} ≤ .ofReal ε
/-- Each of the two premises gives this form, and this form gives the bounds on phases. -/
def Premises : Prop := (∀ E ε, Tamper.Correct E ε → Right dealer E ε) ∧ ∀ E ε, IdealKeygen.Correct E ε → Right ideal E ε
def Ranged : Prop := ∀ S (E : Evaluator) n ε, 1 ≤ n → n ≤ 128 → 0 ≤ ε → Right S E ε → Rare S E n (ε + 1 / 2 ^ 193)
/-- The noise hides the shares, and one ideal signer stands for the honest parties. -/
def Smudged : Prop := ∀ S (E : Evaluator) (n : ℕ) (e : ℝ) rel B, 1 ≤ n → n ≤ 128 → 0 ≤ e → Rare S E n e →
  (sums S E n rel).chance B ≤ e + (1.04 * (sign S rel).chance ((toSign S E n).run B)) ^ (4095 / 4096 : ℝ)

/-! ## The gate with given values -/
namespace Gate
open Falls.Gate
instance (x : Falls.Gate.Call) : Nonempty x.Reply := by cases x <;> infer_instance
/-- A value for some points. -/
abbrev Values := Falls.Gate.Edge → Option Key
/-- The real gate, which reads the given values first. -/
def given : Game Unit Falls.Gate.Call.Reply Bool :=
  Hop.box (V := Two (fun _ : Falls.Gate.Edge => Key) fun _ : Digest × Party × Key × Attempt => Opener)
    (laws (fun _ => unif Key) fun _ => unif Opener) ((.start, fun _ => none) : Record × Values)
    (fun x s => (fun r => (r.1, r.2, s.2)) <$>
      realHost (fun e => (s.2 e).elim (call (Sum.inl e)) pure) (fun z => call (Sum.inr z)) x s.1) (¬ ·.1.bad)
/-- Both games answer the oracle alone until the values are given. These values count as read. -/
def real := Tamper.late given Call.isAsk any false
  fun (v : Values) (s : Record × Values) => pure (true, { s.1 with read := fun e => (v e).isSome }, v)
def late := Tamper.late Falls.Gate.late Call.isAsk any false fun (v : Values) (s : Falls.Gate.State) => pure (true, { s with value := v })
def Bound : Prop := ∀ B (n m : ℕ), Law.Calls (onBelow Call.isAsk) (B ()) n → Law.Calls (onBelow Call.isSend) (B ()) m →
  Game.chance real B ≤ Game.chance late B + (n + 56 * m) / 2 ^ 256
end Gate

/-! ## The games on single attempts -/
variable (F : Primitives E) (n N : ℕ) (rel : Bool)
/-- The replies to requests in three stages, and their callers. -/
abbrev Asked (E : Evaluator) := Staged (Wide.Call.Reply (E := E)) Change S.Choice
abbrev Asker (E : Evaluator) := Public engine → Prog _ (Asked S E) Sign.Output
/-- The layer vault in three stages. Before the change it runs on code₀. At the change it tests the errors, moves the keys
and the shares, and counts the picked keys as shown. There load gives a value in X, which the later code reads. -/
def vault (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (code₀ : Setting E → Dealt → Wide.Code (Two R V) E σ) (code : X → Setting E → Dealt → Wide.Code (Two R V) E σ) (s₀ : σ) (ok : σ → Prop)
    (load : Picked → σ → Prog (Q ⊕ Z) (Two R V) (X × σ)) : Layer (Public engine) (Asked S E) Sign.Output Unit R Bool :=
  let L (h : Digest × X) := Wide.vault (named F h.1) n N rel ν up (code h.2) s₀ ok
  staged (σ := (Digest × X) × Dealt × Memory E × σ) (τ := Dealt × Memory E × σ) ν
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2) (fun o s => (L s.1).last o s.2) false
    (fun _ => (fun y => (blank y.1, y.2)) <$> (Wide.vault F n N rel ν up code₀ s₀ ok).first ())
    (fun x s => let P : Setting E := ⟨F, n, N, .above s.1.1.table⟩
      (fun r => (r.1, s.1, r.2)) <$> beforeChange P (code₀ P s.1) x s.2)
    (fun c s => (fun y => (y.1, (put s.1.1 y, s.1.2), s.2)) <$> sample (S.draw c (above s.1.1)))
    fun d s => let K := picked d s.2.1.book.marked
      (fun r => (d.passes s.1.1, (handle F n N d (d.table (.above s.1.1.table)), r.1), (d.low s.1.1, s.1.2 + d.shares),
        { s.2.1 with keys := K }, r.2)) <$> load K s.2.2
/-- The routines over the games on hidden keys. The PRF under a picked key is a plain call of the oracle. -/
def keyedTools (K : Picked) : Tools (Two (Keyed.Call.Reply (N := Key) PrfInput.Ans names) Ground.Ans) Falls.Gate.Record :=
  let prf (x : PrfInput) : Prog _ (Two (Keyed.Call.Reply (N := Key) PrfInput.Ans names) Ground.Ans) x.Ans :=
    (K (pair x)).elim (call (Sum.inl (Keyed.Call.eval (pair x) x rfl))) fun k => call (Sum.inl (Keyed.Call.ask k x))
  { up z := call (Sum.inr (Ground.top z)), «seal» z := call (Sum.inr (Ground.seal z)), toss z := call (Sum.inr (Ground.coin z))
    prf := prf, other k x := call (Sum.inl (Keyed.Call.ask k x)), key h := call (Sum.inl (Keyed.Call.show h))
    gate := Falls.Gate.realHost (fun e => prf (.gate e.1.1 e.1.2 e.2.1 e.2.2)) fun z => call (Sum.inr (Ground.mask z)) }
/-- The real steps over the games on hidden keys. The gate values of pairs with a picked key count as read. -/
def keyed := vault S F n N rel Ground.law (fun z => call (Sum.inr (Ground.top z))) (fun P κ => Wide.plain P κ (keyedTools fun _ => none))
  (fun K P κ => Wide.plain P κ (keyedTools K)) .start (¬ ·.bad) fun K γ => pure (K, { γ with read := fun e => (K e.1).isSome })
/-- The real game on single attempts. -/
def real : Game (Public engine) (Asked S E) Sign.Output := (keyed S F n N rel).comp (Keyed.early names PrfInput.dist)
/-- Runs f at each point of a finite type. -/
def everywhere {ι β : Type} [Finite ι] (f : ι → Prog Q R β) : Prog Q R (ι → β) :=
  (fun v i => v (Finite.equivFin ι i)) <$> each _ fun k => f ((Finite.equivFin ι).symm k)
instance : Finite Masked := .of_surjective (![.w, .value, .lock, .response] : Fin 4 → Masked) fun
  | .w => ⟨0, rfl⟩ | .value => ⟨1, rfl⟩ | .lock => ⟨2, rfl⟩ | .response => ⟨3, rfl⟩
instance : Finite Context := .of_surjective (fun y : Digest × Attempt × Digest => ⟨y.1, y.2.1, y.2.2⟩) fun x => ⟨(x.1, x.2, x.3), rfl⟩
/-- All pads and all gate values of the pairs with a picked key, from the table of the PRF. -/
def padsAt (K : Picked) : Prog (Q ⊕ Table') (Two R Table'.Ans) (Edge → Option Pads) := everywhere fun z =>
  (K z.2).elim (pure none) fun key => (fun v => some (whole z.1.1 v)) <$> table (.prf key (.pad z.2.1 z.2.2 z.1.1 z.1.2))
def valuesAt (K : Picked) : Prog (Q ⊕ Table') (Two R Table'.Ans) Gate.Values := everywhere fun e =>
  (K e.1).elim (pure none) fun key => (fun (v : Key) => some v) <$> table (.prf key (.gate e.1.1 e.1.2 e.2.1 e.2.2))
/-- These pads as a part of the tables. -/
def written (W : Edge → Option Pads) : Tab Table'.Ans | .pad z => W z | _ => none
/-- The layer vault on a code that reads the pads of picked pairs from this part. put enters the gate values in the state. -/
def loaded (up : (z : Top) → Prog (Q ⊕ Table') (Two R Table'.Ans) (z.Ans engine)) (code : Setting E → Dealt → Wide.Code (Two R Table'.Ans) E σ)
    (s₀ : σ) (ok : σ → Prop) (enter : Gate.Values → σ → Prog (Q ⊕ Table') (Two R Table'.Ans) σ) :=
  vault S F n N rel Table'.law up code (fun W P κ => (code P κ).via (ahead (written W))) s₀ ok fun K s =>
    padsAt K >>= fun W => valuesAt K >>= fun v => (W, ·) <$> enter v s
/-- The real steps over the games on the gate with given values. -/
def gated : Layer (Public engine) (Asked S E) Sign.Output Unit (Named Falls.Gate.Call.Reply Gate.Values) Bool :=
  loaded S F n N rel (fun z => table (.top z)) (fun P κ => Wide.plain P κ
    { up z := table (.top z), «seal» z := table (.seal z), toss z := table (.coin z)
      prf := fun | .pad i j k x => Wide.part k <$> table (.pad ((k, x), i, j)) | .gate .. => pure 0 | .coins i s u x => table (.place ⟨i, s, u, x⟩)
      other k x := table (.prf k x), key _ := sample (unif Key), gate x _ := (·, ()) <$> call (Sum.inl (Sum.inl x)) }) () (fun _ => True)
    fun v _ => call (Sum.inl (Sum.inr v))
/-- The steps over the games on commitments. -/
def committed : Layer (Public engine) (Asked S E) Sign.Output Unit Sealed Bool :=
  loaded S F n N rel (fun z => Wide.box (.ora (.inl z))) Wide.sealing .start (fun _ => True) fun v s => pure { s with value := v }
/-- The steps with late openers over the games on coins, with real pads. -/
def tossing : Layer (Public engine) (Asked S E) Sign.Output Unit (fun _ : Toss.Call Wide.coins => Digest) Bool :=
  loaded S F n N rel (fun z => table (.top z))
    (fun P κ => Wide.waiting (π := Book (Wide.Input E)) P κ (Pad.realHost (Wide.pads P) fun z => table (.pad z))
      fun x _ => (·, ()) <$> call (Sum.inl x))
    (.start .start ()) (fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad) fun v s => pure { s with gate := { s.gate with value := v } }
/-- The game with fresh coins and the given routines on pads. -/
def padded (s₀ : π) (good : π → Prop)
    (pad : (P : Setting E) → (x : Pad.Call (Wide.pads P)) → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π)) :
    Game (Public engine) (Asked S E) Sign.Output :=
  loaded S F n N rel (fun z => table (.top z))
    (fun P κ => Wide.waiting P κ (pad P) (Toss.host Wide.coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u)))))
    (.start s₀ (.start _)) (fun s => ¬ s.seals.clash ∧ good s.pads ∧ ¬ s.coins.bad)
    fun v s => pure { s with gate := { s.gate with value := v } }
def realPads := padded S F n N rel (.start : Book (Wide.Input E)) (¬ ·.bad) fun P => Pad.realHost (Wide.pads P) fun z => table (.pad z)
def idealPads := padded S F n N rel ((.start, fun _ => none, 0) : Wide.Ideal E) (¬ ·.1.bad) fun P x s =>
  (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (Wide.pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩

/-! ## Their hops -/
/-- Marks the oracle calls among the requests. -/
abbrev isOra : (Wide.Call E ⊕ Change) ⊕ S.Choice → Bool := onBelow (onBelow Wide.Call.isOra)
/-- One statement for all sources, settings and callers. -/
def Each (p : ∀ (S : Source) (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Bool), Asker S E → Prop) : Prop :=
  ∀ S E F n N rel B, 1 ≤ n → n ≤ N → N ≤ 128 → p S E F n N rel B
/-- Keys are drawn when they are shown, and the gate becomes a box. Each read under a picked key counts as a call. -/
def Keyed : Prop := Each fun S _ F n N rel B => ∀ q m : ℕ, (∀ i, Law.Calls (isOra S) (B i) q) → Sends (isOra S) B m →
  (real S F n N rel).chance B ≤ Game.chance Gate.real ((gated S F n N rel).run B) + (q + 2 ^ 9 * m) / 2 ^ 256
/-- The gate's keys are drawn late, and commitments become a box. -/
def Gates : Prop := Each fun S _ F n N rel B => ∀ q m : ℕ, (∀ i, Law.Calls (isOra S) (B i) q) → Sends (isOra S) B m →
  Game.chance Gate.real ((gated S F n N rel).run B) ≤ (Commit.real _).chance ((committed S F n N rel).run B) + (q + 56 * m) / 2 ^ 256
/-- Openers are drawn late. -/
def Seals : Prop := Each fun S _ F n N rel B => ∀ q m : ℕ, (∀ i, Law.Calls (isOra S) (B i) q) → Sends (isOra S) B m →
  let k : ℝ := q + 2 ^ 8 * (m + 2)
  (Commit.real _).chance ((committed S F n N rel).run B) ≤ (Commit.last _).chance ((committed S F n N rel).run B) +
    (k / 2 ^ 319 + 1 / 2 ^ 250 + k * (k - 1) / 2 / 2 ^ 512)
/-- Values wait for the opening. -/
def Waits : Prop := Each fun S _ F n N rel B =>
  (Commit.last _).chance ((committed S F n N rel).run B) ≤ (Toss.real Wide.coins).chance ((tossing S F n N rel).run B)
/-- Coins that are due are fresh. -/
def Tosses : Prop := Each fun S _ F n N rel B => ∀ k : ℕ, (∀ i, Law.Calls (fun _ => true) (B i) k) →
  (Toss.real Wide.coins).chance ((tossing S F n N rel).run B) ≤ (realPads S F n N rel).chance B + k / 2 ^ 441
/-- Pads show nothing but sums. -/
def Padding : Prop := Each fun S _ F n N rel B => (realPads S F n N rel).chance B ≤ (idealPads S F n N rel).chance B
/-- Padded messages are formed from sums. -/
def Joins : Prop := Each fun S E F n N rel B => (idealPads S F n N rel).chance B ≤ (sums S E n rel).chance ((imitate S F n N).run B)

/-! ## The first hop, the counts and the join -/
/-- The chance of a forgery at the count that rel chooses. -/
def forging (T N : ℕ) (rel : Bool) (A : Adversary S F T N) : ℝ :=
  if rel then forgeBy S F T N Tamper.Release.Opens A else forge S F T N .opened A
/-- One statement for all sources, committees and bounded adversaries. -/
def Always (p : ∀ (S : Source) (E : Evaluator) (F : Primitives E) (T N : ℕ), Adversary S F T N → ℕ → ℕ → Prop) : Prop :=
  ∀ S E F T N A q M, 1 ≤ T → T ≤ N → N ≤ 128 → Bounded F T N A q M → p S E F T N A q M
/-- Collisions of the hash, repeated strings, two messages with one μ, and the simulation by the layer front. -/
def Mirrors : Prop := Always fun S _ F T N A q M => ∀ rel, let k : ℝ := q + 2 ^ 15 * (M + 2)
  forging S F T N rel A ≤ advCollision F T N A + 1 / 2 ^ 257 + k * (k - 1) / 2 / 2 ^ 512 +
    (real S F T N rel).chance ((front S F T N).run A)
/-- The last message comes no later than a release under any test. -/
def Later : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N A test, forge S F T N .answered A ≤ forgeBy S F T N test A
/-- The count in the clear costs ε more. -/
def Cleared : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N A ε, 0 ≤ ε → Right S E ε →
  forgeBy S F T N Tamper.Release.Clear A ≤ forgeBy S F T N Tamper.Release.Opens A + ε
/-- Weights in three stages: w on the calls of the last stage, and g on a change or a choice. -/
def rate {D C : Type} (w : Q → ℕ) (g : ℕ) : (Q ⊕ D) ⊕ C → ℕ | .inl (.inl x) => w x | _ => g
/-- The oracle calls and the other calls below front. -/
def Fronted : Prop := Always fun S _ F T N A q M =>
  (∀ i, Law.Calls (isOra S) ((front S F T N).run A i) (q + 2 ^ 14 * M + 3)) ∧ Sends (isOra S) ((front S F T N).run A) (2 ^ 21 * M)
/-- The weight of the calls below imitate, for a caller with q oracle calls and m other calls. -/
def Imitated : Prop := ∀ S (E : Evaluator) (F : Primitives E) n N (B : Asker S E) q m d s g, (∀ i, Law.Calls (isOra S) (B i) q) →
  Sends (isOra S) B m → ∀ i, Proof.Whole.Costs (rate (Sums.Call.rate d s g) g) ((imitate S F n N).run B i)
    (max d s * q + (40 * d + 260 * s + 3 * g) * m + 3 * d)
/-- What the steps of toSign cost below. -/
def Paid : Prop := ∀ S (E : Evaluator) n d s g,
  Whole.Pays (toSign S E n) (rate (Signer.Call.rate d s g) g) 0 (rate (Sums.Call.rate d s (35 * d + g)) (35 * d + g)) (3 * d) 0
/-- No layer lets a signature with more than 55 hints through. -/
def Hinted : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N) i, Leaves Key.Hinted (central F T N A i)
/-- All hops above the ideal signer. -/
structure Hops : Prop where
  (mirrors : Mirrors) (later : Later) (cleared : Cleared) (fronted : Fronted) (imitated : Imitated) (paid : Paid) (hinted : Hinted)
  (keyed : Keyed) (gates : Gates) (seals : Seals) (waits : Waits) (tosses : Tosses) (pads : Padding) (joins : Joins) (ranged : Ranged)
  (smudged : Smudged)
/-- They give the bounds for each source, if the chain below holds and the two terms on the table are not negative. -/
def Joined : Prop := Hops → ∀ S (D : Drift S) table, (∀ rel B, 0 ≤ table rel B) → Chain D table → Bounds D table (Right S)
end Graupel.Adaptive.After
