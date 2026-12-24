import Graupel.Adaptive.Keys.Proof.All
import Graupel.Adaptive.Quantum.Proof.CoinPlan
import Graupel.Adaptive.Quantum.Statement.AfterSolvers
/-! # After influenced keys, with calls in superposition: the games, their hops, the counts and the join -/
noncomputable section
namespace Graupel.Falls.Wide.Steady
open Common
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (r : (x : Q) → Prog Q' R' (R x))
/-- The routines and steps with each call answered by r. -/
def Reads.via (t : Reads R) : Reads R' :=
  ⟨fun z => (t.up z).via r, fun st o => (t.commit st o).via r, fun p => (t.coin p).via r, fun d i κ a => (t.gate d i κ a).via r,
    fun k x => (t.other k x).via r, fun k x => (t.shown k x).via r⟩
def Extra.via (q : Extra R E σ) : Extra R' E σ :=
  ⟨fun m s v => (q.reads m s v).via r, fun x m s => (q.before x m s).via r, fun x m s => (q.after x m s).via r⟩
end Graupel.Falls.Wide.Steady
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Game Layer Nothing Sends Gains onBelow)
open Common.Hop (Keyed.Call Keyed.early)
open Graupel.Falls.Wide (Setting Memory Dealt Table' Ground Tools Edge Pads Waiting Sealed Store names pair)
open Graupel.Falls.Wide.Steady (Cache Extra Reads Readable Tossed Ahead shownBy waitingExtra eagerExtra)
open Graupel.Proof.Sign (Positive eSeed)
open Graupel.Tamper (any above)
variable {Q Z X σ π : Type} {R : Q → Type} {V : Z → Type} (S : Source) {E : Evaluator}

/-! ## The games on single attempts -/
/-- The rules before the change, with oracle calls that keep the state. -/
def before {Z : Type} {R : Z → Type} (P : Setting E) (c : Wide.Code R E σ) (q : Extra R E σ) :
    (x : Wide.Call E) → Memory E × σ → Prog Z R (x.Reply × Memory E × σ)
  | .ora z, s => (·, s) <$> (q.reads s.1 s.2 0).oracle P s.1 z
  | x, s => beforeChange P c x s
variable (F : Primitives E) (n N : ℕ) (rel : Bool)
/-- The layer After.vault under the rules with steady oracle calls. At the change, load also gives the first cache. -/
def vault (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (code₀ : Setting E → Dealt → Wide.Code (Two R V) E σ) (extra₀ : Setting E → Extra (Two R V) E σ)
    (code : X → Setting E → Dealt → Wide.Code (Two R V) E σ) (extra : X → Setting E → Extra (Two R V) E σ) (s₀ : σ) (ok : σ → Prop)
    (load : Picked → σ → Prog (Q ⊕ Z) (Two R V) (X × σ × Cache)) : Layer (Public engine) (Asked S E) Sign.Output Unit R Bool :=
  let L (h : Digest × X) := Wide.Steady.vault (named F h.1) n N rel ν up (code h.2) (extra h.2) s₀ ok
  staged (σ := (Digest × X) × Dealt × Memory E × σ × Cache) (τ := Dealt × Memory E × σ) ν
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> (L s.1).host x s.2) (fun o s => (L s.1).last o s.2) false
    (fun _ => (fun y => (blank y.1, y.2)) <$> (Wide.vault F n N rel ν up code₀ s₀ ok).first ())
    (fun x s => let P : Setting E := ⟨F, n, N, .above s.1.1.table⟩
      (fun r => (r.1, s.1, r.2)) <$> before P (code₀ P s.1) (extra₀ P) x s.2)
    (fun c s => (fun y => (y.1, (put s.1.1 y, s.1.2), s.2)) <$> sample (S.draw c (above s.1.1)))
    fun d s => let K := picked d s.2.1.book.marked
      (fun r => (d.passes s.1.1, (handle F n N d (d.table (.above s.1.1.table)), r.1), (d.low s.1.1, s.1.2 + d.shares),
        { s.2.1 with keys := K }, r.2)) <$> load K s.2.2
/-- The routines over the games on hidden keys. A gate value of a pair with a picked key is a plain call of the PRF. -/
def keyedExtra (K : Picked) : Extra (Two (Keyed.Call.Reply (N := Key) PrfInput.Ans names) Ground.Ans) E Falls.Gate.Record :=
  let t := keyedTools K
  .only fun _ _ v =>
    { up := t.up, commit st o := t.seal (st, o), coin := t.toss, gate d i κ a := call (Sum.inr (Ground.mask (d, i, κ, a))), other := t.other
      shown k
        | .gate i j d u => if (K (i, j)).isSome then t.other k (.gate i j d u) else pure (v ((i, j), d, u))
        | x => t.other k x }
/-- The real steps over these games. The gate values of pairs with a picked key count as read, and none enters the cache. -/
def keyed := vault S F n N rel Ground.law (fun z => call (Sum.inr (Ground.top z))) (fun P κ => Wide.plain P κ (keyedTools fun _ => none))
  (fun _ => keyedExtra fun _ => none) (fun K P κ => { Wide.plain P κ (keyedTools K) with
    value e γ := if (K e.1).isSome then pure (0, γ) else (keyedTools K).gate (.edge e) γ }) (fun K _ => keyedExtra K)
  .start (¬ ·.bad) fun K γ => pure (K, { γ with read := fun e => (K e.1).isSome }, 0)
/-- The real game on single attempts. -/
def real : Game (Public engine) (Asked S E) Sign.Output := (keyed S F n N rel).comp (Keyed.early names PrfInput.dist)
/-- The layer vault on a code that reads the pads of picked pairs from a part of the tables. enter puts the gate values of
these pairs in the state, and they fill the first cache. -/
def loaded (up : (z : Top) → Prog (Q ⊕ Table') (Two R Table'.Ans) (z.Ans engine)) (code : Setting E → Dealt → Wide.Code (Two R Table'.Ans) E σ)
    (extra : Setting E → Extra (Two R Table'.Ans) E σ) (s₀ : σ) (ok : σ → Prop)
    (enter : Gate.Values → σ → Prog (Q ⊕ Table') (Two R Table'.Ans) σ) :=
  vault S F n N rel Table'.law up code extra (fun W P κ => (code P κ).via (ahead (written W))) (fun W P => (extra P).via (ahead (written W)))
    s₀ ok fun K s => padsAt K >>= fun W => valuesAt K >>= fun v => (W, ·, fun e => (v e).getD 0) <$> enter v s
/-- The real steps over the games on the gate with given values. -/
def gated : Layer (Public engine) (Asked S E) Sign.Output Unit (Named Falls.Gate.Call.Reply Gate.Values) Bool :=
  loaded S F n N rel (fun z => Wide.table (.top z)) (fun P κ => Wide.plain P κ
    { up z := Wide.table (.top z), «seal» z := Wide.table (.seal z), toss z := Wide.table (.coin z)
      prf := fun | .pad i j k x => Wide.part k <$> Wide.table (.pad ((k, x), i, j)) | .gate .. => pure 0 | .coins i s u x => Wide.table (.place ⟨i, s, u, x⟩)
      other k x := Wide.table (.prf k x), key _ := sample (unif Key), gate x _ := (·, ()) <$> call (Sum.inl (Sum.inl x)) })
    (fun _ => .only fun _ _ v =>
      { up z := Wide.table (.top z), commit st o := Wide.table (.seal (st, o)), coin p := Wide.table (.coin p)
        gate d i κ a := call (Sum.inl (Sum.inl (Falls.Gate.Call.ask d i κ a))), other k x := Wide.table (.prf k x)
        shown := shownBy (fun z => Wide.table (.pad z)) v }) () (fun _ => True) fun v _ => call (Sum.inl (Sum.inr v))
/-- The steps over the games on commitments. -/
def committed : Layer (Public engine) (Asked S E) Sign.Output Unit Sealed Bool :=
  loaded S F n N rel (fun z => Wide.box (.ora (.inl z))) Wide.sealing (fun _ => .only fun _ s v =>
    { up z := Wide.box (.ora (.inl z)), commit st o := Wide.box (.ora (.inr (st, o))), coin p := Wide.table (.coin p)
      gate d i κ a := s.ask (fun z => Wide.table (.gate z)) d i κ a, other k x := Wide.table (.prf k x)
      shown := shownBy (fun z => Wide.table (.pad z)) v }) .start (fun _ => True) fun v s => pure { s with value := v }
/-- The steps with late openers over the games on coins, with real pads. -/
def tossing : Layer (Public engine) (Asked S E) Sign.Output Unit Tossed Bool :=
  loaded S F n N rel (fun z => Wide.table (.top z))
    (fun P κ => Wide.waiting (π := Book (Wide.Input E)) P κ (Pad.realHost (Wide.pads P) fun z => Wide.table (.pad z)) Wide.Steady.boxed)
    (fun P => waitingExtra P Wide.Steady.boxed (fun p _ => call (Sum.inl (Toss.Steady.Call.look p)))
      (fun z b => if Readable P b z then Wide.table (.pad z) else pure 0) (Wide.Steady.ahead P)
      fun _ s => (fun _ => s) <$> call (Sum.inl Toss.Steady.Call.close))
    (.start .start fun _ => []) (fun s => ¬ s.seals.clash ∧ ¬ s.pads.bad) fun v s => pure { s with gate := { s.gate with value := v } }
/-- The game with fresh coins and the given routines on pads. -/
def padded (s₀ : π) (good : π → Prop)
    (pad : (P : Setting E) → (x : Pad.Call (Wide.pads P)) → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π))
    (peek : Setting E → Edge → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) Pads) : Game (Public engine) (Asked S E) Sign.Output :=
  loaded S F n N rel (fun z => Wide.table (.top z)) (fun P κ => Wide.waiting P κ (pad P) Wide.Steady.fresh)
    (fun P => waitingExtra P Wide.Steady.fresh (fun p _ => Wide.table (.coin p)) (peek P) (fun _ _ => pure) fun _ => pure)
    (.start s₀ ()) (fun s => ¬ s.seals.clash ∧ good s.pads) fun v s => pure { s with gate := { s.gate with value := v } }
def realPads := padded S F n N rel (.start : Book (Wide.Input E)) (¬ ·.bad) (fun P => Pad.realHost (Wide.pads P) fun z => Wide.table (.pad z))
  fun P z b => if Readable P b z then Wide.table (.pad z) else pure 0
def idealPads := padded S F n N rel ((.start, fun _ => none, 0) : Wide.Ideal E) (¬ ·.1.bad) (fun P x s =>
    (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (Wide.pads P) (fun z => Wide.table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩)
  fun P z s => if Readable P s.1 z then (s.2.1 z).elim (Wide.table (.pad z)) pure else pure 0
/-- All gate values of the pairs with a picked key, from the layer's table of the PRF. -/
def valuesBelow (K : Picked) : Wide.Below Gate.Values := everywhere fun e =>
  (K e.1).elim (pure none) fun key => (fun (v : Key) => some v) <$> Wide.cell (.prf key (.gate e.1.1 e.1.2 e.2.1 e.2.2))
/-- The layer imitate, which reads these values at the change and all others at the end of a corruption. -/
def eager : Layer (Wide.Public engine) (Asked S E) Wide.Output (Wide.Public engine) (Staged Sums.Call.Reply Change S.Choice) Wide.Output :=
  staged (σ := (Setting E × Picked) × Memory E × Store E × Cache) (τ := Table × Memory E × Store E) Wide.Cell.law
    (fun x s => ((fun r => (r.1, s.1, r.2)) <$>
      (Wide.Steady.serve s.1.1 (Wide.imitating s.1.1) (eagerExtra s.1.1) x s.2).via (After.route s.1.2)).via widen)
    (fun a _ => pure a) none (fun i => ((Wide.imitate F n N).first i).via widen)
    (fun x s => let P : Setting E := ⟨F, n, N, s.1⟩
      ((fun r => (r.1, s.1, r.2)) <$> before P (Wide.imitating P) (eagerExtra P) x s.2).via widen)
    (fun c s => (fun (r : Option Bodies) => (r.getD 0, fill (r.getD 0) s.1, s.2)) <$> call (Sum.inl (Sum.inr c)))
    fun d s => let t := d.table s.1; let K := picked d s.2.1.book.marked
      call (Sum.inl (Sum.inl (Sum.inr d))) >>= fun _ => (fun v => (true, (⟨named F (handle F n N d t), n, N, t⟩, K), { s.2.1 with keys := K },
        { s.2.2 with share := s.2.2.share + d.shares, gate := { s.2.2.gate with value := v } }, fun e => (v e).getD 0)) <$>
        (valuesBelow K).via widen

/-! ## Their hops -/
/-- One statement for all callers with gains v and at most m requests beside oracle calls. -/
def Gained (p : ∀ (S : Source) (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Bool), Asker S E → Gains → ℕ → Prop) : Prop :=
  Each fun S E F n N rel B => ∀ v m, Positive v → v.Bounds (isOra S) B → Sends (isOra S) B m → p S E F n N rel B v m
/-- Keys are drawn when they are shown, and the gate becomes a box. Each read under a picked key counts as a call. -/
def Keyed : Prop := Gained fun S _ F n N rel B v m =>
  Common.Near ((real S F n N rel).chance B) (Game.chance Gate.real ((gated S F n N rel).run B))
    (v.hideX 1 (2 ^ 9 * m) eSeed) (v.hideE 1 (2 ^ 9 * m) eSeed)
/-- The gate's keys are drawn late, and commitments become a box. -/
def Gates : Prop := Gained fun S _ F n N rel B v m =>
  Common.Near (Game.chance Gate.real ((gated S F n N rel).run B)) ((Commit.real _).chance ((committed S F n N rel).run B))
    (v.hideX 1 (56 * m) eSeed) (v.hideE 1 (56 * m) eSeed)
/-- Openers are drawn late. -/
def Seals : Prop := Gained fun S _ F n N rel B v m => ∀ x e, Commit.Parts (isOra S) B x e → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  let t := 2 ^ 8 * (m + 2)
  Common.Near ((Commit.real _).chance ((committed S F n N rel).run B)) ((Commit.last _).chance ((committed S F n N rel).run B))
    (v.hideX 1 t (2 ^ 64 / 2 ^ 384) + x 1 t)
    (v.hideE 1 t (2 ^ 64 / 2 ^ 384) + e 1 t + max 0 (v.search 1 t (2 ^ 64 / 2 ^ 512)) + t / 2 ^ 445 + 1 / 2 ^ 250)
/-- Values wait for the opening, and each coin is claimed when it is due. -/
def Waits : Prop := Each fun S _ F n N rel B =>
  (Commit.last _).chance ((committed S F n N rel).run B) ≤ (Toss.Steady.real Wide.coins).chance ((tossing S F n N rel).run B)
/-- The coin of a list is fresh. -/
def Tosses : Prop := Gained fun S _ F n N rel B v m =>
  Common.Near ((Toss.Steady.real Wide.coins).chance ((tossing S F n N rel).run B)) ((realPads S F n N rel).chance B)
    (v.freshX 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505)) (v.freshE 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505))
/-- Pads show nothing but sums. -/
def Padding : Prop := Each fun S _ F n N rel B => (realPads S F n N rel).chance B ≤ (idealPads S F n N rel).chance B
/-- Padded messages are formed from sums. -/
def Joins : Prop := Each fun S E F n N rel B => (idealPads S F n N rel).chance B ≤ (sums S E n rel).chance ((eager S F n N).run B)
/-- Gate values come from a private oracle. -/
def Spares : Prop := Each fun S E F n N rel B =>
  (sums S E n rel).chance ((eager S F n N).run B) ≤ (sums S E n rel).chance ((imitate S F n N).run B)
/-- Strings may be fetched at the corruption. -/
def Fetches : Prop := ∀ S (E : Evaluator) (n : ℕ) rel B, 1 ≤ n → n ≤ 128 →
  (sign S rel).chance ((After.toSign S E n).run B) ≤ (sign S rel).chance ((toSign S E n).run B)

/-! ## Below the ideal signer -/
open Graupel.Falls.Signer.Steady (below beside beyond within) in
/-- The chain below the ideal signer, where m counts the choice and the change too. -/
def Chain {S : Source} (D : Drift S) (table : Bool → Caller S → ℝ) : Prop := ∀ rel (B : Caller S) (v : Gains) (m : ℕ), Positive v →
  v.Bounds (onBelow (onBelow Signer.Call.isOra)) B → Sends (onBelow (onBelow Signer.Call.isOra)) B m →
  (∀ i, Leaves Key.Hinted (B i)) → beside (below v m) ≤ 1 / 2 ^ 197 →
  (sign S rel).chance B ≤ splitFactor * (table rel B + Actual.proved.eK +
    (√(within v m + (advGenerator rel D B + advLock rel D B) +
      rejection ((if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel D B)) + beyond v m) ^ 2)
def Chains : Prop := Chain dealt Dealt.table ∧ Chain drawn Ideal.table

/-! ## The first hops, the counts and the join -/
/-- One statement for all sources, committees and adversaries with at most M moves beside oracle calls. -/
def Always (p : ∀ (S : Source) (E : Evaluator) (F : Primitives E) (T N : ℕ), Adversary S F T N → ℕ → Prop) : Prop :=
  ∀ S E F T N A M, 1 ≤ T → T ≤ N → N ≤ 128 → Sends (isOracle F T N) A M → p S E F T N A M
/-- Collisions of the hash, repeated strings and two messages with one μ. -/
def Outer : Prop := Always fun S _ F T N A M => ∀ rel (v : Gains), v.Bounds (isOracle F T N) A →
  forging S F T N rel A ≤ advCollision F T N A + 1 / 2 ^ 257 + v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) +
    (Mirror.checked S F T N rel).chance A
/-- The simulation by the layer front. -/
def Mirrors : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N rel (A : Adversary S F T N), 1 ≤ T → T ≤ N → N ≤ 128 →
  (Mirror.checked S F T N rel).chance A ≤ (real S F T N rel).chance ((front S F T N).run A)
/-- Marks the requests for sums that answer an oracle call. -/
abbrev looks : (Sums.Call ⊕ Change) ⊕ S.Choice → Bool := onBelow (onBelow Sums.Steady.looks)
/-- Marks the oracle calls to the ideal signer. -/
abbrev lowest : (Signer.Call Top Batch ⊕ GeneratorSeed × Near) ⊕ S.Choice → Bool := onBelow (onBelow Signer.Call.isOra)
/-- The three layers keep their states at oracle calls. -/
def Profiles : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N,
  (front S F T N).Profile (isOracle F T N) (isOra S) id ∧ (imitate S F T N).Profile (isOra S) (looks S) (max · 2) ∧
  (toSign S E T).Profile (looks S) (lowest S) (max · 1)
/-- The layers' own calls below: those that answer as oracles, and the others. -/
def Fronted : Prop := Always fun S _ F T N A M =>
  (front S F T N).Own (isOracle F T N) (onBelow (isOra S)) A (2 ^ 14 * M + 3) ∧
  (front S F T N).Own (isOracle F T N) (onBelow (!isOra S ·)) A (2 ^ 21 * M)
def Imitated : Prop := ∀ S (E : Evaluator) (F : Primitives E) n N (B : Asker S E) m, Sends (isOra S) B m →
  (imitate S F n N).Own (isOra S) (onBelow (looks S)) B (300 * m + 3) ∧ (imitate S F n N).Own (isOra S) (onBelow (!looks S ·)) B (3 * m)
def Paid : Prop := ∀ S (E : Evaluator) n B m, Sends (looks S) B m →
  (toSign S E n).Own (looks S) (onBelow (lowest S)) B (35 * m + 3) ∧ (toSign S E n).Own (looks S) (onBelow (!lowest S ·)) B (129 * m)
/-- No layer lets a signature with more than 55 hints through. -/
def Hinted : Prop := ∀ S (E : Evaluator) (F : Primitives E) T N (A : Adversary S F T N) i, Leaves Key.Hinted (central F T N A i)
/-- All hops above the ideal signer. -/
structure Hops : Prop where
  (outer : Outer) (mirrors : Mirrors) (profiles : Profiles) (fronted : Fronted) (imitated : Imitated) (paid : Paid) (hinted : Hinted)
  (keyed : Keyed) (gates : Gates) (seals : Seals) (waits : Waits) (tosses : Tosses) (pads : Padding) (joins : Joins) (spares : Spares)
  (fetches : Fetches)
/-- They give the bounds for each source, if the chain below holds and the two terms on the table are not negative. -/
def Joined : Prop := Hops → ∀ S (D : Drift S) table, (∀ rel B, 0 ≤ table rel B) → Chain D table → Bounds D table (Right S)
end Graupel.Adaptive.After.Steady
