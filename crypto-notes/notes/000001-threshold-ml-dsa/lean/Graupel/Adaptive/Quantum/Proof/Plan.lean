import Graupel.Adaptive.Quantum.Statement.Solvers
import Graupel.Adaptive.Whole.Proof.All
import Graupel.Proof.LastMessage.NumGains
import Graupel.Proof.MixedAll
/-! # Adaptive corruption with calls in superposition: the games, their hops, the counts and the join -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Threshold Graupel.Adaptive Graupel.Proof
open Common (Game Layer Nothing Gains Sends onBelow)
open Common.Hop (Keyed.Call Keyed.early Keyed.late)
open Graupel.Proof.Sign (Positive eSeed eCell)
namespace Wide.Steady
variable {Q Z σ π τ : Type} {R : Q → Type} {V : Z → Type} {E : Evaluator}

/-! ## The rules with oracle calls that keep the state -/
/-- The gate values that were read at the end of a corruption. -/
abbrev Cache := Gate.Edge → Key
/-- What a game adds to its code: the routines for oracle calls, and a step before and after each other request. -/
structure Extra (R : Q → Type) (E : Evaluator) (σ : Type) where
  (reads : Memory E → σ → Cache → Reads R) (before after : Call E → Memory E → σ → Prog Q R σ)
/-- All points of gate values. -/
@[irreducible] def points : List Gate.Edge := univ.toList
variable (P : Setting E) (c : Code R E σ) (q : Extra R E σ)
/-- Reads the gate values at the points of the list whose pair has a shown key. -/
def gather (m : Memory E) : List Gate.Edge → σ × Cache → Prog Q R (σ × Cache)
  | [], s => pure s
  | e :: l, s => (if (m.keys e.1).isSome then (fun r => (r.2, update s.2 e r.1)) <$> c.value e s.1 else pure s) >>= gather m l
/-- A request that is no oracle call. At the end of a corruption all gate values of pairs with a shown key are read. -/
def message (x : Call E) (s : Memory E × σ × Cache) : Prog Q R (x.Reply × Memory E × σ × Cache) := do
  let a ← q.before x s.1 s.2.1; let r ← c.serve P x (s.1, a); let b ← q.after x r.2.1 r.2.2
  (r.1, r.2.1, ·) <$> if x = .finish then gather c r.2.1 points (b, s.2.2) else pure (b, s.2.2)
/-- The answers to all requests. -/
def serve : (x : Call E) → Memory E × σ × Cache → Prog Q R (x.Reply × Memory E × σ × Cache)
  | .ora z, s => (·, s) <$> (q.reads s.1 s.2.1 s.2.2).oracle P s.1 z
  | x, s => message P c q x s
theorem serve_message {x : Call E} (h : ¬ x.isOra) (s) : serve P c q x s = message P c q x s := by
  cases x <;> first | rfl | exact absurd rfl h
omit P c q
variable (F : Primitives E) (n N : ℕ) (rel : Bool)
/-- The layer Wide.vault under these rules. -/
def vault (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (code : Setting E → Dealt → Code (Two R V) E σ) (extra : Setting E → Extra (Two R V) E σ) (s₀ : σ) (ok : σ → Prop) :
    Layer (Public engine) (Call.Reply (E := E)) Output Unit R Bool where
  σ := Dealt × Memory E × σ × Cache
  Z := Z
  V := V
  ν := ν
  first i := (fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2, 0)) <$> (Wide.vault F n N rel ν up code s₀ ok).first i
  host x s := let P : Setting E := ⟨F, n, N, .above s.1.1.table⟩
    (fun r => (r.1, s.1, r.2)) <$> serve P (code P s.1) (extra P) x s.2
  last o s := (Wide.vault F n N rel ν up code s₀ ok).last o (s.1, s.2.1, s.2.2.1)
/-- Routines with no step before or after a request. -/
def Extra.only (r : Memory E → σ → Cache → Reads R) : Extra R E σ := ⟨r, fun _ _ => pure, fun _ _ => pure⟩

/-! ## The games -/
/-- The real steps over the games on hidden keys. An oracle call under a shown key is a plain call of the PRF. -/
def keyed : Layer (Public engine) (Call.Reply (E := E)) Output Unit (Keyed.Call.Reply (N := Key) PrfInput.Ans names) Bool :=
  vault F n N rel Ground.law keyedTools.up (fun P κ => plain P κ keyedTools) (fun _ => .only fun _ _ v =>
    { up := keyedTools.up, commit st o := keyedTools.seal (st, o), coin := keyedTools.toss
      gate d i κ a := call (Sum.inr (Ground.mask (d, i, κ, a))), other := keyedTools.other
      shown k | .gate i j d t => pure (v ((i, j), d, t)) | x => keyedTools.other k x }) .start (¬ ·.bad)
/-- The real game on single attempts. -/
def early : Game (Public engine) (Call.Reply (E := E)) Output := (keyed F n N rel).comp (Keyed.early names PrfInput.dist)
/-- The PRF under a shown key in the games with late keys, where pad reads a pad. -/
def shownBy (pad : Edge → Prog (Q ⊕ Table') (Two R Table'.Ans) Pads) (v : Cache) (_ : Key) :
    (x : PrfInput) → Prog (Q ⊕ Table') (Two R Table'.Ans) x.Ans
  | .pad i j k x => part k <$> pad ((k, x), i, j)
  | .gate i j d t => pure (v ((i, j), d, t))
  | .coins i s u x => table (.place ⟨i, s, u, x⟩)
/-- The real steps over the games on the gate. -/
def gated : Layer (Public engine) (Call.Reply (E := E)) Output Unit Gate.Call.Reply Bool :=
  vault F n N rel Table'.law gatedTools.up (fun P κ => plain P κ gatedTools) (fun _ => .only fun _ _ v =>
    { up := gatedTools.up, commit st o := gatedTools.seal (st, o), coin := gatedTools.toss
      gate d i κ a := call (Sum.inl (Gate.Call.ask d i κ a)), other := gatedTools.other
      shown := shownBy (fun z => table (.pad z)) v }) () fun _ => True
/-- The steps over the games on commitments. -/
def committed : Layer (Public engine) (Call.Reply (E := E)) Output Unit Sealed Bool :=
  vault F n N rel Table'.law (fun z => box (.ora (.inl z))) sealing (fun _ => .only fun _ s v =>
    { up z := box (.ora (.inl z)), commit st o := box (.ora (.inr (st, o))), coin p := table (.coin p)
      gate d i κ a := s.ask (fun z => table (.gate z)) d i κ a, other k x := table (.prf k x)
      shown := shownBy (fun z => table (.pad z)) v }) .start fun _ => True
section
variable (P : Setting E) (toss : Toss.Call coins → τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (Digest × τ))
/-- If the list y is ripe and has no coin yet, its coin is due. -/
def claim (m : Memory E) (y : Task × ByParty Digest) (s : Waiting π τ) : Prog (Q ⊕ Table') (Two R Table'.Ans) (Waiting π τ) :=
  if Ripe P m s.seals y ∧ s.kept y = none then do
    let p ← pieces P s.seals y fun z => table (.own (.inr z)); let r ← toss (.ask (P.tid y.1, y.2, p) true) s.coins
    pure { s with coins := r.2, kept := update s.kept y (some (p, r.1)) }
  else pure s
/-- The additions to the code waiting. look answers the coin's oracle where no coin was kept, peek reads a pad, and ahead
is the step before a request. After an opening, the coins of all lists are claimed, and close follows. -/
def waitingExtra (look : Toss → τ → Prog (Q ⊕ Table') (Two R Table'.Ans) Digest)
    (peek : Edge → π → Prog (Q ⊕ Table') (Two R Table'.Ans) Pads)
    (ahead : Call E → Memory E → Waiting π τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (Waiting π τ))
    (close : Memory E → Waiting π τ → Prog (Q ⊕ Table') (Two R Table'.Ans) (Waiting π τ)) :
    Extra (Two R Table'.Ans) E (Waiting π τ) where
  reads m s v :=
    { up z := table (.top z), commit st o := s.seals.read (fun z => (Commit.factored _ z).via fun z => table (.own z)) st o
      coin p := (keptAt P m s.kept p).elim (look p s.coins) pure
      gate d i κ a := s.gate.ask (fun z => table (.gate z)) d i κ a, other k x := table (.prf k x)
      shown := shownBy (peek · s.pads) v }
  before := ahead
  after
    | .reveal .., m, s | .bare .., m, s => m.listed.foldlM (fun s y => claim P toss m y s) s >>= close m
    | _, _, s => pure s
/-- The record allows a read of the pad at z. -/
def Readable (b : Book (Input E)) (z : Edge) : Prop := (z.2.1 ∈ b.marked ∨ z.2.2 ∈ b.marked) ∧
  ∀ x ∈ b.seen, x.name P = z.1 → z.2.1 ∈ b.honest Input.set x → z.2.2 ∈ b.honest Input.set x → z.2.1 = z.2.2
end
/-- A coin that is due is fresh. -/
def fresh : Toss.Call coins → Unit → Prog (Q ⊕ Table') (Two R Table'.Ans) (Digest × Unit)
  | .ask p false, _ => (·, ()) <$> table (.coin p)
  | .ask p true, _ => (·, ()) <$> (sample (unif Digest) >>= fun u => table (.fresh (coins.key p, u)))
  | .draw, _ => (·, ()) <$> sample (unif Digest)
/-- The game with fresh coins and the given routines on pads. -/
def padded (s₀ : π) (good : π → Prop)
    (pad : (P : Setting E) → (x : Pad.Call (pads P)) → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) (x.Reply × π))
    (peek : Setting E → Edge → π → Prog (Empty ⊕ Table') (Two Nothing Table'.Ans) Pads) : Game (Public engine) (Call.Reply (E := E)) Output :=
  vault F n N rel Table'.law (fun z => table (.top z)) (fun P κ => waiting P κ (pad P) fresh)
    (fun P => waitingExtra P fresh (fun p _ => table (.coin p)) (peek P) (fun _ _ => pure) fun _ => pure)
    (.start s₀ ()) fun s => ¬ s.seals.clash ∧ good s.pads
def realPads := padded F n N rel (.start : Book (Input E)) (¬ ·.bad) (fun P => Pad.realHost (pads P) fun z => table (.pad z))
  fun P z b => if Readable P b z then table (.pad z) else pure 0
def idealPads := padded F n N rel ((.start, fun _ => none, 0) : Ideal E) (¬ ·.1.bad) (fun P x s =>
    (fun r => (r.1, r.2.book, r.2.edge, r.2.inner)) <$> Pad.idealHost (pads P) (fun z => table (.pad z)) x ⟨s.1, s.2.1, s.2.2⟩)
  fun P z s => if Readable P s.1 z then (s.2.1 z).elim (table (.pad z)) pure else pure 0
/-- The additions to the code imitating, with all gate values read at the end of a corruption. -/
def eagerExtra (P : Setting E) : Extra (Two Sums.Call.Reply Cell.Ans) E (Store E) where
  reads m s v :=
    { up := top, commit st o := s.seals.read sealed st o
      coin p := (keptAt P m (fun y => (s.tossed y).map fun r => (r.1, r.2.1)) p).elim (cell (.coin p)) pure
      gate d i κ a := s.gate.ask (fun z => cell (.gate z)) d i κ a, other k x := cell (.prf k x)
      shown _
        | .pad i j k x => part k <$> s.pad ((k, x), i, j)
        | .gate i j d t => pure (v ((i, j), d, t))
        | .coins i string u x => looked ⟨i, string, u, x⟩ }
  before _ _ := pure
  after
    | .reveal .., m, s | .bare .., m, s => m.listed.foldlM (fun s y => toss P m y s) s
    | _, _, s => pure s
/-- The layer imitate in this form. -/
def eager : Layer (Public engine) (Call.Reply (E := E)) Output (Public engine) Sums.Call.Reply Output where
  σ := Table × Memory E × Store E × Cache
  Z := Cell
  V := Cell.Ans
  ν := Cell.law
  first i := (fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2, 0)) <$> (Wide.imitate F n N).first i
  host x s := (fun r => (r.1, s.1, r.2)) <$> serve ⟨F, n, N, s.1⟩ (imitating ⟨F, n, N, s.1⟩) (eagerExtra ⟨F, n, N, s.1⟩) x s.2
  last o _ := pure o

/-! ## The hops -/
/-- One statement for all callers with gains v and at most m requests beside oracle calls. -/
def Gained (p : ∀ (E : Evaluator) (_ : Primitives E) (_ _ : ℕ) (_ : Bool), Caller E → Gains → ℕ → Prop) : Prop :=
  Always fun E F n N rel B => ∀ v m, Positive v → v.Bounds Call.isOra B → Sends Call.isOra B m → p E F n N rel B v m
/-- Keys are drawn when they are shown, and the gate becomes a box. -/
def Keys : Prop := Gained fun _ F n N rel B v _ =>
  Near ((early F n N rel).chance B) (Gate.real.chance ((gated F n N rel).run B)) (v.hideX 1 0 eSeed) (v.hideE 1 0 eSeed)
/-- The gate's keys are drawn late, and commitments become a box. -/
def Gates : Prop := Gained fun _ F n N rel B v m =>
  Near (Gate.real.chance ((gated F n N rel).run B)) ((Commit.real _).chance ((committed F n N rel).run B))
    (v.hideX 1 (56 * m) eSeed) (v.hideE 1 (56 * m) eSeed)
/-- Openers are drawn late. -/
def Seals : Prop := Gained fun _ F n N rel B v m => ∀ x e, Commit.Parts Call.isOra B x e → (∀ k n, 0 ≤ x k n ∧ 0 ≤ e k n) →
  let t := 2 ^ 8 * (m + 2)
  Near ((Commit.real _).chance ((committed F n N rel).run B)) ((Commit.last _).chance ((committed F n N rel).run B))
    (v.hideX 1 t (2 ^ 64 / 2 ^ 384) + x 1 t)
    (v.hideE 1 t (2 ^ 64 / 2 ^ 384) + e 1 t + max 0 (v.search 1 t (2 ^ 64 / 2 ^ 512)) + t / 2 ^ 445 + 1 / 2 ^ 250)
/-- Values wait for the opening, and the coin of a list is fresh once its last honest piece is drawn. -/
def Coins : Prop := Gained fun _ F n N rel B v m =>
  Near ((Commit.last _).chance ((committed F n N rel).run B)) ((realPads F n N rel).chance B)
    (v.freshX 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505)) (v.freshE 2 (4 * m) (2 ^ 64) (1 / 2 ^ 505))
/-- Pads show nothing but sums. -/
def Padding : Prop := Always fun _ F n N rel B => (realPads F n N rel).chance B ≤ (idealPads F n N rel).chance B
/-- Padded messages are formed from sums. -/
def Joins : Prop := Always fun E F n N rel B =>
  (idealPads F n N rel).chance B ≤ (Sums.sums E n rel).chance ((eager F n N).run B)
/-- Gate values come from a private oracle. -/
def Spares : Prop := Always fun E F n N rel B =>
  (Sums.sums E n rel).chance ((eager F n N).run B) ≤ (Sums.sums E n rel).chance ((imitate F n N).run B)
end Wide.Steady

namespace Sums.Steady
/-- Strings may be fetched at the corruption. -/
def Fetches : Prop := ∀ (E : Evaluator) (n : ℕ) rel B, 1 ≤ n → n ≤ 128 →
  (Signer.sign caps engine rel).chance ((Sums.toSign E n).run B) ≤ (Signer.sign caps engine rel).chance ((toSign E n).run B)
end Sums.Steady

namespace Signer.Steady
/-- The gains below the ideal signer, for a caller with m messages. -/
def below (v : Gains) (m : ℕ) : Gains := v.under (max · 1) (128 * m)
/-- The small terms beside the key-only forger's advantage. -/
def beside (v : Gains) : ℝ := 3 * v.freshE 1 (Sign.own caps) caps.tries eCell + 2 ^ 14 * v.freshX 1 (Sign.own caps) caps.tries eCell ^ 2 +
  (max 0 (v.search 1 (Sign.own caps) (1 / 2 ^ 512)) + 1 / 2 ^ 198)
/-- The terms on oracles beside the root and under it. -/
def beyond (v : Gains) (m : ℕ) : ℝ := let w := below v m; let n := Sign.own caps
  w.freshX 1 n caps.tries eCell + 2 * w.freshX 1 n caps.tries Lock.mass + v.hideX 1 0 eSeed +
    (2 * w.freshX 1 n caps.blocks Sign.eTau + w.freshX 1 n caps.blocks Sign.eName)
def within (v : Gains) (m : ℕ) : ℝ := let w := below v m; let n := Sign.own caps
  w.freshE 1 n caps.tries eCell + 2 * w.freshE 1 n caps.tries Lock.mass + v.hideE 1 0 eSeed +
    (2 * w.freshE 1 n caps.blocks Sign.eTau + w.freshE 1 n caps.blocks Sign.eName) + (2 * Sign.eSmooth + Sign.eApart) + m / 2 ^ 960
/-- The chain below the ideal signer. -/
def Chain : Prop := ∀ rel (B : Caller) (v : Gains) (m : ℕ), Positive v → v.Bounds Call.isOra B → Sends Call.isOra B m →
  (∀ i, Leaves Key.Hinted (B i)) → beside (below v m) ≤ 1 / 2 ^ 197 →
  (sign caps engine rel).chance B ≤ splitFactor * (advOpening rel B + advCircular rel B + Actual.proved.eK +
    (√(within v m + (advGenerator rel B + advLock rel B) +
      rejection ((if rel then 2 ^ (1.21 : ℝ) else 1) * advForgery rel B)) + beyond v m) ^ 2)
end Signer.Steady

namespace Steady
/-- One statement for all committees and all adversaries with at most M moves beside oracle calls. -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ), Adaptive.Adversary F T N → ℕ → Prop) : Prop :=
  ∀ E F T N A M, 1 ≤ T → T ≤ N → N ≤ 128 → Sends Move.isOracle A M → p E F T N A M
/-- Collisions of the hash, repeated strings and two messages with one μ. -/
def Outer : Prop := Always fun _ F T N A M => ∀ rel (v : Gains), v.Bounds Move.isOracle A →
  forging F T N rel A ≤ Adaptive.advCollision F T N A + 1 / 2 ^ 257 + v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) +
    (Mirror.checked F T N rel).chance A
/-- The simulation by the layer front. -/
def Mirrors : Prop := ∀ (E : Evaluator) (F : Primitives E) T N rel (A : Adaptive.Adversary F T N), 1 ≤ T → T ≤ N → N ≤ 128 →
  (Mirror.checked F T N rel).chance A ≤ (Wide.Steady.early F T N rel).chance ((front F T N).run A)
/-- The three layers keep their states at oracle calls. -/
def Profiles : Prop := ∀ (E : Evaluator) (F : Primitives E) T N,
  (front F T N).Profile Move.isOracle Wide.Call.isOra id ∧
  (Wide.Steady.imitate F T N).Profile Wide.Call.isOra Sums.Steady.looks (max · 2) ∧
  (Sums.Steady.toSign E T).Profile Sums.Steady.looks Signer.Call.isOra (max · 1)
/-- The layers' own calls below: those that answer as oracles, and the others. -/
def Fronted : Prop := Always fun _ F T N A M =>
  (front F T N).Own Move.isOracle (onBelow Wide.Call.isOra) A (2 ^ 14 * M + 3) ∧
  (front F T N).Own Move.isOracle (onBelow (!Wide.Call.isOra ·)) A (2 ^ 21 * M)
def Imitated : Prop := ∀ (E : Evaluator) (F : Primitives E) n N (B : Wide.Caller E) m, Sends Wide.Call.isOra B m →
  (Wide.Steady.imitate F n N).Own Wide.Call.isOra (onBelow Sums.Steady.looks) B (300 * m + 3) ∧
  (Wide.Steady.imitate F n N).Own Wide.Call.isOra (onBelow (!Sums.Steady.looks ·)) B (3 * m)
def Paid : Prop := ∀ (E : Evaluator) n B m, Sends Sums.Steady.looks B m →
  (Sums.Steady.toSign E n).Own Sums.Steady.looks (onBelow Signer.Call.isOra) B (35 * m + 3) ∧
  (Sums.Steady.toSign E n).Own Sums.Steady.looks (onBelow (!Signer.Call.isOra ·)) B (129 * m)
/-- No layer lets a signature with more than 55 hints through. -/
def Hinted : Prop := ∀ (E : Evaluator) (F : Primitives E) T N A i, Leaves Key.Hinted (Adaptive.Steady.central F T N A i)
/-- All hops of the plan. -/
structure Hops : Prop where
  (outer : Outer) (mirrors : Mirrors) (profiles : Profiles) (fronted : Fronted) (imitated : Imitated) (paid : Paid) (hinted : Hinted)
  (keys : Wide.Steady.Keys) (gates : Wide.Steady.Gates) (seals : Wide.Steady.Seals) (coins : Wide.Steady.Coins)
  (pads : Wide.Steady.Padding) (joins : Wide.Steady.Joins) (spares : Wide.Steady.Spares) (fetches : Sums.Steady.Fetches)
  (chain : Signer.Steady.Chain)
/-- The bound at both counts, for each program that has the gains of a quantum adversary. -/
def Joined : Prop := Hops → ∀ (E : Evaluator) (F : Primitives E) T N (A : Adaptive.Adversary F T N) rel ε (q d h M : ℕ),
  1 ≤ T → T ≤ N → N ≤ 128 → 0 ≤ ε → E.Correct ε → ((Mixed.mixed q d h).under (max · 1) 0).Bounds Move.isOracle A →
  Commit.Parts Move.isOracle A (fun k n => Mixed.part q d h (max k 1) (n + k * 0)) (fun _ _ => 0) → Sends Move.isOracle A M →
  forging F T N rel A ≤ Adaptive.Steady.limit F T N A rel ε q d h M
end Steady
end Graupel.Falls
