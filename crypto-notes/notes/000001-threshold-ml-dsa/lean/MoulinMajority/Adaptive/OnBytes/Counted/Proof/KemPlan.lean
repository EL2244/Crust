import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
/-! # The stored layers of the solver against ML-KEM, and the steps of its proof -/
open Cost MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Solver
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)
open Moulin.Proof.Box (Ora Output)
open Circuits (UniformCell)
open MoulinMajority.Counted (Prices Caps)
open MoulinMajority.Counted.Forgery (Tolls Piece pieceAt pieceOf rowAt oraWay)
open MoulinMajority.Counted.Programs (oraPort)
open Counted.Kem (Asked)
open Solvers (mute)
variable {G : Setup} {Q : Type} {R : Q → Type} (k : Kit G) (p : Party G × Party G)

/-! ## The safe and ML-KEM on uniform cells. A flag says whether a call reads whole streams. -/
abbrev Flagged (G : Setup) := Bool × RingCall G
abbrev Flagged.Reply : Flagged G → Type := fun y => y.2.Reply
abbrev Cells : Bool × UniformCell → Type := fun z => z.2.Ans
def safeOut (b : Bool) : (x : RingCall G ⊕ Fun ⊕ ℕ × Bytes) →
    Prog (Flagged G ⊕ Bool × UniformCell) (Two Flagged.Reply Cells) (Two RingCall.Reply (Two Fun.Ans fun _ => Stream) x)
  | .inl y => call (R := Two Flagged.Reply Cells) (.inl (b, y)) | .inr (.inl f) => call (R := Two Flagged.Reply Cells) (.inr (b, .pub f))
  | .inr (.inr x) => call (R := Two Flagged.Reply Cells) (.inr (b, .own (3, x.1, label "source", x.2)))
/-- A second fall of a host shows nothing. The wire makes no such call. -/
def once : (x : SecretCall G) → Safe G × List (Party G) → Sf G (x.Reply × Safe G × List (Party G))
  | .fall h set pads, s => if h ∈ s.2 then pure (⟨0, [], [], []⟩, s) else (fun r => (r.1, r.2, h :: s.2)) <$> s.1.answer k false (.fall h set pads)
  | x, s => (fun r => (r.1, r.2, s.2)) <$> s.1.answer k false x
@[reducible] def safeM : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool (Party G → Bytes) (Flagged.Reply (G := G)) Bool :=
  ⟨Safe G × List (Party G), Bool × UniformCell, Cells, fun z => z.2.law, fun pk => pure (pk, {}, []),
    fun x s => (once k x s).via (safeOut (heavy x)), fun b _ => pure b⟩
def pointCell : PairPoint → UniformCell | (.inl key, y) => .pub (.prf key [] y) | (.inr n, y) => .own (0, n, [], y)
def ringOut (b : Bool) : (x : ManyKeys.Ask Unit ⊕ PairPoint) →
    Prog (ManyKeys.Ask Unit ⊕ Bool × UniformCell) (Two Asked Cells) (Two Asked (fun _ => Stream) x)
  | .inl y => call (R := Two Asked Cells) (.inl y) | .inr (.inl key, y) => call (R := Two Asked Cells) (.inr (b, .pub (.prf key [] y)))
  | .inr (.inr n, y) => call (R := Two Asked Cells) (.inr (b, .own (0, n, [], y)))
abbrev Keys (G : Setup) := Ring G × Bytes × List PairPoint × Bool
@[reducible] def ringM : Layer (Party G → Bytes) (Flagged.Reply (G := G)) Bool (Unit → Bytes) Asked Bool :=
  ⟨Keys G, Bool × UniformCell, Cells, fun z => z.2.law, fun y => ((toKem k p).first y).via (ringOut true),
    fun x s => ((toKem k p).host x.2 s).via (ringOut x.1), fun b s => ((toKem k p).last b s).via (ringOut true)⟩

/-! ## The ports -/
section
variable (β : ℕ) (φ : Fees)
def long (b : Bool) : ℕ := if b then 2 ^ 14 else big β + 2 ^ 12
def ringCall : Rep (Flagged G) := fun x w => match x with
  | (b, .ask key y) => w = tuple [num 1, code b, code key, code y] ∧ (code key).size + (code y).size ≤ long β b + 600
  | (b, .enc g h c) => w = tuple [num 2, code g, code h] ∧ c = none ∧ b = false
  | (b, .mine n y) => ∃ a c, w = tuple [num 3, a, c] ∧ cnt n a ∧ sized (long β false) y c ∧ b = false
  | (b, .theirs h ct y) => ∃ a c, w = tuple [num 4, code h, a, c] ∧ sized (2 ^ 14) ct a ∧ sized (long β false) y c ∧ b = false
  | (b, .fall h) => w = tuple [num 5, code h] ∧ b = true
/-- The coins of the encapsulations that h sent, from a table of senders and coins. -/
def sentBy (h : Party G) : Rep (ℕ → Bytes) := fun f w => ∃ o : ℕ → Option (Party G × Bytes),
  table (maybe (Cost.both seat (sized 258))) o w ∧ ∀ n, f n = ((o n).filter (·.1 = h)).elim [] (·.2)
def ringReply : (x : Flagged G) → Rep x.Reply
  | (b, .ask ..) => if b then stream else heads | (_, .mine ..) => heads | (_, .theirs ..) => heads
  | (_, .enc ..) => maybe (Cost.both (sized (2 ^ 14)) cnt) | (_, .fall h) => Cost.both (sized 514) (sentBy h)
def ringPort : Port (Flagged G) Flagged.Reply := port (ringCall β) ringReply (fun _ => false) fun x => if x.1 then φ.sec else φ.move
def gamePort (f : ℕ) : Port (ManyKeys.Ask Unit) Asked :=
  ⟨fun x u => u = .inl (code x) ∧ (code x).size ≤ 2 ^ 14 + 8, fun _ => sized (2 ^ 14), fun _ => f⟩
end
abbrev shortKey : Rep (Unit → Bytes) := fun y w => w = code y ∧ (y ()).length ≤ 4096

/-! ## The answers to queries -/
/-- The safe as a store of the relay, for the code that answers queries. -/
def asStore (s : Safe G) : HiddenStore G :=
  { seeds := 0, opened := s.opened.map fun x => (x.1, x.2.1)
    fixed := s.opened.map fun x => ((3, x.2.1, label "source", x.2.2.1), .head x.2.2.2, 0) }
def Seen : Rep (Safe G) := fun s w => Viewed (asStore s) {} w ∧ (s.opened.map (·.2.1)).Nodup
section
variable (ora : (z : Piece) → Prog Q R z.Ans) (cell : (z : UniformCell × Part) → Prog Q R z.2.Ans)
def gen (s : Safe G) (w y : Bytes) (i : Fin (2 ^ 14)) : Prog Q R Counted.Chunk :=
  match s.opened.find? fun x => w = label "source" ∧ encode [x.1] <+: y with
  | some x => let t := y.drop (encode [x.1]).length
    (fun (u : Counted.Chunk) j => if t = x.2.2.1 then x.2.2.2.getD (2048 * i + j) (u j) else u j) <$> cell (.own (3, x.2.1, label "source", t), .chunk i)
  | none => cell (.pub (.g w y), .chunk i)
def answers (s : Safe G) : (z : Counted.Call G) → Prog Q R z.Reply
  | .h y => ora (.h y) | .a x => ora (.a x) | .hash y => cell (.pub (.hash y), .short)
  | .g w y i => do
    let u ← gen cell s w y i
    ((rowAt w y).filter fun _ => i = 0).elim (pure u) fun x =>
      (fun v j => if h : j.val < 1280 then v ⟨j, h⟩ else u j) <$> ora (.tie x.1 x.2.1 x.2.2)
  | .prf key w y i => cell (.pub (.prf key w y), .chunk i)
  | .fall _ => pure (num 0)
  | .committee .. | .outside .. | .start .. | .reply .. | .abort _ | .sign .. | .hedge .. | .refused .. => pure none
/-- A logged query. -/
def peek (key y : Bytes) (i : Fin (2 ^ 14)) (s : Keys G) : Prog Q R (Counted.Chunk × Keys G) :=
  if s.2.2.2 then pure (Counted.chunk i 0, s) else let x := s.1.point true key y
    (·, s.1, s.2.1, x :: s.2.2.1, false) <$> cell (pointCell x, .chunk i)
end
section
variable {Z : Type} {V : Z → Type}
/-- The private oracles Z hold the chunks under the tag. -/
def CelledAt (tag : ℕ) (e : Z → ℕ × Val) (n : (z : Z) → Val → V z) (cell : (z : UniformCell × Part) → Prog (ManyKeys.Ask Unit ⊕ Z) (Two Asked V) z.2.Ans) : Prop :=
  ∀ x : UniformCell × Part, ∃ z, ∃ f : V z → x.2.Ans, e z = spot tag x ∧ (∀ w, f (n z w) = partOf x.2 w) ∧ cell x = f <$> call (R := Two Asked V) (.inr z)
end
/-- One code answers the queries that are not logged. c holds its numbers from place 48 on. -/
def Answered (c : ℕ → ℕ) : Prop := ∃ a : Code, a.size ≤ 2 ^ 16 ∧ ∀ (G : Setup) (Z : Type) (V : Z → Type) E (y : Prices) [Dice E] [Flips E] [Tolls E y.g]
  (e : Z → ℕ × Val) (n : (z : Z) → Val → V z) ora cell (s : Safe G) v, (∀ u, E.law 2 u = (unif Mat).map code ∧ E.fee 2 u ≤ 7680 * 25) →
  Adaptive.Code.Holding (R' := Asked) e n ora → CelledAt 20 e n cell → Seen s v → ∀ z : Counted.Call G, Counted.Kem.Call.passes z →
  Sim 0 (Port.low E Asked (2 ^ 14) e n)
    (fun r (w : Val × ℕ) g => sized (2 ^ 18) r w.1 ∧ w.2 + (code z).size + g ≤ MoulinMajority.Counted.Forgery.steps y c z.kind (code z).size)
    (answers ora cell s z) (run E a (pair (code z) v))

/-! ## The certificates -/
def corePrices : Prices4 := ⟨⟨2 ^ 51 + 2 ^ 46, 2 ^ 17, 2 ^ 11, 0, 0, 0⟩, ⟨2 ^ 40, 2 ^ 6, 0, 1, 0, 0⟩, ⟨2 ^ 32, 2 ^ 6, 0, 0, 1, 0⟩, ⟨2 ^ 30, 2 ^ 6, 1, 0, 0, 1⟩⟩
/-- The real steps, where φ.move pays a call of a private oracle. -/
def CoreCert : Prop := Each k false (2 ^ 33) fun M E β π δ φ N u => ∀ b b', pointBits N ≤ b → b' ≤ b → ∃ S,
  CertTo' E δ M Beneath.isOra N (core (G := G) (mute (α := Win))) (beneathPort β (corePrices.at π φ) b false)
    (asking (secPort β φ b') (oraPort β φ.move)) S hostKeys any hostKeys (sized 2) 16 (fun _ => u + 16) fun _ => u
def safePrices : Prices4 := ⟨⟨0, 0, 0, 0, 0, 0⟩, ⟨2 ^ 35, 0, 0, 0, 8, 0⟩, ⟨2 ^ 35, 2 ^ 4, 0, 0, 1, 0⟩, ⟨2 ^ 34, 2 ^ 9, 2, 0, 0, 1⟩⟩
def SafeCert : Prop := Each k false (2 ^ 21) fun M E β π δ φ N u => ∀ b, leakBits β N ≤ b → ∃ S,
  CertTo' E δ M Linking.Sec.isOra N (safeM k) (secPort β (safePrices.at π φ) b) (asking (ringPort β φ) (cellPort β φ.sec φ.ora)) S
    hostKeys (sized 2) hostKeys (sized 2) 128 (fun _ => u + 16) (fun _ => u) ∧ ∀ j c x t, S j c x t → Seen x.1 t.fst
def ringPrices : Prices4 := ⟨⟨2 ^ 33, 2 ^ 8, 1, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨2 ^ 30, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩
abbrev ringSeat : Price := ⟨2 ^ 16, 4, 0, 0, 0, 0⟩
/-- The steps and tolls for a logged query of ℓ bits. -/
def logSteps (g ℓ : ℕ) : ℕ := 205000 + 21 * ℓ + g * (17 + 2 * (ℓ / 1088))
/-- The code a answers logged queries, and keeps the representation S. -/
def Peeks (E : Library) (N : ℕ) (S : ℕ → ℕ → Rep (Keys G)) (a : Code) : Prop := ∀ g [Tolls E g] (Z : Type) (V : Z → Type) (e : Z → ℕ × Val)
  (n : (z : Z) → Val → V z) cell, CelledAt 21 e n cell → ∀ j < N, ∀ c s t key y i, S j c s t →
  let z : Counted.Call G := .prf key (label "pair") y i
  Sim 0 (Port.low E Asked (2 ^ 14) e n) (fun r (w : Val × ℕ) g' => sized (2 ^ 15) r.1 w.1.fst ∧ ∃ c', S (j + 1) c' r.2 w.1.snd ∧
    w.2 + (code z).size + g' + c' ≤ logSteps g (code z).size + c) (peek cell key y i s) (run E a (pair (code z) t))
/-- The solver's ML-KEM, where φ.move pays a call of the game. -/
def RingCert : Prop := ∃ a : Code, a.size ≤ 2 ^ 14 ∧ Each k false (2 ^ 18) fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M (fun _ => false) N (ringM k p) (ringPort β (ringPrices.at π φ)) (asking (gamePort φ.move) (cellPort β φ.sec φ.ora)) S
    hostKeys (sized 2) shortKey (sized 2) (ringSeat.at π φ * (G.n + 1)) (fun _ => u + 2 ^ 10) (fun _ => u) ∧ Peeks E N S a
/-- The replies of a solver that has stopped. -/
def RingIdles : Prop := Made (2 ^ 12) fun c => ∀ (G : Setup) E β (x : Flagged G) v, ringCall β x v → Ev E v x.2.idle (ringReply x) c (2 ^ 28)

/-! ## The chain, and the layer that answers queries in place -/
section
variable (M : ℕ) (d₁ : (z : Counted.Call G) → z.Reply) (d₃ : (x : StepCall G ⊕ SecretCall G) → Beneath G x) (d₄ : (x : SecretCall G) → x.Reply)
abbrev wireL := limited' (Stored.wired k Win) Counted.Call.isOra M d₁
abbrev coreL := limited' (split (core (G := G) (mute (α := Win))) Piece.law oraWay) Beneath.isOra (2 ^ 20 * (M + 2)) d₃
abbrev safeL := limited' (split (safeM k) (V' := Parts UniformCell) (fun z => Stored.Part.law z.2) Stored.way) Linking.Sec.isOra (2 ^ 20 * (M + 2)) d₄
abbrev ringL := limited' (split (ringM k p) (V' := Parts UniformCell) (fun z => Stored.Part.law z.2) Stored.way) (fun _ => false) (2 ^ 280)
  fun x => x.2.idle
abbrev chain := ((((wireL k M d₁).comp (vault false (Party G → Bytes) Win)).comp (coreL M d₃)).comp (safeL k M d₄)).comp (ringL k p)
abbrev KemZ := (((Empty ⊕ Empty) ⊕ Piece) ⊕ UniformCell × Part) ⊕ UniformCell × Part
abbrev KemV : KemZ → Type := Two (Two (Two (Two Nothing Nothing) Piece.Ans) (Parts UniformCell)) (Parts UniformCell)
def oraK (z : Piece) : Prog (Q ⊕ KemZ) (Two R KemV) z.Ans := call (R := Two R KemV) (.inr (.inl (.inl (.inr z))))
def safeK (z : UniformCell × Part) : Prog (Q ⊕ KemZ) (Two R KemV) z.2.Ans := call (R := Two R KemV) (.inr (.inl (.inr z)))
def ringK (z : UniformCell × Part) : Prog (Q ⊕ KemZ) (Two R KemV) z.2.Ans := call (R := Two R KemV) (.inr (.inr z))
def clip (y : Unit → Bytes) : Unit → Bytes := if (y ()).length ≤ 4096 then y else fun _ => []
def logged : (z : Counted.Call G) → (chain k p M d₁ d₃ d₄).σ → Prog (ManyKeys.Ask Unit ⊕ KemZ) (Two Asked KemV) (z.Reply × (chain k p M d₁ d₃ d₄).σ)
  | .prf key _ y i, s => if s.2.1 < 2 ^ 280 then (fun r => (r.1, s.1, s.2.1 + 1, r.2)) <$> peek ringK key y i s.2.2 else pure (Counted.chunk i 0, s)
  | z, s => (chain k p M d₁ d₃ d₄).host z s
@[reducible] def flat : Layer (Party G → Bytes) (Counted.Call.Reply (G := G)) Win (Unit → Bytes) Asked Bool :=
  { chain k p M d₁ d₃ d₄ with
    first := fun i => (chain k p M d₁ d₃ d₄).first (clip i)
    host := fun z s => if Counted.Kem.Call.passes z then (·, s) <$> answers oraK safeK s.1.2.2.1 z else logged k p M d₁ d₃ d₄ z s }
end
/-- The chain has the distribution of the solver. -/
def ChainLaw : Prop := ∀ M d₁ d₃ d₄ (A : Counted.Adversary G Win) n, k.Ok → Counted.width k ≤ 2 ^ 16 → M < 2 ^ 256 → n < 2 ^ 257 →
  Sends Counted.Call.isOra A M → (∀ i, Law.Calls (fun z => z.isOra ∧ ¬ Counted.Kem.Call.passes z) (A i) n) → ∀ i,
  Quantum.Same ((Solvers.kemSolver k Win p).run (Counted.onWire A) i) ((chain k p M d₁ d₃ d₄).run A i)
def FlatLaw : Prop := ∀ M d₁ d₃ d₄ (A : Counted.Adversary G Win) i, (i ()).length ≤ 4096 →
  Quantum.Same ((chain k p M d₁ d₃ d₄).run A i) ((flat k p M d₁ d₃ d₄).run A i)
end MoulinMajority.Adaptive.OnBytes.Code.Solver
