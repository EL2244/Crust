import ExactSeeds.Joined.Statement.Whole
import SeedEngine.Specified.Statement.Whole
/-! # The whole protocol on the engine as specified: the game

This is the game of `Joined.Statement.Whole`, with key generation and batches on the engine of `SeedEngine.Specified`. A *key* is a signing key, and a
*stored key* is a pair key or a seed. Stored keys come from the set-up on a KEM or from a dealer. In key generation and batches, salts are hashes of
fresh bytes, coins come from streams of `H'`, and replies to rounds are strings. Long streams are pages of `H'`, or they come from a cipher inside `F`.
Under each key one oracle gives the pages of first coins, of seeds of batches and of masks and blinds of runs. The forger calls `H'` in raw form, and it may
ask what time shows of a stream in key generation or in a batch.

**Still no instance of `specs/yedoma.md`.**
1. Key generation and each key have an oracle `H'` of their own, and the labels of `F` under a key hold its name. In the specification all share
   one `H'` and differ by digests, so an implementation needs them apart, or further terms for equal digests and equal keys of pages.
2. Runs follow `Shares.Statement.Parties`. Their names and chain come from a typed oracle apart from `H'`, which gives uniform coins, and their replies
   are typed. Their pads stand under labels apart from those of batches. One label holds all masks and blinds of an attempt, under the name of its batch
   and its index, where the specification hashes these two. All requests read these streams and the pads in one way, where the specification lets
   positions follow the request. Time shows nothing of runs.
3. The programs are those of `Prep.Statement.Program` and `KeyProgram`, and the headers of `Prep.Statement.Design` and `KeyProgram` say how they differ from
Algorithm 5 and from key generation. Codes by
   leaders (`f ≤ 3`) are out. Replies to Join and Verdict and all messages that parties send are typed.
4. A request for a run holds the message itself and names batches by whole digests. More messages count as signed than in `proofs/yedoma.md`
   (`Joined.Statement.Parties`). A key is named by its run, its seed and `t`.
5. The forger names what a salt hashes beside its fresh bytes. Each party keeps a memory for each key, and import is left out.
6. The list in the header of `SeedEngine.Specified.Statement.Whole` stands, with one admitted set-up among all holders.

**What stays ideal:** the agreement of all honest parties on the set-up that they admit, authentic KEM keys or an honest dealer on private and authentic links, the
random oracles with classical calls, uniform fresh bytes, memory that is never copied or rolled back, static corruption, and the circuits as
premises. `F` is a fixed function that calls no oracle, and three hashes of the set-up are fixed functions with finders of collisions. The limits in
`Joined.Statement.Parties`, `Claims` and `Keys` stand, but for streams and salts. -/
noncomputable section
namespace ExactSeeds.Joined.Specified
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setting (Call Hash)
open SeedEngine.Specified (Hashing Streaming Intake Top Joint Dealing salted stream clocked realStage above dealtFresh)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Look Wire Hedging Derive reorder hedged)

variable {Γ : Profile} {G : Engine Γ} (S : Suite Γ G)

/-! ## Pages, streams and strings -/

/-- For key generation, and for batches under each matrix: the forms of `H'`, the streams under keys, and the rule that puts own lists into a
string. The labels of runs are labels of other steps for the engine of batches, and only those of seeds have pages. The other labels of `own` and the keys
of `low` serve nothing. -/
structure Paging where
  Y₀ : Hashing S.E
  own : Streaming Y₀
  fill₀ : S.E.Fill
  Y : (A : Mat) → Hashing (S.J A).E
  low : (A : Mat) → Streaming (Y A)
  fill : (A : Mat) → (S.J A).E.Fill
  label : (A : Mat) → Use G ↪ (low A).Other
  read : (A : Mat) → (u : Use G) → (low A).long.Out (label A u) → u.Ans
  seeds : ∀ A u, ((low A).reach (.inr (label A u))).keys ≠ 0 → ∃ x U, u = .seed x U
  degree : Γ.f = S.E.f ∧ ∀ A, (S.J A).E.f = S.E.f

variable {S}
/-- The matrix of a key. -/
abbrev mat (kid : S.Kid) : Mat := S.K.expandA kid.2.1
/-- No program here has a private reply, so a string holds none. -/
def filling {E : SeedEngine.Setting} (fill : E.Fill) : Intake E := ⟨fun _ _ _ _ => [], fill⟩

namespace Paging
variable (Z : Paging S)
/-- The labels under a key, and the answers of `F`. -/
abbrev Label (A : Mat) := (Z.low A).short.Label
abbrev Short (A : Mat) : Z.Label A → Type := (Z.low A).short.Ans
/-- For the engine of key generation, all labels under keys are labels of other steps. It reads no pages for them. -/
def top : Streaming Z.Y₀ where
  Key := Z.own.Key
  Other := (kid : S.Kid) × Z.Label (mat kid)
  reach | .inl u => Z.own.reach (.inl u) | .inr _ => ⟨0, Fin.elim0, nofun⟩
  Plain | .inl u => Z.own.Plain (.inl u) | .inr x => Z.Short _ x.2
  plain | .inl _ | .inr _ => inferInstance
  plain' | .inl _ | .inr _ => inferInstance
  read := Z.own.read
  seeds := Z.own.seeds
  Shown := Z.own.Shown
  shown := Z.own.shown
/-- The stored key behind a name of the engine of batches. -/
def lift (A : Mat) : (S.J A).E.KeyName → S.E.KeyName :=
  let e := ((S.J A).holder.symm.trans S.holder).toEmbedding
  fun
  | .inl U => .inl ⟨U.1.map e, (card_map _).trans (U.2.trans (Z.degree.2 _))⟩
  | .inr (.inl a) => .inr (.inl (a.map e))
  | .inr (.inr B) => .inr (.inr (B.map e))
/-- The name of the key of a label of runs, and this label with the name. -/
def keyAt (A : Mat) (u : Use G) : (S.J A).E.KeyName := match u.key with
  | .inl U => .inl ⟨U.1.map (S.J A).holder.toEmbedding, (card_map _).trans (U.2.trans (Z.degree.1.trans (Z.degree.2 _).symm))⟩
  | .inr a => .inr (.inl (a.map (S.J A).holder))
abbrev spot (A : Mat) (u : Use G) : Z.Label A := .inr (Z.keyAt A u, Z.label A u)
instance (A : Mat) (u : Use G) : Fintype ((Z.low A).long.Out (Z.label A u)) := (Z.low A).long.out _
instance (A : Mat) (u : Use G) : Nonempty ((Z.low A).long.Out (Z.label A u)) := (Z.low A).long.out' _
end Paging

/-! ## The parties under a key -/

variable (Z : Paging S)
/-- The calls under a key: `H'` in raw form, the oracle of runs, a salt with what it hashes beside the fresh bytes, the asks of
`Joined.Statement.Parties`, and what time shows under a label in batch `b` of a party. Among the asks, the one for a salt is refused, and the one that names
streams names nothing and only lets parties draw salts. -/
inductive Under (A : Mat)
  | hash (z : (Z.Y A).Raw)
  | oracle (z : G.Hash)
  | draw (i : G.H) (z : (Z.Y A).Beside)
  | ask (x : (S.J A).Ask)
  | clock (i : G.H) (b : ℕ) (u : (S.J A).E.Use)
variable {Z}
@[reducible] def Under.Ans {A : Mat} : Under Z A → Type
  | .hash z => (Z.Y A).Ans z
  | .oracle z => z.Ans
  | .draw .. | .ask _ => (S.J A).Answer
  | .clock .. => Option (Z.low A).Shown
/-- A call under a key is taken. Calls of the oracles always are. -/
def Under.Taken (m : S.Memory) (C : Finset G.H) (kid : S.Kid) : Under Z (mat kid) → Prop
  | .hash _ | .oracle _ => True
  | .draw i _ | .clock i .. => m.keys i kid ≠ none
  | .ask x => m.Takes C kid (.inr x)
/-- The parties, the state of the engine, and the table of the oracle of runs. -/
abbrev Lodger (kid : S.Kid) := kid.J.State × kid.J.E.Real × ((z : G.Hash) → Option z.Ans)

section Store
variable (Z) {Q : Type} {R : Q → Type} (H : Bytes → Out) (C : Finset G.H) (kid : S.Kid)
  (hash : (z : (Z.Y (mat kid)).Raw) → Prog Q R ((Z.Y _).Ans z))
  (under : kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l))
/-- The engine as specified, the oracle of runs, and the streams of runs, whose pages come from the same `H'`. -/
def supplies (salt : Option (Z.Y (mat kid)).Beside) : (c : Needs kid) → kid.J.E.Real × ((z : G.Hash) → Option z.Ans) →
    Prog Q R (c.Ans × kid.J.E.Real × ((z : G.Hash) → Option z.Ans))
  | .inl (.inl (.fix _)), (s, T) => pure ((), { s with known := some fun _ => s.hid }, T)
  | .inl (.inl (.draw j)), (s, T) => salt.elim (pure (none, s, T)) fun z => (fun y => (y.1, y.2, T)) <$> salted hash j z s
  | .inl (.inl c), (s, T) => (fun y => (y.1, y.2, T)) <$> SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) hash under c s
  | .inl (.inr z), (s, T) => (fun y => (y.1, s, y.2)) <$> fetch G.uniform z T
  | .inr (i, u), w => (fun v => (Z.read _ u v, w)) <$> stream (Z.low _) hash under (kid.J.holder i) (Z.spot _ u)
/-- The parties under a key, where `hash` answers for `H'` and `under` for `F`. -/
def tenant (key : G.H → G.Wires) (x : Under Z (mat kid)) (w : Lodger kid) : Prog Q R (x.Ans × Lodger kid) :=
  let run (y : kid.J.Ask) (salt : Option (Z.Y (mat kid)).Beside) : Prog Q R (kid.J.Answer × Lodger kid) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> (asking H C kid key (.inr y) w.1).serve (supplies Z kid hash under salt) w.2
  match x with
  | .hash z => (·, w) <$> hash z
  | .oracle z => (fun y => (y.1, w.1, w.2.1, y.2)) <$> fetch G.uniform z w.2.2
  | .draw i z => run (.draw i) (some z)
  | .ask y => run y none
  | .clock i b u => (·, w) <$> (w.1.party i).books[b]?.elim (pure none) fun B =>
      clocked (Z.low _) (realStage w.2.1 (kid.J.holder i) B.run) (kid.J.holder i) u
        (stream (Z.low _) hash under (kid.J.holder i) (.inl u))
/-- All that runs under a key, with the table of its `H'`. -/
abbrev Store := Lodger kid × ((z : (Z.Y (mat kid)).Raw) → Option ((Z.Y _).Ans z))
def Store.start : Store Z kid := ((.start _, .first (Classical.arbitrary _), fun _ => none), fun _ => none)
/-- A call under a key, on the random oracle of this key. -/
def onStore (key : G.H → G.Wires) (x : Under Z (mat kid)) (w : Store Z kid) : Prog Q R (x.Ans × Store Z kid) :=
  let up := call (R := Two R (Z.Y (mat kid)).Ans)
  (fun y => (y.1.1, y.1.2, y.2)) <$> (tenant Z H C kid (fun z => up (.inr z)) (fun j l => (under j l).via fun c => up (.inl c))
    key x w.1).serve (keeps (Z.Y _).law) w.2
end Store

/-! ## The game -/

variable (Z) (P : SeedEngine.Setup.Setting) (B : Type) in
/-- The calls of the adversary: messages of the set-up and looks at set-ups that are not admitted, the admission of a stored run,
`H'` for key generation, its steps and their time, and calls under a key. -/
inductive Act
  | setup (c : B ⊕ P.Look)
  | admit (i : G.H) (m : P.Id)
  | hash (z : Z.Y₀.Raw)
  | draw (i : G.H) (z : P.Dg → Z.Y₀.Beside)
  | start (i : G.H) (x : S.E.Name)
  | join (i : G.H) (n : ℕ) (y : S.E.Mac)
  | round (i : G.H) (n : ℕ) (e : S.E.Str)
  | verdict (i : G.H) (n : ℕ) (y : S.E.Ver)
  | clock (i : G.H) (n : ℕ) (u : S.E.Use)
  | under (kid : S.Kid) (x : Under Z (mat kid))
variable {P : SeedEngine.Setup.Setting} {B : Type} (RB : B → Type)
@[reducible] def Act.Ans : Act Z P B → Type
  | .setup c => Two RB Look.Ans c
  | .admit .. => Unit
  | .hash z => Z.Y₀.Ans z
  | .clock .. => Option Z.own.Shown
  | .under _ x => Option x.Ans
  | _ => S.Answer
variable (Z P) in
abbrev Attacker := Prog (Act Z P B) (Act.Ans RB) (S.Kid × Bytes × Sig)
variable (Z P B) in
/-- The calls of set-up and engine. -/
abbrev Above := (B ⊕ P.Look) ⊕ Top Z.top P
abbrev Above.Ans : Above Z P B → Type := Two (Two RB Look.Ans) Top.Ans

section Parties
variable {RB} {Q τ : Type} {R : Q → Type}
/-- The steps of key generation make no call under a key, so this code never runs. -/
def idle (kid : S.Kid) (_ : G.H → G.Wires) : (x : kid.J.Calls) → τ → Prog Q R (kid.J.Answers x × τ)
  | .inl (.inl z), w => (·, w) <$> sample (Hash.law _ z)
  | .inl (.inr z), w => (·, w) <$> sample (G.uniform z)
  | .inr _, w => pure (.refused, w)
/-- The honest parties, with `up` for set-up and engine, and `below` for calls under a key. -/
def parties (up : (c : Above Z P B) → Prog Q R (c.Ans RB)) (C : Finset G.H)
    (below : (kid : S.Kid) → (G.H → G.Wires) → (x : Under Z (mat kid)) → τ → Prog Q R (x.Ans × τ))
    (c : Act Z P B) (s : S.Memory × τ) : Prog Q R (c.Ans RB × S.Memory × τ) :=
  let keys (x : S.Ask) := host (fun c => up (.inr (.run c))) C idle (.inr x) s
  match c with
  | .setup c => (·, s) <$> up (.inl c)
  | .admit i m => (·, s) <$> up (.inr (.admit (S.holder i) m))
  | .hash z => (·, s) <$> up (.inr (.hash z))
  | .draw i z => host (fun | .draw j => up (.inr (.draw j z)) | c => up (.inr (.run c))) C idle (.inr (.draw i)) s
  | .start i x => keys (.start i x)
  | .join i n y => keys (.join i n y)
  | .round i n e => keys (.round i n e)
  | .verdict i n y => keys (.verdict i n y)
  | .clock i n u => (·, s) <$> (s.1.runs i)[n]?.elim (pure none) fun y => up (.inr (.clock (S.holder i) y.1 u))
  | .under kid x => if x.Taken s.1 C kid then
      (fun y => (some y.1, s.1, y.2)) <$> below kid (fun i => (s.1.keys i kid).getD 0) x s.2 else pure (none, s)
end Parties

variable {RB}
/-- A party asks `F` for a label under its stored key. The fixed value stands for a refusal. -/
def streamed (kid : S.Kid) (j : kid.J.E.H) (l : Z.Label (mat kid)) : Joint Z.top P B RB (Z.Short _ l) :=
  (·.elim (Classical.arbitrary _) Prod.snd) <$> call (R := Above.Ans RB)
    (.inr (.stream (S.holder (kid.J.holder.symm j)) (Z.lift _ ((Z.low _).short.keyOf l)) ⟨kid, l⟩))
variable (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool)
/-- The forger with the parties of the signer, as an environment of set-up and engine. -/
def whole (A : Attacker Z P RB) : Joint Z.top P B RB Prop := do
  let ((kid, msg, σ), m, w) ← A.serve (parties call C fun kid key x (w : (kid : S.Kid) → Store Z kid) =>
      (fun y => (y.1, update w kid y.2)) <$> onStore Z H C kid (streamed kid) key x (w kid))
    (⟨0, fun _ => [], fun _ _ => none⟩, Store.start Z)
  pure (Wins H C cap strong m kid (w kid).1.1 msg σ)
variable (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn)
/-- The same with the engine as specified, as an environment of the set-up. -/
def keyed (A : Attacker Z P RB) : Prog (B ⊕ P.Look) (Two RB Look.Ans) Prop := above T S.X (filling Z.fill₀) F (whole H C cap strong A)
/-- **The game from the set-up on a KEM,** with salts and coins from fresh bytes. -/
def onKem {W : P.Wiring} (D : Hedging W) (A : Attacker Z P (Two (Wire.Ans (W := W)) (Derive.Ans D))) : ℝ :=
  hedged D ((keyed H C cap strong T F A).via (reorder D))
/-- **The game from a dealer.** -/
def onDealer (D : Dealing P) (A : Attacker Z P (Dealing.Post.Ans (D := D))) : ℝ := dealtFresh D (keyed H C cap strong T F A)
end ExactSeeds.Joined.Specified
