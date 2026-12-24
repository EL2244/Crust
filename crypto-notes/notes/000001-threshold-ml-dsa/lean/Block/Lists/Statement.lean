import Block.Signer.Statement
/-! # The coin of a block, counted by lists

This is the step on the coin in Lemmas F1, K3 and Q2 of `proofs/block-sessions-lifts.md`, and no more of them, joined to the ideal signer of
`Block.Signer`. The signer draws no public signs here. Honest parties toss them. Each vows to a piece, the adversary hands it a list of vows, and it
then shows its piece. A party may also fall, which shows its piece with no list. A list *reads* the piece of each honest party whose vow stands at its index, and
it *closes* when the last of these pieces shows. The signs of a block are the value of a random oracle `G` at the session and the total of a list that an honest
party holds. The adversary may hand each party another list, see all values and then pick the holder. So the reduction calls `coin` at each closing, once
for each total, and the caps on coins count the pairs of a session and a held list.

*Ideal, by the types.* A vow is a uniform string of 64 bytes, and a piece is drawn when it first shows, so vows hide perfectly. An entry of a list that is no honest
vow carries its value, so it is extracted and binds, also to its session and index. No term pays for this, where `proofs/adaptive-quantum-moulin-unaided.md` pays more for
the pads of commitments than for this step. A session has one parameter set, at most 128 parties and one block, whose secret signs the signer draws after
the holder is picked. One call of `G` gives all signs of a block.
*More than the protocol gives.* A block needs no echo and no pass: any holder of a closed list serves, also after all parties of the session fell. Falls are free.
*Less.* A party vows once in a session, on a kept key, and it holds only the list on which its piece first shows. That a pass of the echo leaves the total of such
a list, also among copies of a run, is Lemma 2 of `proofs/resets-moulin-unaided.md` and is built in here. The game refuses a new list past the cap of its set. No party
keeps this cap, and nothing is claimed past it.
*Left out.* All else of the models with falls, copies and repeated sources: a fall shows the piece alone, and the honest party of the signer stays honest. Also
real commitments, which `Block.Statement.Tossed` has for one coin in a session, the other uses of this toss, the engine, and what the headers of
`Block.Signer` leave out. At key set 4 the joined bounds have content for a cheap rule alone.

*The terms.* For classical calls the term is the `Q_h 2^-505` of Lemmas F1 and K3, with the calls of `G` and the vows counted apart. For calls in superposition
`proofs/adaptive-quantum-moulin-unaided.md` pays `x_toss² = 4 s Q_run 2^-512` for four tosses, where masses add over lists. Here each message is charged for 128
lists, which gives `s M 2^-505` for
this toss alone. The joined bound for such calls is on `μ`. The step to messages adds the cubic term of `Block.Signer`, which passes 1 near `2^170` calls at free depth,
and it is not claimed here. The term `x_pad²` of that file, for real commitments, is about `2^-81` at `2^180` calls in `2^64` layers, and passes 1 from `2^146`
layers on (computed from its formula). -/
noncomputable section
namespace BlockLists
open Common Moulin Classical Function BlockSigner
open IdealSigner (Oracle Output Fresh)
open MoulinTracked.Signer (bound)

/-! ## The toss -/
abbrev Party := Fin 128
@[irreducible] def pieces : ℕ := 2 ^ 512
instance : NeZero pieces := ⟨by unfold pieces; positivity⟩
/-- A piece, a number modulo `2^512`. -/
abbrev Piece := ZMod pieces
/-- An input of `G`: a session and a total. -/
abbrev Cell := ℕ × Piece
/-- A list names a vow at some indices, with the value that counts if this is not the vow of the honest party there. -/
abbrev Entries := Party → Option (Dig × Piece)
/-- Whether the key is kept; by session the parameter set, the honest vows, the pieces shown and the lists held; the number of distinct lists held at each set; and the
sessions that made their block. -/
structure Toss where
  (kept : Prop) (set : ℕ → Option Params) (vowed : ℕ → Party → Option Dig) (shown : ℕ → Party → Option Piece)
  (held : ℕ → Party → Option Entries) (count : Params → ℕ) (used : Set ℕ)
namespace Toss
def empty : Toss := ⟨False, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ => none, fun _ => 0, ∅⟩
variable (τ : Toss) (sid : ℕ) (j : Party) (L : Entries)
def kind : Params := (τ.set sid).getD .first
/-- The list reads the piece of the honest party `j`. -/
def Reads : Prop := ∃ c ∈ τ.vowed sid j, (L j).map Prod.fst = some c
/-- The total, once all pieces that the list reads have shown. -/
def total : Option Piece := if ∀ i, τ.Reads sid i L → (τ.shown sid i).isSome then
  some (∑ i, if τ.Reads sid i L then (τ.shown sid i).getD 0 else (L i).elim 0 Prod.snd) else none
/-- The inputs of `G` for the held lists that read the piece of `j` and have a total. -/
def closing : List Cell := (List.finRange 128).filterMap fun i => (τ.held sid i).bind fun L =>
  if τ.Reads sid j L then (τ.total sid L).map (sid, ·) else none
def Vows (D : KeySet) (k : Params) : Prop := τ.kept ∧ k ∈ D.sets ∧ (∀ k' ∈ τ.set sid, k' = k) ∧ τ.vowed sid j = none
def Hides : Prop := (τ.vowed sid j).isSome ∧ τ.shown sid j = none
def Held : Prop := ∃ i, τ.held sid i = some L
/-- A party takes a list only with its own vow in it and before its piece shows. A list that is new in the session must fit the cap of the set. -/
def Holds (C : Caps) : Prop := τ.Hides sid j ∧ τ.Reads sid j L ∧ (τ.Held sid L ∨ τ.count (τ.kind sid) < C.coins (τ.kind sid))
def vow (k : Params) (c : Dig) : Toss := { τ with set := update τ.set sid k, vowed := update τ.vowed sid (update (τ.vowed sid) j c) }
def hold : Toss := { τ with
  held := update τ.held sid (update (τ.held sid) j L)
  count := update τ.count (τ.kind sid) (τ.count (τ.kind sid) + if τ.Held sid L then 0 else 1) }
def reveal (x : Piece) : Toss := { τ with shown := update τ.shown sid (update (τ.shown sid) j x) }
/-- The total on which the holder `j` may start the block of the session. -/
def ready : Option Piece := if sid ∈ τ.used then none else (τ.held sid j).bind (τ.total sid)
end Toss

/-- The calls of the signer but `coin` and `block`, the oracle `G`, the steps of the toss, and the block on the list of the holder `j`. -/
inductive Call
  | sign (x : BlockSigner.Call) | G (x : Cell) | vow (sid : ℕ) (k : Params) (j : Party) | hold (sid : ℕ) (j : Party) (L : Entries)
  | fall (sid : ℕ) (j : Party) | block (sid : ℕ) (j : Party) (file : Bytes) (a : Slot → Vec 5 Fp × Vec 6 Fp)
abbrev Call.Reply : Call → Type
  | sign x => x.Reply | G _ => Signs | vow .. => Option Dig | hold .. | fall .. => Option Piece | block .. => Option (Slot → Pair)
def Call.isOracle : Call → Bool | sign x => x.isOracle | G _ => true | _ => false
def Call.isG : Call → Bool | G _ => true | _ => false
def Call.isVow : Call → Bool | vow .. => true | _ => false
abbrev Adversary := Unit → Prog Call Call.Reply Output
/-- What the code of the toss asks of the side below it. `close` reports the lists that close, and `make` makes the block at an input of `G`. -/
inductive Ask
  | sign (x : BlockSigner.Call) | G (x : Cell) | close (k : Params) (l : List Cell)
  | make (k : Params) (x : Cell) (file : Bytes) (a : Slot → Vec 5 Fp × Vec 6 Fp)
abbrev Ask.Reply : Ask → Type | sign x => x.Reply | G _ => Signs | close .. => Unit | make .. => Option (Slot → Pair)
/-- The piece of `j` shows. -/
def showing (τ : Toss) (sid : ℕ) (j : Party) : Prog Ask Ask.Reply (Option Piece × Toss) := do
  let x ← sample (unif Piece); let τ := τ.reveal sid j x
  call (Ask.close (τ.kind sid) (τ.closing sid j)); pure (some x, τ)
variable (F : Form) (D : KeySet) (R : Rule) (C : Caps)
/-- The code of the toss, which the game and the reduction share. -/
def toss : (x : Call) → Toss → Prog Ask Ask.Reply (x.Reply × Toss)
  | .sign (.coin _), τ | .sign (.block ..), τ => pure (none, τ)
  | .sign .publish, τ => (fun r => (r, { τ with kept := τ.kept ∨ ∃ y ∈ r, Kept y.1 y.2 })) <$> call (Ask.sign .publish)
  | .sign x, τ => (·, τ) <$> call (Ask.sign x)
  | .G x, τ => (·, τ) <$> call (Ask.G x)
  | .vow sid k j, τ => if τ.Vows sid j D k then (fun c => (some c, τ.vow sid j k c)) <$> sample (unif Dig) else pure (none, τ)
  | .hold sid j L, τ => if τ.Holds sid j L C then showing (τ.hold sid j L) sid j else pure (none, τ)
  | .fall sid j, τ => if τ.Hides sid j then showing τ sid j else pure (none, τ)
  | .block sid j file a, τ => (τ.ready sid j).elim (pure (none, τ)) fun m =>
      (·, { τ with used := insert sid τ.used }) <$> call (Ask.make (τ.kind sid) (sid, m) file a)

/-- The toss, with the side below it answered by `below`. -/
def stacked {Z σ : Type} {V : Z → Type} (below : (y : Ask) → σ → Prog Z V (y.Reply × σ)) (x : Call) (u : Toss × σ) : Prog Z V (x.Reply × Toss × σ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (toss D C x u.1).serve below u.2

/-! ## The game and the reduction -/
/-- The signer names a block by its session, its total and its set. -/
def nameOf (k : Params) (x : Cell) : Name := (x.1.pair x.2.val, k)
/-- The key, the signer's state and the book of releases. -/
abbrev Whole := Pair × State × Book
abbrev Hashes := Prog (Oracle ⊕ Cell) (Two Oracle.Answer fun _ => Signs)
def signer (x : BlockSigner.Call) (u : Whole) : Hashes (x.Reply × Whole) :=
  ((fun y => (y.1, u.1, y.2, u.2.2.note y.2.log.head? x y.1)) <$> answer D R C u.1 x u.2.1).via fun z => call (Sum.inl z)
/-- In the game `G` is a random oracle, a closing does nothing, and a block takes its signs from `G`. -/
def real : (y : Ask) → Whole → Hashes (y.Reply × Whole)
  | .sign x, u => signer D R C x u
  | .G x, u => (·, u) <$> call (Sum.inr x)
  | .close .., u => pure ((), u)
  | .make k x file a, u => do
    let p ← call (Sum.inr x)
    signer D R C (.block (nameOf k x) file a) (u.1, { u.2.1 with coins := [(nameOf k x, p)] }, u.2.2)
/-- The signing game or the late game, on tossed signs. -/
def game (new : Fresh) : Game Unit Call.Reply Output :=
  Game.on (laws Oracle.law fun _ => unif Signs) ((fun s => ((), Toss.empty, s, State.empty, Book.empty)) <$> sample Stock.key)
    (stacked D C (real D R C)) fun o u => (wins (call <| Oracle.hash ·) new o
      (match F with | .signing => u.2.2.1 | .late => { u.2.2.1 with log := u.2.2.2.released })).via fun z => call (Sum.inl z)
/-- The values that the reduction wrote into `G`. -/
abbrev Written := Cell → Option Signs
abbrev Below := Prog (BlockSigner.Call ⊕ Cell) (Two BlockSigner.Call.Reply fun _ => Signs)
/-- One coin for each input that is not yet written, up to `n` written inputs. -/
def coins (n : ℕ) (k : Params) : List Cell → Written → Below Written
  | [], W => pure W
  | x :: l, W => if W x = none ∧ {y | W y ≠ none}.encard < n then
      call (Sum.inl (.coin (nameOf k x))) >>= fun p => coins n k l (update W x p) else coins n k l W
/-- The reduction plays `G`, calls `coin` at each closing and passes all else on to the ideal signer. -/
def simulated (n : ℕ) : (y : Ask) → Written → Below (y.Reply × Written)
  | .sign x, W => (·, W) <$> call (Sum.inl x)
  | .G x, W => (·, W) <$> (W x).elim (call (Sum.inr x)) pure
  | .close k l, W => ((), ·) <$> coins n k l W
  | .make k x file a, W => (·, W) <$> call (Sum.inl (BlockSigner.Call.block (nameOf k x) file a))
def reduction : Layer Unit Call.Reply Output Unit BlockSigner.Call.Reply Output where
  σ := Toss × Written
  Z := Cell
  V _ := Signs
  ν _ := unif Signs
  first _ := pure ((), .empty, fun _ => none)
  host := stacked D C (simulated (C.blocks D))
  last o _ := pure o
/-- What it reads to answer an oracle call. -/
def reading (W : Written) : (x : Call) → Below x.Reply
  | .sign x => call (Sum.inl x) | .G x => (W x).elim (call (Sum.inr x)) pure
  | .vow .. | .hold .. | .fall .. | .block .. => pure none

/-! ## The claims -/
/-- **Classical calls.** An adversary with `q` calls of `G` and `v` vows gives a caller of the ideal signer, whose caps on coins are the caps on held lists. -/
def Counted : Prop := ∀ (F : Form) D R C new (A : Adversary) (q v : ℕ), Law.Calls Call.isG (A ()) q → Law.Calls Call.isVow (A ()) v →
  (game F D R C new).chance A ≤ (F.game D R C new).chance ((reduction D C).run A) + (q + v) / 2 ^ 505
/-- The charge for writing `G` anew, for `s` calls and `M` messages. -/
def rewritten (s M : ℕ) : ℝ := s * M / 2 ^ 505
/-- **Calls in superposition**: `n` of them in `d` layers, of all oracles, with `h` classical calls and `M` messages. -/
def Superposed : Prop := ∀ (F : Form) D R C new (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M,
  A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → let e := rewritten (n + h + M + 2) M
  (game F D R C new).chance A.shadow ≤ (√((F.game D R C new).chance ((reduction D C).run A.shadow) + e) + √e) ^ 2 + M / 2 ^ 505
/-- **The reduction keeps the count of oracle calls** and sends at most 128 messages for each message. -/
def Counts : Prop := ∀ D C (A : Adversary) n M, (∀ i, Law.Calls Call.isOracle (A i) n) → Sends Call.isOracle A M →
  (∀ i, Law.Calls BlockSigner.Call.isOracle ((reduction D C).run A i) n) ∧ Sends BlockSigner.Call.isOracle ((reduction D C).run A) (128 * M)
/-- A simulator `L` of `Block.Signer` around the reduction answers each oracle call by at most one call, which is two as circuits for a call in
superposition, and makes `129 · 64` calls for each message. It reads both tables in superposition. The table for `G` has at most `n_b` entries of about `2^26` bits,
so `2^78` bits at `2^52` lists, and the cost of reading it is not counted. -/
def Light {β : Type} (L : Layer Unit BlockSigner.Call.Reply Output IdealSigner.Instance (fun _ : Bytes => Out) β)
    (data : L.σ → (IdealSigner.Instance × LateSeed) × IdealSigner.Table)
    (ans : (IdealSigner.Instance × LateSeed) × IdealSigner.Table → (x : BlockSigner.Call) → Prog (Bytes ⊕ L.Z) (Two (fun _ => Out) L.V) x.Reply) : Prop :=
  Hop.Reduction ((reduction D C).comp L) Call.isOracle (fun _ => true) (fun A => L.run ((reduction D C).run A)) (fun u => (u.1.2, data u.2))
    (fun d => {x | d.1 x ≠ none}.encard ≤ C.blocks D ∧ {x | d.2.2 x ≠ none}.encard ≤ (16 * C.attempts : ℕ))
    (fun d x => (reading d.1 x).via (Hop.readsBoth ans d.2)) [Signs, Out, Mat, Weights] 1 (129 * 64) 2
def Lights {β : Type} (last : Last β) : Prop :=
  Light D C (BlockSigner.reduction D R C last) (fun u => (u.1, u.2.2)) BlockSigner.reading ∧
  Light D C (lateReduction D R C last) (fun u => (u.1, u.2.1.2)) BlockSigner.reading
/-- **The solvers make few calls.** -/
def Cheap : Prop := ∀ D R C, Lights D R C lastForgery ∧ Lights D R C lastKey ∧ Lights D R C lastVerdict ∧ Lights D R C lastUnwritten ∧
  Lights D R C lastTarget
/-- The bound of Theorem A′ on `μ`, for the caller `B` with the gains `v` and `M` messages, at the better of both endings. -/
def ending (B : BlockSigner.Adversary) (ρ : Rate) (α : ℝ) (v : Gains) (M : ℕ) : ℝ :=
  let b (Y : ℝ) := bound (ρ.loss (C.blocks D) C.attempts) C.resharings α (F.price D Y)
  min (b (toLattices F D R C B)) (b (toForgery F D R C B + v.search 1 (64 * (M + 2)) (1 / 2 ^ 512)))
/-- **Joined with Theorem A′**, where `n_b` sums the caps on held lists: classical calls on `μ` and on messages, and calls in superposition on `μ`. -/
def Secure : Prop := ∀ F D R C α, ∀ ρ ∈ KeySet.rates D, 238 * C.blocks D ≤ 2 ^ 69 → C.attempts ≤ 2 ^ 60 → 1 < α → α ≤ 2 ^ 16 →
  (∀ (A : Adversary) n M, (∀ i, Law.Calls Call.isOracle (A i) n) → Sends Call.isOracle A M → n + 128 * M ≤ 2 ^ 256 →
    let y := ending F D R C ((reduction D C).run A) ρ α (.counted n) (128 * M) + (n + M) / 2 ^ 505
    (game F D R C .mu).chance A ≤ y ∧ (game F D R C .message).chance A ≤ y + (n + 64 * (128 * M + 2)) ^ 2 / 2 ^ 513) ∧
  ∀ (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M, A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M →
    n + h + 128 * M ≤ 2 ^ 256 → let e := rewritten (n + h + M + 2) M
    (game F D R C .mu).chance A.shadow ≤
      (√(ending F D R C ((reduction D C).run A.shadow) ρ α (.quantum n d h) (128 * M) + e) + √e) ^ 2 + M / 2 ^ 505
/-- The figures of `BlockSigner.InNumbers` on tossed signs, at `2^180` calls and `2^64` messages. -/
def InNumbers (D : KeySet) (N : ℕ) (k p : ℝ) (E : ℕ) : Prop := ∀ (F : Form) R C (A : Quantum.Attacker Unit Call Call.Reply Output) n d h M,
  238 * C.blocks D ≤ N → C.attempts ≤ 2 ^ 60 → C.resharings ≤ 2 ^ 22 → A.Caps Call.isOracle 1 n d h → Sends Call.isOracle A.shadow M → d ≤ n →
  n + h + 64 * (128 * M + 2) ≤ 2 ^ 180 → M ≤ 2 ^ 64 → let B := (reduction D C).run A.shadow
  ∀ Y ∈ [toForgery F D R C B + 1 / 2 ^ 148, toLattices F D R C B + 1 / 2 ^ 199],
    (game F D R C .mu).chance A.shadow ≤ 1.000001 * (F.factor D * k * Y ^ p + 1.05 / 2 ^ E) + 1 / 2 ^ 239
/-- **The joined figures**, at `2^52` and `2^56` held lists. -/
def Figure : Prop := (∀ D ∈ [KeySet.four, .five], InNumbers D (2 ^ 60) 1.06 0.9991 130 ∧ InNumbers D (2 ^ 64) 1.24 0.9982 131) ∧
  InNumbers .six (2 ^ 60) 1.09 0.999 128 ∧ InNumbers .six (2 ^ 64) 1.37 0.9976 130
/-- **The terms of this step.** At `2^180` calls the classical term is at most `2^-325`. At `2^180` calls and `2^64` messages the step in superposition costs a factor
`1 + 2^-20` and `2^-239`. -/
def Small : Prop := (∀ q v : ℕ, q + v ≤ 2 ^ 180 → (q + v : ℝ) / 2 ^ 505 ≤ 1 / 2 ^ 325) ∧
  ∀ (s M : ℕ) (y : ℝ), s ≤ 2 ^ 180 → M ≤ 2 ^ 64 → 0 ≤ y →
    (√(y + rewritten s M) + √(rewritten s M)) ^ 2 + M / 2 ^ 505 ≤ (1 + 1 / 2 ^ 20) * y + 1 / 2 ^ 239
end BlockLists
