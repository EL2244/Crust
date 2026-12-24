import RobustTables.Statement.Coded.Sworn.Calls
import Common.Tools.Same

/-! # Robust Frazil with accounts, signatures and pair keys, on finite data: the game and the claims

`Sworn/Game` counts no work, and its summaries, parts, named points and known streams are functions. So a short adversary can make the game and the reductions decide equality of functions.
This file writes a class of adversaries that cannot. It is narrower than the class that `Sworn/Game` describes. Each call is finite data with a code (`Calls`), each digest reads this data, each
test and step runs on lists (`Forms`), and streams are read label by label. The short path is `Brief`, `deed`, `sworn`, `unsworn` and `decoding`. The code is that of `Sworn/Game` but for the
data, and all its lists of limits stand but for the paragraph on where the terms have content.

**The class.** A summary lists its rows and parts in any order and form, and two lists with one meaning have two digests, as two strings of bytes have in
proofs/frazil-robust.md, *the text* from here on. Honest parties write the
tidy form. The known streams are a random table, which the adversary and the holders read, with a list of values over it that the adversary names once. This list stands for labels that it
read before it fixed its seeds. Moves of `Parties` are bare (`Codes`), and replies are finite data too (`Replies`).

**Less for the adversary than in `Sworn/Game`.**
* A free wire is a sum of rules (`Codes`) on the key, the pair keys and the secrets of the sources. It reads no named point. It stands in for the descriptions of the text, which read
  pieces of seeds that this model does not have.
* Named points of masks of sketches are one set of points for all disputes, and a list of other points for listed disputes. The adversary names them once, before the first account or
  answer. In the text these masks come from seeds under a label that holds the dispute, so their points are new in each dispute. A later dispute holds fresh coins and cannot be listed
  ahead. Lemma 3 of proofs/tables-forms-steps.md closes this gap outside Lean, under its rule on summaries, with a wrapper that names zero on all masks and adds
  the known offset to each answer. It costs one more move for each dispute that step 4 or (D3) reads and for each `C(3f - 1, f)` calls on known seeds, and among
  four holders with no cheater also terms for collisions and forgeries. Points by a cheap rule, such as the parity of the height, are outside the class.
* Rows are written out. The text lets a profile name rows by a short code (step 3 of an account in proofs/exact-robust.md). Such a summary enters the class
  through its expansion alone, whose length counts as its length. If two strings
  have one expansion, a multiple by zero in `more` carries the string.
* Known streams are uniform off the list. Streams that follow a rule at all labels are not covered. Such are zero streams, equal pieces for two sets, and the outputs of a fixed function
  under known seeds, which is the reading of (P2′) with a pseudorandom function. A listed label is written with the pieces of all sets.
* A call of the table of known streams counts as a call of an oracle, and gives the pieces of all sets under its label.

**The proof.** `decoded` turns an adversary on data into one of `Sworn/Game`. It draws the whole table of known streams and forms functions, but it serves the proof alone. The forgers against
signatures run `sworn` of this file, and the reduction to the lattice problems runs `unsworn` of this file. `SwornSim` is not stated again on data.

**Where the terms have content.** No step is counted and no length of a call is capped, so no claim bounds the work of a reduction. The claims give one-to-one codes for all calls, for replies
if the keys of the scheme have codes, and for the keys that `CodedKeys` and `CodedInputs` list. They give tests and steps on lists that do not grow, rules whose values stay short if their cells
are short, and counted reads of streams. Let `n` be the length of all calls and of the final output, written out with no sharing. No claim reads `n`, and the counts of calls do not bound it,
since one move may have any length. The remarks on work take this rule.
* Each function in a state is kept as a table on the keys that calls have named. So is each list that is searched, such as `Book.signed` of the service and the lists of `Names` and `reads`.
* Each value on a finite index set is written out when it is stored.
* A restart raises a counter, in place of a pass over all marks. Folds run on arrays, and form the products of block counts once.

As written, `Book.leave` takes `3^m` steps after `m` calls, `Said.next` and `part` repeat earlier work, long folds are cubic, and `2^119` signatures with `2^119` answers take `2^238`
comparisons. Under the rule the work is polynomial in `n`, by reading `deed`, `real`, `ideal`, `trueWorld`, and `move` of `Parties` with `Book.step` and the vault, which the forgers against
signatures run too. This alone gives no content at `2^128` calls and `2^120` moves. With functions alone kept as tables, scans limit the content to about `2^80` moves. Under the whole rule
too, with no cap on bytes, it ends at one summary of about `2^90` bits, or at `2^120` summaries of about `2^30`, against `2^192` steps. These figures are by hand and rough. They count an operation in a
ring as one step, though an element has 256 to 4,352 bits.

The layers below `Parties` are those of `Layers`, and are not written again on lists. The top one, `ahead`, gets bare moves alone. The layers add named points, moves of centres and the ideal
Commit themselves. By reading, they test none of them for equality, and their tables have keys with codes. The remarks of `MoulinTables/Statement/Simulator` and `Sampled` on exact draws stand, and
the search in `Notes.masks` runs over at most 16 positions.

The maps of the profile must be cheap: `batch`, `items`, `crew`, the panels, `rank`, all maps of `Rings`, `emb`, `in₁`, `in₂`, `code`, `blocks`, `pair`, `node`, `away`, the scheme for claims, the
`Letters`, inverses and the test for units in the rings, uniform draws on rings and digests, and the sampler with its moves. Cheap maps have short values, so batches, signed texts and
`Letters` must be short. `wide`, `deep` and the index sets `A` and `B` of coins must be small. No premise of a claim says this. `Witness/Coded/Met` has an instance with texts of fixed
length and numbers under the size of each ring. It states no size for the ring of words and the rings in it, and no bound for signatures. No witness shows cheap maps. The order of entries on
sets, pairs and owners is a choice of Lean and no map of the profile. It is fixed before the key and the oracles, and among 25 holders it orders 1,081,575 sets,
so a reduction may hold it as a table. No claim counts work. The calls of the forgers to the
oracles are not counted, and the terms for signatures get no figure. They stand at `m` signatures, or at the count of `CodedSigns`, where the targets of ML-DSA allow `2^64`.

**The work,** as remarks by hand under the rule, among 25 holders beside 8, at two levels and no input, on the rings that the witnesses build (4,352 bits for an element of the ring of words).
* A new label of masks draws `4 (2 wide + 15 deep + 1)` elements for each of 1,081,575 sets, which is `2^27` elements or `2^37.3` bits. A real call reads one set, `2^17.3` bits. So `2^128` calls
  of the table of known streams make the simulator draw up to `2^165` bits. This is about `2^10` times the `2^155` gates of `2^136.8` calls of the hash at `2^18` gates each. A table by label and
  set is not written. An answer reads the table once for each listed label, so `2^120` corrupt summaries of `2^23` bits draw over `2^170` bits.
* An answer on a summary of `s` bits reads up to `s` labels and takes the simulator up to about `2^28 s + 2^11 s²` operations in the rings. Levels of one block keep the whole vector, so the
  square is met. The text refuses a summary over the caps of the profile on rows, positions and bytes (step 4 of an account in proofs/exact-robust.md).
  `answering` caps rows, disputes and the blocks of a level alone, so by this formula one
  summary of `2^91` bits may cost up to `2^193` operations. Under a cap of `b` bits for a summary, the squares sum to at most `b n` over all answers. For `2^120` honest summaries of (A2), of
  `2^23` bits each, the formula gives `2^177` operations, and a closer count gives about `2^150`.
* The forgers against signatures get no figure. They also sum `2^28` pieces for each attempt that a summary lists.
* The tidy form of the largest honest statement takes about `2^30` comparisons of wires.
* Honest calls are long, since they write out what the text gets from seeds and digests. A call for a nonce has over `2^29` bits, and about `2^32` on random pieces, so `n` is `2^97` at `2^65`
  attempts. The pieces under a label of masks, as a reply or as a listed value, have `2^37` bits, and a listed dispute has `2^27`. The wire of a mask holds its whole dispute, about `2^22`
  bits, so an honest statement of (D2) has about `2^27`. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting holding only veil Mask)
open Adaptive.Records (Scheme)
open Common.Negacyclic (mul conj)
open Cost (Data Val)
open Cost.Data (code)
namespace Coded.Sworn
open Firm Firm.Ledger
variable {p : Profile} {X : Firm p} [X.Letters] {Y : X.Ledger} [Y.Letters] {C : Finset p.Party}
set_option synthInstance.maxSize 2048

/-! ## What parties and simulator share -/
variable (C' : Finset p.Party)
def Names.side (n : Names Y C) : X.Side := ⟨n.pair, fun d => (n.listed.lookup d).getD n.mask⟩
/-- The labels of the masks that a summary reads. -/
def Brief.labels (s : Brief Y C) : List (p.Party × Y.Dg) := (s.prover, s.st) :: [Ring.key, .wide, .lane, .word].flatMap fun c => (s.more c).map fun x => (x.2.1, x.2.2.1)
/-- The value of the free wire. -/
def Brief.value (s : Brief Y C) (c : Ring) (W : X.World) : Y.carrier c := ((s.free c).1.map fun y => y.1 * ((y.2.eval (Cell.read W) : ℤ) : Y.carrier c)).sum
/-- The points of `Δ`, of the further wires and of the known part of the veil, from the known masks `k`, the known veil `ω` and the hidden masks `w`. -/
def Brief.points (s : Brief Y C) (k : p.Party × Y.Dg → Pieces (Y.accounting C)) (ω : Veil (Y.accounting C)) (W : X.World)
    (w : p.Party × Y.Dg → Pieces (Y.accounting C)) (g : p.Party) (c : Ring) : Y.carrier c :=
  let μ (z : p.Party × Y.Dg) (n : ℕ) := maskAt (holding p.f C)ᶜ (k z) n g c + maskAt (holding p.f C) (w z) n g c
  delta (G := (Y.accounting C).toChecks) s.claim s.talk c (W.hand C' Y.away Y.toWords g c, μ (s.prover, s.st) (s.claim c).small) +
    ((s.more c).map fun x => x.1 * μ (x.2.1, x.2.2.1) 0 x.2.2.2).sum + (Y.points c).fill (Y.base c) C' (s.value c W) (s.free c).2 g +
    veil (Y.points c) (Y.base c) s.prover (only (holding p.f C)ᶜ (ω c)) g
variable (Y C) in
structure Oath where
  fixed : Option (Names Y C) := none
  proved : p.Party → X.Fore ⊕ X.Aft → Option (Option (Said Y C × Option Y.Γ.Sig)) := fun _ _ => none
variable (Y C) in
/-- The ports of `Sworn/Game`, and the table of known streams. -/
structure Ports (Q : Type) (A : Q → Type) where
  (early : (z : X.Early) → Prog Q A z.Val) (late : (z : X.Late) → Prog Q A z.Val) (extra : (z : Extra Y C) → Prog Q A z.Val) (known : (z : Label Y C) → Prog Q A z.Val)
  (world : X.Sources → X.Side → Prog Q A X.World) (told : p.Party → X.Fore ⊕ X.Aft → Prog Q A Prop) (holds : p.Party → Name → p.Party → Prog Q A Prop)
variable (Y C) in
abbrev Over (Q : Type) (A : Q → Type) :=
  Prog ((Q ⊕ Y.Γ.Call p.N) ⊕ Act (Y.accounting C) X.WireOf) (Two (Two A (Scheme.Call.Reply Y.Γ p.N)) Act.Ans)
section Steps
variable {Q : Type} {A : Q → Type} (E : Ports Y C Q A) (F : X.Front) (O : Oath Y C)
def port {α : Type} (x : Prog Q A α) : Over Y C Q A α := lift (lift x)
def service (x : Y.Γ.Call p.N) : Over Y C Q A x.Reply := lift (own (V := Scheme.Call.Reply Y.Γ p.N) x)
def act (x : Act (Y.accounting C) X.WireOf) : Over Y C Q A x.Ans := own (V := Act.Ans) x
/-- The known masks and the known veil under a label: the listed value, or a read of the table. -/
def masksAt (n : Names Y C) (z : p.Party × Y.Dg) : Prog Q A (Pieces (Y.accounting C)) := (n.masks.lookup z).elim (E.known (.inl z)) pure
def veilAt (n : Names Y C) (z : p.Party × Y.Sm) : Prog Q A (Veil (Y.accounting C)) := (n.veils.lookup z).elim (E.known (.inr z)) pure
def proving (j : p.Party) (c : X.Fore ⊕ X.Aft) : Over Y C Q A (Option (Said Y C × Option Y.Γ.Sig) × Oath Y C) :=
  O.fixed.elim (pure (none, O)) fun n => (O.proved j c).elim (if j ∈ C then pure (none, O) else do
    if ← port (E.told j c) then do
      let W ← port (E.world (sourcesOf c) n.side); let S ← port (statement E.early E.late F j c); let st : Y.Dg ← port (E.extra (.inl (.name j c)))
      let k ← port (masksAt E n (j, st))
      let t : Option (Said Y C) ← act (.prove j st S fun l r => (W.hand C' Y.away Y.toWords l r, maskAt (holding p.f C)ᶜ k (S r).small l r))
      let r ← t.elim (pure none) fun t => do
        let sm : Y.Sm ← port (E.extra (.inl (.summary ⟨j, sourcesOf c, st, S, t, fun _ => [], fun _ => ([], 0)⟩)))
        (fun σ : Option Y.Γ.Sig => some (t, σ)) <$> service (.sign j (Y.code (.summary j sm)))
      pure (r, { O with proved := update O.proved j (update (O.proved j) c (some r)) })
    else pure (none, O)) fun r => pure (r, O)
def answering (l : p.Party) (s : Brief Y C) (σ : Y.Γ.Sig) : Over Y C Q A (Option ((c : Ring) → Y.carrier c)) := O.fixed.elim (pure none) fun n =>
  if l ∉ C ∧ Y.Stands F s.sources ∧ (∀ c, (s.claim c).ok Y.cap) ∧ s.talk.length = depth (G := (Y.accounting C).toChecks) s.claim + 2 then do
    let sm : Y.Sm ← port (E.extra (.inl (.summary s)))
    if ← service (.check s.prover (Y.code (.summary s.prover sm)) σ) then do
      let W ← port (E.world s.sources n.side); let k ← port (reads (G := Y.accounting C) (masksAt E n) s.labels); let ω ← port (veilAt E n (s.prover, sm))
      some <$> act (.answer s.prover sm l s.labels (s.points C' k ω W))
    else pure none
  else pure none
def signing (j l : p.Party) (d : X.Dispute) (mine : X.Opens) (ψ : p.Party → X.Both) : Over Y C Q A (Option Y.Γ.Sig) := if j ∈ C then pure none else do
  if (← port (E.told j (.inr (.row d mine ψ)))) ∧ (← port (E.holds j d.view.list.coin l)) then do
    let D : Y.Dg ← port (E.extra (.inl (.sketch s(j, l) d))); service (.sign j (Y.code (.sketch j D (ψ l))))
  else pure none
def pointing (strict : Prop) (g j l : p.Party) (d : X.Dispute) (ψ ψ' : X.Both) (σ σ' : Y.Γ.Sig) : Over Y C Q A (Option (X.R.K × X.Both)) :=
  O.fixed.elim (pure none) fun n => if g ∉ C ∧ j ≠ l ∧ ψ ≠ ψ' then do
    let D : Y.Dg ← port (E.extra (.inl (.sketch s(j, l) d)))
    if (← service (.check j (Y.code (.sketch j D ψ)) σ)) ∧ (← service (.check l (Y.code (.sketch l D ψ')) σ')) ∧ (strict → Meets C s(j, l)) then
      (fun W => let h := W.hand C' Y.away Y.toWords g
        some (h .key (.pair s(j, l)), h .key (.mask d s(j, l) none), h .wide (.mask d s(j, l) none))) <$> port (E.world ⟨[], [d]⟩ n.side)
    else pure none
  else pure none
def deed (strict : Prop) : (x : Deed Y C) → Over Y C Q A (x.Reply × Oath Y C)
  | .move .. => pure (none, O)
  | .ask z => (·, O) <$> port (E.extra (.inl z))
  | .known z => (·, O) <$> port (E.known z)
  | .pairs => (fun k : Sym2 p.Party → X.R.K => (fun e => if Meets C e then k e else 0, O)) <$> port (E.extra (.inr ()))
  | .keys => (·, O) <$> service .keys
  | .secret j => if j ∈ C then (fun k => (some k, O)) <$> service (.show j) else pure (none, O)
  | .fix n => pure ((), { O with fixed := some (O.fixed.getD n) })
  | .prove j c => proving C' E F O j c
  | .answer l s σ => (·, O) <$> answering C' E F O l s σ
  | .sign j l d mine ψ => (·, O) <$> signing E j l d mine ψ
  | .point g j l d ψ ψ' σ σ' => (·, O) <$> pointing C' E O strict g j l d ψ ψ' σ σ'
end Steps

/-! ## The game -/
variable (Y C) in
/-- The calls of honest code: the oracles, and the tables of known and of hidden streams. -/
abbrev Inside := Oracle Y C ⊕ Label Y C ⊕ Label Y C
abbrev Inside.Val : Inside Y C → Type := Two Oracle.Val (Two Coded.Spot.Val Coded.Spot.Val)
def inside (z : Inside Y C) : Prog (Inside Y C) Inside.Val z.Val := call (R := Inside.Val) z
/-- Code of `Sworn/Game` that calls no digest of a statement, of a part, of a summary or of a pair and a dispute, so that the last case is never reached. -/
def kept {α : Type} (x : Y.Code C α) : Prog (Inside Y C) Inside.Val α := x.via fun
  | .inl z => inside (.inl (.inl z)) | .inr (.inr _) => inside (.inl (.inr (.inr ())))
  | .inr (.inl (.pad l e k)) => inside (.inl (.inr (.inl (.pad l e k)))) | .inr (.inl z) => sample (Ledger.Extra.law (.inl z))
def truePorts (key : Key) (s : X.State) : Ports Y C (Inside Y C) Inside.Val where
  early z := kept (routed (early z))
  late z := kept (routed (lift (asked z)))
  extra z := inside (.inl (.inr z))
  known z := inside (.inr (.inl z))
  world src side := kept (trueWorld key s src side)
  told j c := pure (c.elim (· ∈ s.1.told j) (· ∈ s.2.1.told j))
  holds j n l := pure (∃ a ∈ s.2.1.answered j n, (j, n) ∈ s.2.1.holds ∧ l ∈ a.1.view.list.signers.erase j)
variable (Q : ℕ)
def host (key : Key) : (x : Bytes ⊕ Deed Y C) → X.State × Oath Y C → Over Y C (Inside Y C) Inside.Val (Two (fun _ => Out) Deed.Reply x × X.State × Oath Y C)
  | .inl z, s => (·, s) <$> port (inside (.inl (.inl (.inl (.inl (.inl z))))))
  | .inr (.move x _), (s, O) => if Gone x then pure (none, s, O) else match x with
      | .name y m n => (fun r => (some (), r.2, O)) <$> port (kept (routed (move C C' Q key (trimmed (.name y m n)) s)))
      | x => (fun r => (some r.1, r.2, O)) <$> port (kept (routed (move C C' Q key x s)))
  | .inr x, (s, O) => (fun r => (r.1, s, r.2)) <$> deed C' (truePorts key s) s.1 O False x
variable (Y C) in
/-- Code over the oracles and the service for signatures. -/
abbrev Game := Prog (Oracle Y C ⊕ Y.Γ.Call p.N) (Two Oracle.Val (Scheme.Call.Reply Y.Γ p.N))
/-- The steps of accounts on the hidden streams. -/
def steps {α : Type} (x : Over Y C (Inside Y C) Inside.Val α) : Prog (Inside Y C ⊕ Y.Γ.Call p.N) (Two Inside.Val (Scheme.Call.Reply Y.Γ p.N)) α :=
  x.via (real (fun r g e => lift (inside (.inl (.inr (.inl (.step r g e)))))) fun z => lift (inside (.inr (.inr z))))
/-- Both tables of streams are drawn as they are read. -/
def drawing {α : Type} (x : Prog (Inside Y C ⊕ Y.Γ.Call p.N) (Two Inside.Val (Scheme.Call.Reply Y.Γ p.N)) α) : Game Y C α :=
  aside (V' := Two Coded.Spot.Val Coded.Spot.Val) (fun | .inl z | .inr z => z.law) (x.via fun
    | .inl (.inl z) => lift (call (R := Two Oracle.Val (Scheme.Call.Reply Y.Γ p.N)) (.inl z)) | .inl (.inr z) => own z
    | .inr y => lift (call (R := Two Oracle.Val (Scheme.Call.Reply Y.Γ p.N)) (.inr y)))
/-- A run under one key, and a test at its end. -/
def tested {α : Type} (key : Key) (A : Player Y C α) (test : X.Look α) : Game Y C Prop := drawing do
  let (y, s, _) ← steps (A.serve (host C' Q key) (({}, {}, {}), {}))
  lift (kept (routed (test y s.1 s.2.1.toCore s.2.2)))
/-- The game. -/
def sworn (A : KeyShown → Player Y C (Bytes × Sig)) : Game Y C Prop := do
  let key ← sample (KeyOnly.ideal Stock.key); let w ← sample (maskedKey key.2)
  tested C' Q key (A w) fun y _ W _ => lift (lift (lift (forged key W.desk.book y)))

/-! ## The simulator -/
variable (Y C) in
abbrev Inner := (Bytes ⊕ X.Move) ⊕ Extra Y C ⊕ Label Y C
abbrev Inner.Val : Inner Y C → Type := Two (Two (fun _ => Out) Move.Reply) (Two Extra.Val Coded.Spot.Val)
def inner (z : Inner Y C) : Prog (Inner Y C) Inner.Val z.Val := call (R := Inner.Val) z
def play (x : X.Move) : Prog (Inner Y C) Inner.Val x.Reply := inner (.inl (.inr x))
def falsePorts (F : X.Front) : Ports Y C (Inner Y C) Inner.Val where
  early z := play (.ask z)
  late z := play (.late (.ask z))
  extra
    | .inl (.pad l e k) => do
      let t : Sym2 p.Party → X.R.K ← inner (.inr (.inl (.inr ())))
      if Meets C e ∧ k = t e then (fun π : Sym2 p.Party → l.Msg X.R => π e) <$> play (.late (.ask (.known l))) else inner (.inr (.inl (.inl (.pad l e k))))
    | z => inner (.inr (.inl z))
  known z := inner (.inr (.inr z))
  world src side := do
    let t : Sym2 p.Party → X.R.K ← inner (.inr (.inl (.inr ())))
    src.disputes.foldlM (fun (W : X.World) d => (fun r => { W with masks := update W.masks d r }) <$> play (.late (.masks d)))
      { named F src side with pair := fun e => if Meets C e then t e else 0 }
  told j := Sum.elim (fun c => play (.judge j c)) fun c => play (.late (.judge j c))
  holds j n l := play (.late (.sign j n l))
def feigned : (x : Bytes ⊕ Deed Y C) → (X.Front × Set Item × Prop) × Oath Y C →
    Over Y C (Inner Y C) Inner.Val (Two (fun _ => Out) Deed.Reply x × (X.Front × Set Item × Prop) × Oath Y C)
  | .inl z, s => (·, s) <$> port (inner (.inl (.inl z)))
  | .inr (.move x _), ((F, made), O) => if Gone x then pure (none, (F, made), O) else match x with
      | .name y m n => (fun _ => (some (), (F.note made.1 (trimmed (.name y m n)), made), O)) <$> port (play (trimmed (.name y m n)))
      | x => (fun r => (some r, (F, seenBy made x r), O)) <$> port (play x)
  | .inr x, (s, O) => (fun r => (r.1, s, r.2)) <$> deed C' (falsePorts s.1) s.1 O True x
/-- The steps of accounts and the service for signatures, simulated. -/
def feignedSteps {α : Type} (x : Over Y C (Inner Y C) Inner.Val α) (L : (Y.accounting C).veils.Said) (b : Y.Γ.Book p.N) :
    Prog (Inner Y C) Inner.Val ((α × (Y.accounting C).veils.Said) × Y.Γ.Book p.N) :=
  (x.serve (Coded.ideal fun r g e => lift (inner (.inr (.inl (.inl (.step r g e)))))) L).serve
    (fun | .inl z, b => (·, b) <$> inner z | .inr x, b => Scheme.serve True x b) b
/-- The adversary against `Parties`. -/
def unsworn {α : Type} (A : Player Y C α) : X.Player α := aside (V' := Two Extra.Val Coded.Spot.Val) (fun | .inl z => z.law | .inr z => z.law) do
  let b ← sample (Y.Γ.start p.N)
  (·.1.1.1) <$> feignedSteps (A.serve (feigned C') (({}, ∅, False), {})) (fun _ _ _ => none) b
def Deed.Tries : Deed Y C → Bool | .move x _ => x.Tries | .ask _ | .known _ => true | _ => false
/-- At most `h` calls of `H`, `h'` of the other oracles, of the table of known streams or tests on keys, and `m` other moves, calls of `H₊` and showings among them. -/
def Player.Calls {α : Type} (A : Player Y C α) (h h' m : ℕ) : Prop := Law.Calls Sum.isLeft A h ∧
  Law.Calls (fun | .inr x => x.Tries | _ => false) A h' ∧ Law.Calls (fun | .inr x => !x.Tries | _ => false) A m
/-- At most `g` moves that ask any party for an account or for a signed sketch. -/
def Player.Signs {α : Type} (A : Player Y C α) (g : ℕ) : Prop := Law.Calls (fun | .inr (.prove ..) | .inr (.sign ..) => true | _ => false) A g
def price (E : Env (Oracle Y C) Oracle.Val) (G : Game Y C Prop) (ε : ℝ) (h' m : ℕ) : ℝ :=
  ∑ j, (Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) + h' * ε + (h' + m) ^ 2 / Fintype.card Y.Dg + (h' + m) ^ 2 / Fintype.card Y.Sm

/-! ## The decoding -/
/-- A summary is *plain* if it has tidy rows, no part that ends in zero and no further wire. Honest summaries are plain. -/
def Brief.Plain (s : Brief Y C) : Prop := s.claim.tidy = s.claim ∧ (∀ y ∈ s.talk, ∀ c, trim (y.1 c) = y.1 c) ∧ ∀ c, s.more c = [] ∧ s.free c = ([], 0)
/-- A summary that is not plain carries its own code, as the number of a mask with the coefficient zero. -/
def Brief.read (s : Brief Y C) : Y.Summary C := ⟨s.prover, s.sources, s.st, s.claim.read, s.talk.read,
  fun c => (if s.Plain then [] else [(0, s.prover, s.st, .input (number (code s)))]) ++ s.more c, fun c => (s.value c, (s.free c).2)⟩
def More.read : More Y C → Y.More C
  | name j c => .name j c | step r g e => .step r g e.mark | summary s => .summary s.read | sketch e d => .sketch e d | pad l e k => .pad l e k
/-- A call of an oracle on data, as the call of `Sworn/Game` at the decoded input. -/
def renamed : (z : Oracle Y C ⊕ Y.Γ.Call p.N) → Prog (Y.Oracle C ⊕ Y.Γ.Call p.N) (Two Ledger.Oracle.Val (Scheme.Call.Reply Y.Γ p.N))
    (Two Oracle.Val (Scheme.Call.Reply Y.Γ p.N) z)
  | .inl (.inl z) => lift (call (R := Ledger.Oracle.Val) (.inl z)) | .inl (.inr (.inr _)) => lift (extra (.inr ()))
  | .inl (.inr (.inl (.name j c))) => lift (extra (.inl (More.name j c).read)) | .inl (.inr (.inl (.step r g e))) => lift (extra (.inl (More.step r g e).read))
  | .inl (.inr (.inl (.summary s))) => lift (extra (.inl (More.summary s).read)) | .inl (.inr (.inl (.sketch e d))) => lift (extra (.inl (More.sketch e d).read))
  | .inl (.inr (.inl (.pad l e k))) => lift (extra (.inl (More.pad l e k).read)) | .inr y => own (V := Scheme.Call.Reply Y.Γ p.N) y
/-- The known streams: the listed values over the table `T`. -/
def Names.streams (n : Names Y C) (T : Y.Streams C) : Y.Streams C :=
  (fun j st => (n.masks.lookup (j, st)).getD (T.1 j st), fun j sm => (n.veils.lookup (j, sm)).getD (T.2 j sm))
/-- A call on data as a call of `Sworn/Game`, with the whole table `T` of known streams at hand. -/
def decoding (T : Y.Streams C) : (x : Bytes ⊕ Deed Y C) → Y.Player C (Two (fun _ => Out) Deed.Reply x) :=
  let go (x : Y.Deed C) : Y.Player C x.Reply := own (V := Ledger.Deed.Reply) x
  fun
  | .inl z => call (R := Two (fun _ => Out) Ledger.Deed.Reply) (.inl z)
  | .inr (.move x _) => go (.move x)
  | .inr (.ask (.name j c)) => go (.ask (More.name j c).read) | .inr (.ask (.step r g e)) => go (.ask (More.step r g e).read)
  | .inr (.ask (.summary s)) => go (.ask (More.summary s).read) | .inr (.ask (.sketch e d)) => go (.ask (More.sketch e d).read)
  | .inr (.ask (.pad l e k)) => go (.ask (More.pad l e k).read)
  | .inr (.known (.inl z)) => pure (T.1 z.1 z.2) | .inr (.known (.inr z)) => pure (T.2 z.1 z.2)
  | .inr .pairs => go .pairs | .inr .keys => go .keys | .inr (.secret j) => go (.secret j)
  | .inr (.fix n) => go (.fix n.side (n.streams T))
  | .inr (.prove j c) => Option.map (Prod.map (Talk.write 16) id) <$> go (.prove j c)
  | .inr (.answer l s σ) => go (.answer l s.read σ)
  | .inr (.sign j l d mine ψ) => go (.sign j l d mine ψ)
  | .inr (.point g j l d ψ ψ' σ σ') => go (.point g j l d ψ ψ' σ σ')
/-- The adversary of `Sworn/Game`. It serves the proof alone, and no reduction runs it. -/
def decoded {α : Type} (A : Player Y C α) : Y.Player C α := do A.via (decoding (← sample (unif (Y.Streams C))))
/-- The labels of streams that a call may read in one table. -/
def Deed.reads : Bytes ⊕ Deed Y C → ℕ | .inr (.known _) | .inr (.prove ..) => 1 | .inr (.answer _ s _) => s.labels.length + 1 | _ => 0
end Coded.Sworn
open Coded Coded.Sworn Firm

/-- **The game on data is the game of `Sworn/Game` at the decoded adversary.** With the inputs of the digests decoded, both have one law under each host of the oracles and of the service for
signatures. Under random oracles the decoding of inputs changes no chance. The decoded adversary keeps the counts. -/
def CodedGame : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ), X.Fine C C' ε → Y.Ok C →
  (∀ (key : Key) (α : Type) (A : Player Y C α) (test : X.Look α), ((tested C' Q key A test).via renamed).Same (Ledger.tested C' Q key (decoded A) test)) ∧
  (∀ η ν logs (G : Game Y C Prop), (Y.Γ.beside p.N logs (oraclesBy Y C η ν)).Pr G = (Y.Γ.beside p.N logs (Y.oraclesBy C η ν)).Pr (G.via renamed)) ∧
  ∀ (α : Type) (A : Player Y C α) h h' m, A.Calls h h' m → (decoded A).Calls h h' m
/-- **Equal inputs are equal data.** Calls, inputs of oracles and labels of streams have one-to-one codes, and the decoding of the inputs of digests is one to one. A summary reads no
more labels than its code has bits. -/
def CodedInputs : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C : Finset p.Party),
  OneToOne (Bytes ⊕ Deed Y C) ∧ OneToOne (Oracle Y C) ∧ OneToOne (Coded.Sworn.Label Y C) ∧ Injective (More.read (Y := Y) (C := C)) ∧
  ∀ s : Brief Y C, s.labels.length ≤ (code s).size
/-- **The simulator on data** has the law of `unsworn` at the decoded adversary, under each host. It keeps the counts of `SwornStep`, and makes bare moves alone. -/
def CodedSimulator : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (ε : ℝ) (α : Type) (A : Player Y C α),
  X.Fine C C' ε → Y.Ok C → (unsworn C' A).Same (Ledger.unsworn C' (decoded A)) ∧
  (∀ h h' m, A.Calls h h' m → (unsworn C' A).Calls h (h' + m) ((Y.most + 2) * m)) ∧ Law.Calls (fun | .inr x => ¬ Bare x | _ => false) (unsworn C' A) 0
/-- **Reads of streams are counted,** call by call: `reads` labels in each of the two tables of the game, and in the one table of the simulator. -/
def CodedReads : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (Q : ℕ) (key : Key) (x : Bytes ⊕ Deed Y C),
  (∀ s, Law.Calls (fun | .inl (.inr (.inl _)) => true | _ => false) (steps (host C' Q key x s)) (Deed.reads x) ∧
    Law.Calls (fun | .inl (.inr (.inr _)) => true | _ => false) (steps (host C' Q key x s)) (Deed.reads x)) ∧
  ∀ s L b, Law.Calls (fun | .inr (.inr _) => true | _ => false) (feignedSteps (feigned C' x s) L b) (Deed.reads x)
/-- **The step of `SwornStep` on data.** The forgers against signatures run the game on data, and the adversary below is the simulator on data. -/
def CodedStep : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair)
  (A : KeyShown → Player Y C (Bytes × Sig)) (h h' m : ℕ), X.Fine C C' ε → Y.Ok C → (∀ w, (A w).Calls h h' m) →
  let G := sworn C' Q A; let E := oraclesBy Y C (fun _ => unif Out) ν
  (Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + Pr (game C C' Q ν fun w => unsworn C' (A w)) ∧ ∀ j k, Law.Calls Sum.isRight (Scheme.forger G j k) m
/-- **Signatures, counted apart from the other moves,** as in `SwornSigns`. Each forger asks for at most `g` signatures if the adversary makes at most `g` moves `prove` or `sign`. No party
enforces a cap on `g`. -/
def CodedSigns : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (C C' : Finset p.Party) (Q g : ℕ),
  (∀ A : KeyShown → Player Y C (Bytes × Sig), (∀ w, (A w).Signs g) → ∀ j k, Law.Calls Sum.isRight (Scheme.forger (sworn C' Q A) j k) g) ∧
  ∀ (key : Key) (α : Type) (A : Player Y C α) (test : X.Look α), A.Signs g → ∀ j k, Law.Calls Sum.isRight (Scheme.forger (tested C' Q key A test) j k) g
/-- **The bound ends in the lattice problems,** with the terms and counts of `SwornLattices`. -/
def CodedLattices : Prop := ∀ (p : Profile) (X : Firm p) [X.Letters] (Y : X.Ledger) [Y.Letters] (d : MoulinTables.Chains) (C C' : Finset p.Party) (Q : ℕ) (ε a : ℝ)
  (A : KeyShown → Player Y C (Bytes × Sig)) (h h' m : ℕ), X.Fine C C' ε → Y.Ok C → ChainsFit d → p.dev = devs 17 d → Q ≤ 2 ^ 65 → (∀ w, (A w).Calls h h' m) →
  let G := sworn C' Q A; let E := oraclesBy Y C (fun _ => unif Out) (MoulinTables.drawn 17 d); let n := (Y.most + 2) * m
  let B := forger C C' Q (reduce C C' Q (MoulinTables.drawn 17 d) (roundings 17) fun w => unsworn C' (A w))
  (Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + factors p.N * ((3 * (h' + m : ℕ) + 34 * n) * ε + floor Q (h + 1088 * n) (66 * n) +
    2 ^ (0.19 + a / 256) * max (latticeTerm B (h + 1088 * n) (66 * n)) (bits a)) ∧ ∀ k, Law.Calls (fun _ => true) (B k) (h + 36992 * n)

end RobustTables
