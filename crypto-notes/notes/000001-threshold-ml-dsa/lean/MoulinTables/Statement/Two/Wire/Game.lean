import MoulinTables.Statement.Two.Wire.Rings

/-! # Frazil on messages: two rounds

Key generation and batches stay ideal, and give points. Commit with its tables, rows and bundles, List and Answer are now messages of honest
preparers, and Reclaim tests a showing, as in sections 2 and 3 of proofs/frazil.md. The preparers keep the marks and lists of `Two.Book.step`.
The ideal List answers with zero, which shows only that all honest signers have sent on one list. The ideal Commit and Answer do not answer. The
adversary adds messages up as it likes, walks the tables itself, and reports any coin. All else is as in `Two/Claims`: one key, static corruption,
classical calls, a uniform matrix, exact noise and no copy of memory.

* Pair keys, seeds and private seeds are ideal. The pads and values `ρ` of honest pairs, the hidden keys, seeds, labels and blinds, and the draws of a
  garbler are random functions of their labels, which nobody else calls. All residues are exactly uniform. Pads with a corrupt party are known, and are left out.
* A label holds the view in place of its digest. A key `k_l^b` is the list of values that it hashes, and a chain is the list of its keys. Collisions of
  digests, keys and chain values, and calls that guess one of them, are not priced.
* The keys `k_g[j]` and the values `ρ` are elements of `K`, where proofs/frazil.md gives them 32 bytes. A term of Commit for `w` is sent whole.
* The first pass on an item names its points, its slot, the moves (zero in that file) and the values of owners in `C⁺`, also those of `Δ` for each
  attempt anew. The first pass of all names the points of the key.
* A false showing closes nothing, where that file closes the list. The adversary may close it itself. A label does not hold the challenges and offsets,
  which that file also hashes, and which follow from the view.
* The coin has 512 bits, and a reported coin has the same form. This is the coin of that file where `K` has `2^256` elements, or where the profile
  takes twice 256 bits a piece. A coin from all of `K²` at `2^260` elements is not covered.
* All rows of tables are sent. Rows that are made zero, which Table 2 prices at `G + 5` rows less for each garbler, and options (2), (4) and (5) are
  not covered. -/
noncomputable section
namespace MoulinTables.Two.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} (R : Rings p)

/-! ## What a view fixes -/
/-- The number of positions whose bodies were sent before the last request. -/
def sent (v : View p) : ℕ := v.steps.dropLast.sum
/-- The positions whose bodies are sent now. -/
def Released (v : View p) (i : ℕ) : Prop := sent v ≤ i ∧ i < v.steps.sum
def attemptAt (v : View p) (i : ℕ) : Name := (v.list.positions.getD i ⟨0, 0, 0⟩).attempt

/-! ## Oracles -/
/-- The label of a round of messages. -/
inductive Label (p : Profile) | commit (a : Name) | list (l : Listing p) | step (v : View p)
/-- One term for each cell and garbler. -/
abbrev Rows := Cell p → p.Party → R.K
/-- The padded terms of a body: toward `v`, and toward the label of each garbler. -/
abbrev Body := Residues p × (p.Party → Labels R)
abbrev Label.Msg : Label p → Type
  | commit _ => Vec 5 Fq × Vec 6 Fq × Rows R | list _ => R.K × R.K | step _ => (p.Party → R.K) × (Fin 16 → Body R)
instance (l : Label p) : AddCommGroup (l.Msg R) := match l with | .commit _ | .list _ | .step _ => inferInstance
/-- The tables for the five primes, the last table and the two bundles of a garbler. -/
abbrev Garbled := ((i : Fin 5) → Res p i → Exit R) × (R.Digit → R.K) × (Bool → Bunch R)
/-- The parts of a message with no pad: points of responses in bodies, and what a garbler adds to its Commit. -/
abbrev Bare := (Fin 16 → Vec 5 Fq) × Garbled R
/-- The keys of a chain: `ξ`, and the reject keys of the earlier positions. -/
abbrev Chain := R.K × List (Bunch R)
/-- The oracle `Hash`: streams over a body, the point of a response, a row of a table, a term of a row and a bundle. -/
inductive Hash
  | body (v : View p) (i : Fin 16) (j : p.Party) (k : Chain R) | lock (v : View p) (i : Fin 16) (j : p.Party) (k : Bunch R)
  | first (a : Name) (g : p.Party) (i : Fin 5) (x : Res p i) (k : Fin (R.len i) → Res p i) | last (a : Name) (g : p.Party) (d : R.Digit) (k : Exit R)
  | row (a : Name) (g : p.Party) (t : Cell p) (owner : p.Party) (k : R.K) | bundle (a : Name) (g : p.Party) (b : Bool) (k : R.K)
/-- All oracles beside `H` and `H₊`. The game does not call `rows` and `tables`, which serve the translator. -/
inductive Table
  | hash (z : Hash R) | pads (l : Label p) | coinKeys (n : Name) | keys (a : Name) | deltas (n : ℕ) | rows (a : Name) (j : p.Party)
  | tables (a : Name) (j : p.Party)
variable {R} in
abbrev Hash.Val : Hash R → Type
  | body .. => Body R × Vec 5 Fq | lock .. => Vec 5 Fq | first .. => Exit R | last .. | row .. => R.K | bundle .. => Bunch R
variable {R} in
abbrev Table.Val : Table R → Type
  | hash z => z.Val | pads l => Sym2 p.Party → l.Msg R | coinKeys _ => CoinKeys R | keys _ => Keys R | deltas _ => p.Party → Labels R
  | rows .. => Rows R | tables .. => Garbled R
variable {R} in
/-- Each value is uniform. -/
def Table.law : (z : Table R) → PMF z.Val
  | hash (.body ..) | hash (.lock ..) | hash (.first ..) | hash (.last ..) | hash (.row ..) | hash (.bundle ..) | pads (.commit _) | pads (.list _)
  | pads (.step _) | coinKeys _ | keys _ | deltas _ | rows .. | tables .. => unif _
/-- Code that calls a family `Q` of calls and the further oracles. -/
abbrev With (Q : Type) (A : Q → Type) := Prog (Q ⊕ Table R) (Two A Table.Val)
variable {R}
def look {Q : Type} {A : Q → Type} (z : Table R) : With R Q A z.Val := call (R := Two A Table.Val) (.inr z)
/-- One call for each element of a finite type. -/
def all {Q ι : Type} {A : Q → Type} [Fintype ι] {β : Type} (f : ι → With R Q A β) : With R Q A (ι → β) :=
  (fun y x => y (Fintype.equivFin ι x)) <$> each _ fun n => f ((Fintype.equivFin ι).symm n)

/-! ## Terms -/
variable (R) in
/-- The values that terms read: the key, `μ`, the coin, `û`, `Γ̂`, `r̂` and the verdict bits. -/
structure Values where
  (s₁ : Vec 5 Fq := 0) (μ : Name → Vec 5 Fq := 0) (toss : Name → R.K × R.K := 0) (second : Name → Fin 256 → Fm p.seeds := 0)
  (gram : Name → Fin 128 → Fm p.seeds := 0) (mask : Name → Fm p.seeds := 0) (bit : Name → Cell p → R.K := 0)
variable (R) in
/-- The public values that terms read: the matrix, the named points of the key and of the items, and the challenges of the positions so far. -/
structure Setting where (A : Mat) (key : Named R) (named : Item → Named R) (chals : List Chal)
variable (R) in
/-- The hidden keys of the coin, and the hidden values of the attempts of a list. At Commit all entries hold those of the attempt. -/
abbrev Secrets := CoinKeys R × (Fin 16 → Hidden R)
variable (C C' : Finset p.Party)
def hidden {Q : Type} {A : Q → Type} (a : Name) : With R Q A (Hidden R) := do pure (← look (.keys a), ← look (.deltas (R.batch a)))
def secretsOf {Q : Type} {A : Q → Type} : Label p → With R Q A (Secrets R)
  | .commit a => (fun s => (0, fun _ => s)) <$> hidden a
  | .list _ => pure 0
  | .step v => do pure (← look (.coinKeys v.list.coin), ← each 16 fun i => hidden (attemptAt v i))
namespace Setting
variable (σ : Setting R) (v : View p)
def coin : Named R := σ.named (.coin v.list.coin)
def attempt (i : ℕ) : Named R := σ.named (.attempt (attemptAt v i))
/-- The point of `j` of the response at a position. -/
def response (o : Values R) (i : ℕ) (j : p.Party) : Vec 5 Fq :=
  Wire.response C' σ.key (σ.attempt v i) o.s₁ (o.μ (attemptAt v i)) (σ.chals.getD i 0) j
/-- The key `k_j^b` at a position. -/
def bunch (s : Secrets R) (i : ℕ) (j : p.Party) (b : Bool) : Bunch R := (σ.attempt v i).bunch C C' (s.2 (.ofNat 16 i)) (attemptAt v i) j b
/-- The chain of `j` at the body of position `i`. -/
def chain (s : Secrets R) (i : Fin 16) (j : p.Party) : Chain R := ((σ.coin v).gateKey C' s.1 j, (List.range i).map fun n => σ.bunch C C' v s n j false)
end Setting
/-- The senders of each entry of a message. `g O` gives the entries for the senders `O`. An entry that `j` does not send is zero. -/
def Label.gather (j : p.Party) : (l : Label p) → (Finset p.Party → l.Msg R) → l.Msg R
  | commit a, g => (fun i => if j ∈ p.wide a i then (g (p.wide a i)).1 i else 0, fun i => if j ∈ p.narrow a i then (g (p.narrow a i)).2.1 i else 0,
      fun t l => if j ∈ R.panel a ∧ l ∈ R.garblers a then (g (R.panel a)).2.2 t l else 0)
  | list l, g => g l.signers
  | step v, g => let S := v.list.signers; let m := g S
    (fun l => if v.steps.length = 1 ∧ l ∈ S then m.1 l else 0,
      fun i => if Released v i then ((m.2 i).1, fun l => if l ∈ R.garblers (attemptAt v i) then (m.2 i).2 l else 0) else 0)
/-- The term of `j` among the senders `O`, with the noise `y`. -/
def term (σ : Setting R) (o : Values R) (y : Pair) (s : Secrets R) (j : p.Party) : (l : Label p) → Finset p.Party → l.Msg R
  | .commit a, O => let m := σ.named (.attempt a); let μ := m.atZero C' (o.μ a) j; let w := R.ptsQ.weight 0 O j
    let z := R.slotK m.slot; let k (x : R.K) (y : p.Party → R.K) := R.ptsK.fill z C' x y j
    (modq y.1 - fun i => w * μ i, modq y.2 + fun i => w * σ.A.app μ i, fun t g => R.ptsK.weight z O j *
      (k (m.seeds C' (s.2 0) g).1 ((m.seed g).2 · |>.1) + k (o.bit a t) (m.bit t) * k (m.seeds C' (s.2 0) g).2 ((m.seed g).2 · |>.2)))
  | .list l, O => let m := σ.named (.coin l.coin); let w := R.ptsK.weight 0 O j
    (w * R.ptsK.fill 0 C' (o.toss l.coin).1 (m.toss · |>.1) j, w * R.ptsK.fill 0 C' (o.toss l.coin).2 (m.toss · |>.2) j)
  | .step v, O =>
    let k (x : R.K) (y : p.Party → R.K) := R.ptsK.fill 0 C' x y j; let c := σ.coin v; let κ := o.toss v.list.coin
    (fun g => R.ptsK.weight 0 O j * (k (c.gateKey C' s.1 g) ((c.gate g).2 · |>.1) +
        k (s.1 g).2.1 ((c.gate g).2 · |>.2.1) * (k κ.1 (c.toss · |>.1) - (R.enc v.toss).1) +
        k (s.1 g).2.2 ((c.gate g).2 · |>.2.2) * (k κ.2 (c.toss · |>.2) - (R.enc v.toss).2)),
      fun n => let a := attemptAt v n; let m := σ.attempt v n
        let x := m.masked C' (o.second a) (o.gram a) (o.mask a) (σ.chals.getD n 0) j
        (fun i => (R.pts i).weight 0 O j * x i, fun g i e => (R.pts i).weight 0 O j *
          ((R.pts i).fill 0 C' ((m.labels C' (s.2 n) g).1 i e) (fun l => ((m.label g).2 l).1 i e) j +
            x i * (R.pts i).fill 0 C' ((m.labels C' (s.2 n) g).2 i e) (fun l => ((m.label g).2 l).2 i e) j)))
/-- A message. -/
abbrev Message (R : Rings p) := (l : Label p) × l.Msg R × Bare R
/-- The tables and bundles of the garbler `g`. A bundle holds its values toward all holders, `g` among them, which is more than proofs/frazil.md sends. -/
def garble {Q : Type} {A : Q → Type} (m : Named R) (s : Hidden R) (a : Name) (g : p.Party) : With R Q A (Garbled R) := do
  let o := (s.1 g).2.2.2
  let first ← all fun y : (i : Fin 5) × Res p i => (o.step y.1 y.2 + ·) <$>
    look (.hash (.first a g y.1 y.2 fun e => (m.labels C' s g).1 y.1 e + y.2 * (m.labels C' s g).2 y.1 e))
  let last ← all fun d => (o.2.2 (cellAt R d) + ·) <$> look (.hash (.last a g d (o.exit d)))
  let bundles ← all fun b => ((m.rho C C' s g · b) + ·) <$> look (.hash (.bundle a g b (m.seedAt C' s g b)))
  pure (fun i x => first ⟨i, x⟩, last, bundles)
/-- The parts with no pad: points of responses under their locks, and tables with bundles. -/
def bare {Q : Type} {A : Q → Type} (σ : Setting R) (o : Values R) (s : Secrets R) (j : p.Party) : Label p → With R Q A (Bare R)
  | .commit a => if j ∈ R.garblers a then (0, ·) <$> garble C C' (σ.named (.attempt a)) (s.2 0) a j else pure 0
  | .list _ => pure 0
  | .step v => (·, 0) <$> each 16 fun i => if Released v i then
      (σ.response C' v o i j + ·) <$> look (.hash (.lock v i j (σ.bunch C C' v s i j true))) else pure 0
/-- The streams over the rows of a garbler and over the bodies. -/
def streams {Q : Type} {A : Q → Type} (σ : Setting R) (s : Secrets R) (j : p.Party) : (l : Label p) → With R Q A (l.Msg R × Bare R)
  | .commit a => if j ∈ R.garblers a then (fun h => (Label.gather j (.commit a) fun _ => (0, 0, fun t g => h (t, g)), 0)) <$>
      all fun y : Cell p × p.Party => look (.hash (.row a j y.1 y.2 (((s.2 0).1 j).2.2.2.2.2 y.1))) else pure 0
  | .list _ => pure 0
  | .step v => (fun b => (Label.gather j (.step v) fun _ => (0, fun i => (b i).1), fun i => (b i).2, 0)) <$>
      each 16 fun i => if Released v i then look (.hash (.body v i j (σ.chain C C' v s i j))) else pure 0
/-- The message of `j` under the label `l`: its term plus its pads with the other honest senders, with the bare parts and the streams. -/
def send (σ : Setting R) (o : Values R) (y : Pair) (j : p.Party) (l : Label p) : With R Bytes (fun _ => Out) (l.Msg R × Bare R) := do
  let s ← secretsOf l; let pads ← look (.pads l)
  let m := l.gather j fun O => term C' σ o y s j l O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))
  pure ((m, ← bare C C' σ o s j l) + (← streams C C' σ s j l))

/-! ## The game -/
variable (R) in
/-- The adversary calls `Hash`, has a party send its Commit, shows a party an accept key, or makes another call of the game on ideal steps. A call
comes with named values, which `hold` alone reads. -/
inductive Move
  | hash (z : Hash R) | commit (j : p.Party) (a : Name) | show (j : p.Party) (n i : ℕ) (k : Bunch R)
  | call (x : Call p) (named : Option Item → Named R)
abbrev Move.Reply : Move R → Type
  | hash z => z.Val | commit .. => Option (Message R) | «show» .. => Prop | call x _ => x.Reply × Option (Message R)
variable (R) in
abbrev Player (α : Type) := Prog (Bytes ⊕ Move R) (Two (fun _ => Out) Move.Reply) α
variable (R) in
/-- The book, what the adversary has named (`none` for the key), and who has sent Commit. -/
structure Desk where
  book : Book p := {}
  named : Option Item → Option (Named R) := fun _ => none
  committed : Set (p.Party × Name) := ∅
namespace Desk
variable (W : Desk R)
/-- Commit, Answer and Reclaim have no ideal call here, and a party takes `w*` only after its own Commit. -/
def Admits : Call p → Prop | .commit .. | .ask _ | .reclaim .. => False | .take j a _ => (j, a) ∈ W.committed | _ => True
def at' (y : Option Item) : Named R := (W.named y).getD {}
def setting (chals : List Chal) : Setting R := ⟨(W.book.key.map (·.1.2)).getD 0, W.at' none, fun y => W.at' (some y), chals⟩
/-- The record after a call with the reply `r` and the book `B`, and the sender and label of the message that this call sends. -/
def note (named : Option Item → Named R) (B : Book p) : (x : Call p) → x.Reply → Desk R × Option (p.Party × Label p)
  | .hold j y, _ => ({ W with
      book := B, named := fun k => if B.mark j y ≠ none ∧ (k = none ∨ k = some y) then some ((W.named k).getD (named k)) else W.named k }, none)
  | .list j l, some _ => ({ W with book := B }, some (j, .list l))
  | .step j n .., some _ => ({ W with book := B }, (B.lists j n).map fun o => (j, .step o.view))
  | _, _ => ({ W with book := B }, none)
/-- Party `j` has passed the batch of the attempt and has not sent its Commit. -/
def Waits (j : p.Party) (a : Name) : Prop := W.book.mark j (.attempt a) = some .waits ∧ (j, a) ∉ W.committed
/-- The attempt at position `i` of the list that `j` keeps under the coin `n`, if its body was sent. -/
def sentAt (j : p.Party) (n i : ℕ) : Option Name := (W.book.lists j n).bind fun o => if i < o.sent then some (attemptAt o.view i) else none
/-- The challenges that a message reads. A party picks again at the positions so far, which gives the values that it picked before. -/
def picks : Label p → Code p (List Chal)
  | .step v => W.book.key.elim (pure []) fun k => (List.range v.steps.sum).mapM fun i => (·.getD 0) <$> pick k v.list v.toss i
  | _ => pure []
end Desk
/-- The fixed answers of the ideal steps that messages replace. -/
def blank : (x : Ask p) → x.Reply
  | .key => none | .coin _ => () | .attempt .. | .commit .. | .plus .. | .complete _ => 0 | .answer .. => (0, none)
/-- The ideal steps that stay. -/
def Stays : Ask p → Bool | .commit .. | .complete _ | .answer .. => false | _ => true
/-- The true values. -/
def values (key : Key) (V : Vault p) : Values R :=
  let M := modulus p.seeds
  { s₁ := modq key.2.1, μ a := (V.attempts a).mask, toss n := R.enc (V.coins n)
    second a i := let t := V.attempts a
      (∑ U, scaled M ((t.known U).1 i, (t.spread U).1 i) + scaled M (t.hidden.1 i, t.dither.1 i) + near M (t.reply.1 i) : ℕ)
    gram a i := let t := V.attempts a
      (∑ U, scaled M ((t.known U).2.1 i, (t.spread U).2.1 i) + scaled M (t.hidden.2.1 i, t.dither.2.1 i) + near M (t.reply.2.1 i) : ℕ)
    mask a := let t := V.attempts a; ∑ U, (t.known U).2.2 + t.hidden.2.2 + near M t.reply.2.2
    bit a t := if (V.attempts a).Passes t.val then 1 else 0 }
variable (Q : ℕ)
/-- Honest code beside the hash and the ideal steps that stay. -/
def beside {α : Type} (key : Key) (x : Code p α) (V : Vault p) : With R Bytes (fun _ => Out) (α × Vault p) := x.serve (σ := Vault p) (fun
  | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
  | .inr z, V => if Stays z then sample (Vault.answer key z V) else pure (blank z, V)) V
/-- One move under a key. The first Commit on an attempt counts against the cap. -/
def move (key : Key) : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .hash z, s => (·, s) <$> look (.hash z)
  | .commit j a, (W, V) => if W.Waits j a then do
      let m := W.at' (some (.attempt a))
      let ((_, B), _) ← beside key (Book.step C C' Q (.commit a (m.split C' a)) W.book) V
      if a ∈ B.committed then do
        let y ← sample (m.noise C' a (V.attempts a).x j); let u ← send C C' (W.setting []) (values key V) y j (.commit a)
        pure (some ⟨.commit a, u⟩, { W with book := B, committed := insert (j, a) W.committed }, V)
      else pure (none, W, V)
    else pure (none, W, V)
  | .show j n i k, (W, V) => (W.sentAt j n i).elim (pure (False, W, V)) fun a => do
      if k = (W.at' (some (.attempt a))).bunch C C' (← hidden a) a j true then
        (fun r => (True, { W with book := r.1.2 }, V)) <$> beside key (Book.step C univ Q (.reclaim j n i) W.book) V
      else pure (False, W, V)
  | .call x named, (W, V) => if W.Admits x then do
      let ((r, B), V) ← beside key (Book.step C C' Q x W.book) V
      let (W, sends) := W.note named B x r
      match sends with
      | some (j, l) => do
        let (chals, V) ← beside key (W.picks l) V
        (fun u => ((r, some ⟨l, u⟩), W, V)) <$> send C C' (W.setting chals) (values key V) 0 j l
      | none => pure ((r, none), W, V)
    else pure ((x.refuse, none), W, V)
/-- The game of `Two/Game` on messages, for a set `C' = C⁺` of `f` holders. -/
def game (A : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), W, _) ← aside Table.law (A.serve (σ := Desk R × Vault p) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Q key x s) ({}, {}))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)

end MoulinTables.Two.Wire
