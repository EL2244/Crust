import Graupel.Statement.Reductions.Control
/-! # Graupel's reductions: the honest parties' steps on secrets

The layer `toHanded` answers the calls of `control` with no share, from sums over the honest signers that it asks of
the game `handedWith`. It stands below `control` and above `toHeld`. The claims read this layer, from `Late` to the
end of the file, and six definitions on `At` that name inputs and handles.

The first half of the file gives the same steps as honest parties run them with their shares (`sending`), and the game
on single attempts (`game`). The proof compares the layer with this game, and no reduction runs it. -/
open Common Graupel.Proof.Commit Graupel.Proof.Sign Graupel.Proof.Up
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Closed Draws Keys Listed Ls Pads Pick Seeds Stem Table Told among fine halves handle joined masking multipliers position seals spread)
export Graupel (Party ZQ encodeString)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide
export Graupel.Proof.Whole.Wide (Spot)
end Graupel.Proof.Two.Whole.Wide
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide
open Classical Finset Function Common
open Graupel.Proof.Two.Up
open Common (Game Layer Nothing)
open Graupel.Proof.Sign (Top Caps Name raised)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Held (added Ends)
open Graupel.Proof.Two.Up.Held (Rosters Values Look Disks handing stored)
variable {Q α β : Type} {V : Q → Type} {E : Sign.Engine} {S : Up.Setup E} (R : Rosters S) (N : Links S) {C : Caps}

section
variable (T : Table E) (a : At S)
/-- The encryption of v for the attempt and the challenge, as the party computes it from the block. -/
def At.ctL (o : Pick) : S.Ct := S.ctL a.party T a.b (position a.i) o.2
/-- The input on which the share of v is sent. -/
def At.onL (W : Content S) (r : Seeds) (o : Pick) : Input S := .l W r a.i (a.ctL T o)
/-- The five ciphertexts of the lock, for the reported value `l'`, as the party forms them. -/
def At.switched (o : Pick) (l' : Fin P4) : Fin 5 → S.Ct :=
  S.switched a.party T (S.ctD (a.ctL T o) l') (S.ctB a.party T a.b (position a.i) (rangeOf l'))
/-- The input on which the share of the lock is sent. It holds the encryption of v and the halves c1 of the lock's five
ciphertexts. -/
def At.onLock (W : Content S) (r : Seeds) (o : Pick) (ls : Ls) (l' : Fin P4) : Input S :=
  .lock W r ls a.i (a.ctL T o) fun k => (a.switched T o l' k).2
/-- The input on which the share of z is sent. It holds the encryption of c s1 / q. -/
def At.onZ (W : Content S) (r : Seeds) (o : Pick) (ls : Ls) : Input S := .z W r ls a.i (S.ctZ T o.2)
variable (sh : Task → Graupel.Party → S.Share) (up : (z : Sign.Top) → Prog Q V (z.Ans E)) (draw : (c : Draws) → Prog Q V c.Ans)
  (pad : Input S → Graupel.Party → Prog Q V Pads)
/-- The party's values for step `k`, scaled, with noise added, and rounded. Used in the proof alone. -/
def At.noise (k : SmudgeStep) {n : ℕ} (v : Graupel.Party → Fin n → ZQ) : Prog Q V (Fin n → ℤ) :=
  S.noisy k (v a.party) <$> draw (a.run, a.i, .noise k n)
/-- The party's noisy share of the nonce. Used in the proof alone. -/
def At.dither (U : Task) : Prog Q V Pair := halves <$> a.noise draw .nonce (S.ofX U.set (sh U) a.b (position a.i))
/-- Adds the party's pads with honest signers and toward corrupt ones. Used in the proof alone. -/
def At.padded (x : Input S) (v : Pads) : Prog Q V Pads := (v + · + a.toward (x.name N)) <$> pad x a.party
/-- The value that the commitment to w hides: the party's padded share of w, rounded to 14 bits. Used in the proof alone. -/
def At.digits (B : Fixed S) : Prog Q V (Dig × Rounded) := do
  let y ← a.dither sh draw B.task; let u ← a.padded N pad (.w B a.i) (Common.image T.A y, 0); pure (0, roundTo 14 u.1)
/-- The noisy padded share of v. Used in the proof alone. -/
def At.told (W : Content S) (r : Seeds) (o : Pick) : Prog Q V Told := do
  let y ← a.noise draw .value (S.ofL W.task.set (sh W.task) (a.ctL T o)); (·.2.1) <$> a.padded N pad (a.onL T W r o) (0, y 0, 0)
/-- The padded share of the lock with the party's unlock string, and the padded share of z under the mask for that string.
Used in the proof alone. -/
def At.closed (W : Content S) (r : Seeds) (o : Pick) (ls : Ls) (l' : Fin P4) : Prog Q V Up.Closed := do
  let P := W.task.set; let τ : Name := (W.rid N, a.i)
  let m ← multipliers up τ o.1 l'; let sd ← draw (a.run, a.i, .sd)
  let f ← a.noise draw .lock (S.ofLock P (sh W.task) m (a.switched T o l'))
  let y ← a.dither sh draw W.task; let z ← a.noise draw .response (S.ofZ P (sh W.task) (S.ctZ T o.2)); let s ← masking up τ a.party sd
  let u ← a.padded N pad (a.onLock T W r o ls l') (0, 0, fun π => spread (f ·) π + encodeString P a.party sd π, 0)
  let u' ← a.padded N pad (a.onZ T W r o ls) (0, 0, 0, raised (modq y.1) + fine z + s)
  pure (u.2.2.1, u'.2.2.2)
end
/-- The handle of the commitment to w: its kind is the position of the attempt, and its number is that of the run plus
that of the block in the batch. -/
def At.handle (a : At S) : Option (Handle (seals C E)) := Up.handle (some (position a.i)) (a.run + a.i / 7)

/-- The values μ of the W1 data that all honest signers of the batch have logged. Used in the proof alone. -/
def signedMus (log : List (Graupel.Party × Content S)) : List Bytes :=
  (log.filter fun e => decide (∀ j ∈ e.2.task.hon R, (j, e.2) ∈ log)).map (·.2.mu)
/-- The attempts that some W1 step named, each by the digest `sid` of its batch and its number. Used in the proof alone. -/
def opened (log : List (Graupel.Party × Content S)) : Set Name := {τ | ∃ e ∈ log, τ.1 = e.2.sid N ∧ τ.2 ∈ e.2.tries}
/-- The private random functions of the game: noise and unlock strings, pads between honest pairs, and the streams of
resharing. Used in the proof alone. -/
abbrev Private := Draws ⊕ (Spot × Graupel.Party × Graupel.Party) ⊕ Offsets.Cell 128
/-- Their answers. Used in the proof alone. -/
abbrev Private.Ans (S : Up.Setup E) : Private → Type := Two Up.Draws.Ans (Two (fun _ => Pads) fun _ => S.Share × Values)
/-- Programs over the game on commitments and these functions. Used in the proof alone. -/
abbrev Early (C : Caps) (S : Up.Setup E) := Prog (Commit.Call (seals C E) ⊕ Private) (Two (Commit.Call.Reply _) (Private.Ans S))
/-- One call of the game on commitments. Used in the proof alone. -/
def sealing (x : Commit.Call (seals C E)) : Early C S x.Reply := call (Sum.inl x)
/-- The state of the game `handedWith`, with the stored shares. Used in the proof alone. -/
abbrev Store (S : Up.Setup E) := Held.State S (Vec 5 Fq) × Disks S
/-- The shares that the task's committee holds in the task's record. Used in the proof alone. -/
def Store.share (d : Store S) (U : Task) : Graupel.Party → S.Share := stored d.2 U.target fun _ => U.name
/-- The steps on secrets as honest parties run them. The state lists the inputs on which they sent a padded value. Used in
the proof alone. -/
def sending (T₀ : Table E) : (x : Op C S) → Store S × List (Input S) → Early C S (x.Reply × Store S × List (Input S)) :=
  let up z := sealing (.ora (.inl z)); let draw (c : Draws) : Early C S c.Ans := call (Sum.inr (Sum.inl c))
  let pad (x : Input S) := among (fun c => call (Sum.inr (Sum.inr (Sum.inl c)))) (x.spot N) (x.hon R)
  fun x (d, l) => let T := added T₀ d.1.e; let sh := d.share
  match x with
  | .ora z => (·, d, l) <$> sealing (.ora z)
  | .pass x => (fun y => (y.1, y.2, l)) <$> handing R C T₀ up (fun c => call (Sum.inr (Sum.inr (Sum.inr c)))) draw x.ask d
  | .coin r j U => ((handle none r).filter fun _ => (d.2.disk U.target U.name j).isSome).elim (pure (none, d, l)) fun h =>
      (fun y => (y.map (·.1), d, l)) <$> sealing (.lot h (.coin (N.hash (.task U)) j) none)
  | .reveal r .. => (handle none r).elim (pure (none, d, l)) fun h => (·, d, l) <$> sealing (.opens h)
  | .test st c seed => (·, d, l) <$> sealing (.test st c seed)
  | .fix a B => a.handle.elim (pure (none, d, l)) fun h => a.digits N T sh draw pad B >>= fun v =>
      (fun y => (y.map fun y => (y.1, (y.2.getD 0).2), d, .w B a.i :: l)) <$> sealing (.lot h (.w (B.rid N) a.i a.party) (some v))
  | .opens a .. => a.handle.elim (pure (none, d, l)) fun h => (·, d, l) <$> sealing (.opens h)
  | .tell a W r o => (·, d, a.onL T W r o :: l) <$> a.told N T sh draw pad W r o
  | .close a W r o ls l' => (·, d, a.onLock T W r o ls l' :: a.onZ T W r o ls :: l) <$> a.closed N T sh up draw pad W r o ls l'
section
variable (C) (H : ℕ) (look : Look S α β) (v : Ends E β)
/-- The verdict `v` on the caller's output and the values μ that count as signed. It also asks that the table's errors be
short, that at most `H` lists were given, and that the opened attempts keep within their cap. Used in the proof alone. -/
def ending (up : (z : Sign.Top) → Prog Q V (z.Ans E)) (κ : Keys E) (d : Store S) (o : α × List (Graupel.Party × Content S)) : Prog Q V Bool :=
  (· && decide (R.Short κ (added κ.table d.1.e) ∧ d.1.lists ≤ H ∧ (opened N o.2).ncard ≤ C.tries)) <$>
    (v (look o.1 (fun r name i => (d.2.disk r name i).map (· - R.targets.ell r i • S.whole κ)) (added κ.table d.1.e))
      κ.table.pk (signedMus R o.2)).via up
/-- The dealer and the honest parties' steps on secrets, as a layer over the game on commitments. The run is lost if the
hash collides on the inputs of two padded messages. Used in the proof alone. -/
def shares : Layer (Table E × (Graupel.Party → S.Share)) (Op.Reply (C := C) (S := S)) (α × List (Graupel.Party × Content S))
    Unit (Commit.Call.Reply (seals C E)) Bool where
  σ := Keys E × Store S × List (Input S)
  Z := Private
  V := Private.Ans S
  ν := laws Draws.dist (laws (fun _ => unif _) fun _ => unif _)
  first _ := do
    let κ ← (start E).via fun z => sealing (.ora (.inl z)); let y := R.targets.shared (S.whole κ) (← sample (unif _))
    pure ((κ.table, y.1), κ, (.start, y.2), [])
  host x s := (fun r => (r.1, s.1, r.2)) <$> sending R N s.1.table x s.2
  last o s := (· && decide (∀ x ∈ s.2.2, ∀ y ∈ s.2.2, ¬ Clash N x y)) <$>
    ending R N C H look v (fun z => sealing (.ora (.inl z))) s.1 s.2.1 o
/-- The game on single attempts: `control` and `shares` over real commitments. Used in the proof alone. -/
def game : Game (Given S) (Call.Reply (C := C) (S := S)) α :=
  ((Reductions.control R N C α).comp (shares R N C H look v)).comp (Commit.real (seals C E))
end

/-- The state of `toHanded`: the commitments (`lots`) with the body drawn for each handle, the openings of pieces of the
coin (`shown`), the number below of the first block of each batch (`base`) and the count of blocks asked for (`made`),
the run and the value of each party on each input, before its pads toward corrupt signers (`sent`), the W1 data of
each opening of w (`content`), the added errors, the committee and party of each process of resharing that gave its
list (`writes`), and the records that were written (`written`). -/
structure Late (C : Caps) (S : Up.Setup E) where
  (lots : State (seals C E)) (body : Handle (seals C E) → Dig × Rounded) (shown : List (Task × Listed Dig × Graupel.Party))
  (base : Task → Listed Dig → ℕ) (made : ℕ) (sent : Input S → Graupel.Party → Option (ℕ × Pads))
  (content : Fixed S → Fin 56 → Graupel.Party → Option (Content S)) (e : E.sub.R) (writes : ℕ → Option (ℕ × Graupel.Party)) (written : List (ℕ × ℕ × Graupel.Party))
/-- Programs over the game `handedWith` and the two private oracles for commitments. -/
abbrev Lower (C : Caps) (S : Up.Setup E) := Prog (Held.Ask S ⊕ Commit.Own (seals C E)) (Two Held.Ask.Reply (Own.Ans (seals C E)))
/-- A request for a sum over honest signers, on the committee and the record of the task. -/
def summed (U : Task) (x : Up.Sums.Call) : Lower C S (x.Reply E) := call (Sum.inl (Held.Ask.sum x U.target fun _ => U.name))
/-- The commitment oracle at a point that was not programmed. -/
def cell (c : Cell (seals C E)) : Lower C S (Value (seals C E)) := (factored _ c).via fun z => call (Sum.inr z)
namespace Late
variable (s : Late C S)
/-- The stream that belongs to the commitment `c`, read with no opener: the programmed stream if an honest party opened
this commitment, and else the private oracle at the context and `c`. The choice here is a look-up in the state. -/
def look (st : Stem) (c : Dig) : Lower C S (Dig × Rounded) :=
  if h : ∃ y h, s.lots.stage h = .opened st (c, y) then pure h.choose else call (Sum.inr (Sum.inr (st, c)))
/-- The streams for the listed commitments of the parties of `P`. -/
def looks (P : Finset Graupel.Party) (st : Graupel.Party → Stem) (L : Listed Dig) : Lower C S (Graupel.Party → Dig × Rounded) :=
  each 128 fun k => if k ∈ P then s.look (st k) ((L k).getD 0) else pure 0
/-- Each other honest signer has sent on the input `x`. For w this means that it has opened its commitment. -/
def Last (x : Input S) (j : Graupel.Party) : Prop := ∀ k ∈ (x.hon R).erase j, (s.sent x k).isSome
/-- Minus the sum of the other honest signers' values on `x`, before their pads toward corrupt signers. -/
def rest (x : Input S) (j : Graupel.Party) : Pads := -∑ k ∈ (x.hon R).erase j, ((s.sent x k).getD 0).2
/-- Records the party's value on `x`, before its pads toward corrupt signers. -/
def note (x : Input S) (a : At S) (u : Pads) : Late C S :=
  { s with sent := update s.sent x (update (s.sent x) a.party (some (a.run, u))) }
/-- Opens the commitment under the handle `h` to the stream `x`. -/
def opening (h : Handle (seals C E)) (x : Dig × Rounded) : Lower C S (Option Seed × Late C S) :=
  (fun r => (r.1, { s with lots := r.2 })) <$> s.lots.opens h x
/-- The party's share of w at its opening, before the pads toward corrupt signers. It is uniform unless the party is the
last honest signer to open this attempt. The last one asks below for the sum of the honest signers' shares of w, and
takes this sum less the values of the others. It reads the other signers' streams from their listed commitments
(`looks`), and sends the offsets that lead from the sum to the rounded w that it recovers in step W2. It names the
message only if all honest signers have the same W1 data. -/
def moment (a : At S) (W : Content S) (m : Bytes) (body : Rounded) : Lower C S Pads :=
  let x := Input.w W.toFixed a.i; let P := W.task.set
  if s.Last R x a.party then do
    let y ← s.looks (P.erase a.party) (.w (W.rid N) a.i) (W.reply a.i).2
    let w ← summed W.task (.moment ⟨(W.rid N, a.i), s.base W.task W.seals + a.i / 7, position a.i, P,
      fun k => if k = a.party then a.run else ((s.sent x k).getD 0).1,
      if ∀ k ∈ (x.hon R).erase a.party, s.content W.toFixed a.i k = some W then some m else none,
      (s.rest R x a.party + a.toward (x.name N)).1, (W.reply a.i).1 - ∑ k ∈ P.erase a.party, (y k).2 - body⟩)
    pure ((w.getD 0, 0) + s.rest R x a.party)
  else sample (unif Pads)
/-- The stream to which a party opens its commitment to the coin. It is uniform unless the party is the last honest signer
to open on this task and list. The last one reads the other signers' pieces from their listed commitments (`looks`),
asks below for a new batch, names the bytes around its piece, and takes the piece from the reply. -/
def piece (j : Graupel.Party) (U : Task) (L : Listed Dig) : Lower C S ((Dig × Rounded) × Late C S) :=
  let t := { s with shown := (U, L, j) :: s.shown }
  if ∀ k ∈ (U.hon R).erase j, (U, L, k) ∈ s.shown then do
    let y ← s.looks (U.set.erase j) (.coin (N.hash (.task U))) L
    let u ← summed U (.more ⟨N.head (N.hash (.task U)) L ++ joined (U.set.sort.filter (· < j)) fun k => (y k).1,
      joined (U.set.sort.filter (j < ·)) fun k => (y k).1, U.nb⟩)
    let d ← sample (unif Rounded)
    pure ((u.getD 0, d), { t with base := update s.base U (update (s.base U) L s.made), made := s.made + U.nb + 1 })
  else (·, t) <$> sample (unif _)
/-- Notes what a passed request changed: the added errors, the committee and party of a process that gave its list, and a
record that was written. -/
def passed : (x : Pass S) → x.ask.Reply → Late C S
  | .add e, true => { s with e := e }
  | .list p _, some y => { s with writes := update s.writes p (some (y.1.task.target, y.2.1)) }
  | .hand (.write p name), some true => { s with written := (s.writes p).elim [] (fun y => [(y.1, name, y.2)]) ++ s.written }
  | _, _ => s
end Late
/-- The answer to one call of `control`, on the table with the added errors. -/
def imitating (T₀ : Table E) (x : Op C S) (s : Late C S) : Lower C S (x.Reply × Late C S) := let T := added T₀ s.e
  match x with
  | .ora (.inl z) => (·, s) <$> call (Sum.inl (Held.Ask.sum (.ora z) 0 0))
  | .ora (.inr c) => (·, s) <$> s.lots.read cell c.1 c.2
  | .pass x => (fun y => (y, s.passed x y)) <$> call (Sum.inl x.ask)
  | .coin r j U => ((handle none r).filter fun _ => decide ((U.target, U.name, j) ∈ s.written ∨
      U.target = 0 ∧ U.name = 0 ∧ R.targets.Honest 0 j)).elim (pure (none, s)) fun h =>
      (fun y => (y.1.map (·.1), { s with lots := y.2 })) <$> s.lots.lot (unif Dig) h (.coin (N.hash (.task U)) j) false
  | .reveal r j U L => (handle none r).elim (pure (none, s)) fun h => s.piece R N j U L >>= fun y => y.2.opening h y.1
  | .test st c seed => (fun y => (y.1, { s with lots := y.2 })) <$> s.lots.test cell true st c seed
  | .fix a B => a.handle.elim (pure (none, s)) fun h =>
      (fun y => (y.1.map fun y => (y.1, (y.2.getD 0).2),
        { s with lots := y.2, body := y.1.elim s.body fun y => update s.body h (y.2.getD 0) })) <$>
        s.lots.lot (unif Dig) h (.w (B.rid N) a.i a.party) true
  | .opens a W m => a.handle.elim (pure (none, s)) fun h => s.moment R N a W m (s.body h).2 >>= fun u =>
      Late.opening { s.note (.w W.toFixed a.i) a u with
        content := update s.content W.toFixed (update (s.content W.toFixed) a.i (update (s.content W.toFixed a.i) a.party
          (some W))) } h (s.body h - (0, roundTo 14 (u + a.toward ((Input.w W.toFixed a.i).name N)).1))
  | .tell a W r o => let x := a.onL T W r o
      (fun u => ((u + a.toward (x.name N)).2.1, s.note x a u)) <$> if s.Last R x a.party then
        (fun y => (0, y.getD 0, 0) + s.rest R x a.party) <$> summed W.task (.tell (W.rid N, a.i)) else sample (unif Pads)
  | .close a W r o ls l' => let x := a.onLock T W r o ls l'; let x' := a.onZ T W r o ls
      (fun u => (((u.1 + a.toward (x.name N)).2.2.1, (u.2 + a.toward (x'.name N)).2.2.2), (s.note x a u.1).note x' a u.2)) <$>
      if s.Last R x' a.party then sample (unif Pads) >>= fun u =>
        (fun y => (if s.Last R x a.party then (0, 0, (y.getD 0).1, 0) + s.rest R x a.party else u,
          (0, 0, 0, (y.getD 0).2) + s.rest R x' a.party)) <$> summed W.task (.close (W.rid N, a.i) l')
      else do pure (← sample (unif Pads), ← sample (unif Pads))
/-- **The honest parties' secret steps, with no share.** The layer answers the calls of `control` on the game
`handedWith`. It first reads A and the uniform halves of the table by three oracle calls. Oracle calls, added errors,
steps of resharing and lists go below, apart from calls of the commitment oracle, which the layer answers itself. Each
such call searches the list of all openers shown so far. The layer refuses to start a batch at a party with no record.
A commitment to a piece of the coin or to a share of w is a uniform digest, with a uniform body for w, and needs no
call below. At the opening the layer draws the opener and programs the oracle there, so the committed value is chosen
at that time. A test of an honest commitment fails unless it uses that opener. For the opening of w, the share of v,
and the lock with the share of z, each honest signer but the last to send on the same input gets a uniform value. For
the last, the layer asks below for the sum over honest signers and subtracts the values that it drew for the others,
since the pads between honest signers add up to zero. To each value it adds the party's pads toward corrupt signers,
which the caller named at the start of the run. The last opening of w names the message below only if all honest
signers ran W1 on the same data. The layer draws each piece of the coin itself, apart from that of the last honest
signer to open on a list of commitments, which comes from below. At a last opening, of w or of a piece, it reads the
streams of the other signers, corrupt ones among them, from their listed commitments with no opener. A sum or a piece
that is refused below counts as 0. At step W3 it asks below for both sums at the last honest message on the
input for z. If some honest signer sent its lock on another input, since its build gave another encryption of v or other
halves c1, the layer drops the sum of the locks and sends a uniform value. With other encryptions of v it asks for no sum
for v at step W2. To name inputs the layer calls the evaluator for the encryption of v at
steps W2 and W3, and for that of 1 - b at step W3. There it also forms the party's five products, hashes their halves c1
and the list of these hashes (six more hashes), keeps the five halves in its state, and computes the encryption of
c s1 / q. It evaluates no block. It returns the caller's output and drops the log. -/
def _root_.Graupel.Reductions.toHanded (C : Caps) (α : Type) : Layer (Table E × (Graupel.Party → S.Share)) (Op.Reply (C := C) (S := S)) (α × List (Graupel.Party × Content S))
    (Given S) (Held.Ask.Reply (S := S)) α where
  σ := Table E × Late C S
  Z := Commit.Own (seals C E)
  V := Own.Ans _
  ν := Own.dist _
  first i := do
    let up (z : Sign.Top) : Lower C S (z.Ans E) := call (Sum.inl (Held.Ask.sum (.ora z) 0 0))
    let A ← up (.inr (.a i.1.rho)); let a ← up (.inr (.main i.1.seed)); let a' ← up (.inr (.sub i.1.seed))
    let T : Table E := ⟨i.1, A, a, a'⟩
    pure ((T, i.2), T, ⟨.start _, 0, [], 0, 0, fun _ _ => none, fun _ _ _ => none, 0, fun _ => none, []⟩)
  host x s := (fun r => (r.1, s.1, r.2)) <$> imitating R N s.1 x s.2
  last o _ := pure o.1
end Graupel.Proof.Two.Whole.Wide
