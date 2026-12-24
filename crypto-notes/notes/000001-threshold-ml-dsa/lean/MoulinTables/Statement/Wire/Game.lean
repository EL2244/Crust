import MoulinTables.Statement.Wire.Rings
import MoulinTables.Statement.Signers

/-! # Frazil on messages: three rounds

Key generation and batches stay ideal, and give points. Commit, List, Mask and Release are now messages of honest preparers, and Reclaim tests a
showing, as in sections 2 and 3 of proofs/frazil.md. The preparers keep the marks and lists of `Book.step`. The ideal List and Mask
answer with zeros, which show only that all honest signers have sent on one view. The ideal Commit and verdict do not answer. The adversary adds messages up as it likes, and reports
any values. All else is as in `Claims`: one key, static corruption, classical calls, a uniform matrix, exact noise and no copy of memory.

* Pair keys and seeds are ideal. The pads of honest pairs and the hidden values of keys, seeds and blinds are random functions of their labels,
  which nobody else calls. Pads with a corrupt party are known, and are left out.
* A label holds the view in place of its digest, and the keys of a chain in place of the chain value. Collisions of digests and of chain values, and
  calls that guess one, are not priced.
* A term of Commit for `w` is sent whole, where proofs/frazil.md sends its top digits.
* The first pass on an item names its points, its slot, the moves (zero in that file) and the keys and seeds of owners in `C⁺`. The first pass of all
  names the points of the key.
* A false showing closes nothing, where that file closes the list. The adversary may close it itself. A label does not hold the challenges and offsets,
  which that file also hashes, and which follow from the view.
* The coin has 512 bits, and a reported coin has the same form. This is the coin of that file where `K` has `2^256` elements, or where the profile
  takes twice 256 bits a piece. A coin from all of `K²` at `2^260` elements is not covered.
* Options (2), (4) and (5) are not covered, and the inexact draw of layout (1) is not priced. -/
noncomputable section
namespace MoulinTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
variable {p : Profile} (R : Rings p)

/-! ## What a view fixes -/
section
variable (v : View p)
/-- The number of positions that were masked before the last request. -/
def done : ℕ := (v.steps.dropLast.map (·.2)).sum
/-- The number of positions whose bodies were sent before it. The positions between are released now. -/
def sent : ℕ := (v.steps.dropLast.dropLast.map (·.2)).sum
def Released (i : ℕ) : Prop := sent v ≤ i ∧ i < done v
/-- The positions that are masked now. -/
def Masked (i : ℕ) : Prop := done v ≤ i ∧ i < (v.steps.map (·.2)).sum
/-- The reported number `D*` of a position. -/
def reported (i : ℕ) : Fp := (v.steps.flatMap (·.1)).getD i 0
/-- The first position of each group that is not empty. -/
def starts : ℕ → List ℕ → List ℕ | _, [] => [] | s, n :: l => (if n = 0 then [] else [s]) ++ starts (s + n) l
def position (i : ℕ) : Position := v.list.positions.getD i ⟨0, 0, 0⟩
end

/-! ## Oracles -/
/-- The label of a round of messages. -/
inductive Label (p : Profile) | commit (a : Name) | list (l : Listing p) | step (v : View p)
/-- The padded terms of a later request: toward each key `ξ`, for each Mask, toward each key `ξ'`, and in each body toward each seed. -/
abbrev Terms := (p.Party → R.K) × (Fin 16 → Fp) × (p.Party → R.L) × (Fin 16 → p.Party → R.K)
abbrev Label.Msg : Label p → Type | commit _ => Vec 5 Fq × Vec 6 Fq | list _ => R.K × R.K | step _ => Terms R
instance (l : Label p) : AddCommGroup (l.Msg R) := match l with | .commit _ | .list _ | .step _ => inferInstance
/-- The keys of a chain: `ξ`, the keys `ξ'` of a keeper and the reject seeds of the earlier positions. -/
abbrev Chain := R.K × List R.L × List R.K
/-- The oracle `Hash`: the stream over a body, and the stream over the point of a response. -/
inductive Hash | body (v : View p) (i : Fin 16) (j : p.Party) (k : Chain R) | lock (v : View p) (i : Fin 16) (j : p.Party) (k : R.K)
/-- All oracles beside `H` and `H₊`. -/
inductive Table | hash (z : Hash R) | pads (l : Label p) | coinKeys (n : Name) | kitKeys (κ : Name)
variable {R} in
abbrev Hash.Val : Hash R → Type | body .. => (p.Party → R.K) × Vec 5 Fq | lock .. => Vec 5 Fq
variable {R} in
abbrev Table.Val : Table R → Type
  | hash z => z.Val | pads l => Sym2 p.Party → l.Msg R | coinKeys _ => CoinKeys R | kitKeys _ => KitKeys R
variable {R} in
/-- Each value is uniform. -/
def Table.law : (z : Table R) → PMF z.Val
  | hash (.body ..) | hash (.lock ..) | pads (.commit _) | pads (.list _) | pads (.step _) | coinKeys _ | kitKeys _ => unif _
/-- Code that calls a family `Q` of calls and the further oracles. -/
abbrev With (Q : Type) (A : Q → Type) := Prog (Q ⊕ Table R) (Two A Table.Val)
variable {R} in
def look {Q : Type} {A : Q → Type} (z : Table R) : With R Q A z.Val := call (R := Two A Table.Val) (.inr z)

/-! ## Terms -/
/-- The values that terms read: the key, `μ`, the coin, and `û`, `r̂` and the verdict bits. -/
structure Values where
  (s₁ : Vec 5 Fq := 0) (gram : Fin 256 → Fp := 0) (μ : Name → Vec 5 Fq := 0) (toss : Name → R.K × R.K := 0)
  (second : Name → Fin 256 → Fp := 0) (mask : Name → Fp := 0) (bit : Name → Fin 128 → R.K := 0)
/-- The public values that terms read: the matrix, the named points of the key and of the items, and the challenges of the masked positions. -/
structure Setting where (A : Mat) (key : Named R) (named : Item → Named R) (chals : List Chal)
/-- The hidden keys of the coin and of the kits of a list. -/
abbrev Secrets := CoinKeys R × (Fin 16 → KitKeys R)
variable {R} (C C' : Finset p.Party)
def secretsOf {Q : Type} {A : Q → Type} : Label p → With R Q A (Secrets R)
  | .step v => do pure (← look (.coinKeys v.list.coin), ← each 16 fun i => look (.kitKeys (position v i).kit))
  | _ => pure 0
namespace Setting
variable (σ : Setting R) (v : View p)
def coin : Named R := σ.named (.coin v.list.coin)
def kit (i : ℕ) : Named R := σ.named (.kit (position v i).kit)
def attempt (i : ℕ) : Named R := σ.named (.attempt (position v i).attempt)
/-- The point of `j` of `T(c*) + r̂` at a position. -/
def masked (o : Values R) (i : ℕ) (j : p.Party) : R.L :=
  Wire.masked C' σ.key (σ.attempt v i) (σ.kit v i) o.gram (o.second (position v i).attempt) (o.mask (position v i).kit) (σ.chals.getD i 0) j
/-- The point of `j` of the response at a position. -/
def response (o : Values R) (i : ℕ) (j : p.Party) : Vec 5 Fq :=
  Wire.response C' σ.key (σ.attempt v i) o.s₁ (o.μ (position v i).attempt) (σ.chals.getD i 0) j
/-- The chain of `j` at the body of position `i`. -/
def chain (s : Secrets R) (i : Fin 16) (j : p.Party) : Chain R := ((σ.coin v).gateKey C' s.1 j,
  if j ∈ keepers v.list.signers then (starts 0 (v.steps.dropLast.map (·.2))).map fun n => (σ.kit v n).guardKey C' (s.2 (.ofNat 16 n)) j else [],
  (List.range i).map fun n => ((σ.kit v n).seeds C' (s.2 (.ofNat 16 n)) j).1)
end Setting
/-- The index `j₀` of the verdict bit for the number `D`. -/
def cellOf (p : Profile) (D : Fp) : Fin 128 := .ofNat 128 (index p.seeds D % 128).toNat
/-- The senders of each entry of a message. `g O` gives the entries for the senders `O`. An entry that `j` does not send is zero. -/
def Label.gather (j : p.Party) : (l : Label p) → (Finset p.Party → l.Msg R) → l.Msg R
  | commit a, g => (fun i => if j ∈ p.wide a i then (g (p.wide a i)).1 i else 0, fun i => if j ∈ p.narrow a i then (g (p.narrow a i)).2 i else 0)
  | list l, g => g l.signers
  | step v, g => let S := v.list.signers; let m := g S
    (fun l => if sent v = 0 ∧ 0 < done v ∧ l ∈ S then m.1 l else 0, fun i => if Masked v i then m.2.1 i else 0,
      fun l => if sent v < done v ∧ l ∈ keepers S then m.2.2.1 l else 0, fun i l => if Released v i ∧ l ∈ S then m.2.2.2 i l else 0)
/-- The term of `j` among the senders `O`, with the noise `y`. -/
def term (σ : Setting R) (o : Values R) (y : Pair) (s : Secrets R) (j : p.Party) : (l : Label p) → Finset p.Party → l.Msg R
  | .commit a, O => let μ := (σ.named (.attempt a)).atZero C' (o.μ a) j; let w := R.ptsQ.weight 0 O j
    (modq y.1 - fun i => w * μ i, modq y.2 + fun i => w * σ.A.app μ i)
  | .list l, O => let m := σ.named (.coin l.coin); let w := R.ptsK.weight 0 O j
    (w * R.ptsK.fill 0 C' (o.toss l.coin).1 (m.toss · |>.1) j, w * R.ptsK.fill 0 C' (o.toss l.coin).2 (m.toss · |>.2) j)
  | .step v, O =>
    let k (a x : R.K) (y : p.Party → R.K) := R.ptsK.fill a C' x y j; let l (x : R.L) (y : p.Party → R.L) := R.ptsL.fill 0 C' x y j
    let c := σ.coin v; let κ := o.toss v.list.coin; let first := σ.kit v (sent v)
    (fun g => R.ptsK.weight 0 O j * (k 0 (c.gateKey C' s.1 g) ((c.gate g).2 · |>.1) +
        k 0 (s.1 g).2.1 ((c.gate g).2 · |>.2.1) * (k 0 κ.1 (c.toss · |>.1) - (R.enc v.toss).1) +
        k 0 (s.1 g).2.2 ((c.gate g).2 · |>.2.2) * (k 0 κ.2 (c.toss · |>.2) - (R.enc v.toss).2)),
      fun i => R.pr (R.ptsL.weight 0 O j * σ.masked C' v o i j),
      fun g => R.ptsL.weight 0 O j * (l (first.guardKey C' (s.2 (.ofNat 16 (sent v))) g) ((first.guard g).2 · |>.1) +
        ∑ i ∈ univ.filter fun i : Fin 16 => Released v i, l (s.2 i g).2.2 (((σ.kit v i).guard g).2 · |>.2) * (σ.masked C' v o i j - R.up (reported v i))),
      fun (i : Fin 16) g => let n := σ.kit v i; let a := R.slotK n.slot; let b := cellOf p (reported v i)
        R.ptsK.weight a O j * (k a (n.seeds C' (s.2 i) g).1 ((n.seed g).2 · |>.1) +
          k a (o.bit (position v i).kit b) (n.bit b) * k a (n.seeds C' (s.2 i) g).2 ((n.seed g).2 · |>.2)))
/-- A message: the padded terms, and the points of responses in bodies. -/
abbrev Message (R : Rings p) := (l : Label p) × l.Msg R × (Fin 16 → Vec 5 Fq)
/-- The points of the responses under their locks. -/
def locked {Q : Type} {A : Q → Type} (σ : Setting R) (o : Values R) (s : Secrets R) (j : p.Party) : Label p → With R Q A (Fin 16 → Vec 5 Fq)
  | .step v => each 16 fun i => if Released v i then
      (σ.response C' v o i j + ·) <$> look (.hash (.lock v i j ((σ.kit v i).accept C' (s.2 i) j))) else pure 0
  | _ => pure 0
/-- The streams over the bodies. -/
def streams {Q : Type} {A : Q → Type} (σ : Setting R) (s : Secrets R) (j : p.Party) :
    (l : Label p) → With R Q A (l.Msg R × (Fin 16 → Vec 5 Fq))
  | .step v => (fun b => (Label.gather j (.step v) fun _ => (0, 0, 0, fun i => (b i).1), fun i => (b i).2)) <$>
      each 16 fun i => if Released v i then look (.hash (.body v i j (σ.chain C' v s i j))) else pure 0
  | _ => pure 0
/-- The message of `j` under the label `l`: its term plus its pads with the other honest senders, with locks and streams. -/
def send (σ : Setting R) (o : Values R) (y : Pair) (j : p.Party) (l : Label p) : With R Bytes (fun _ => Out) (l.Msg R × (Fin 16 → Vec 5 Fq)) := do
  let s ← secretsOf l; let pads ← look (.pads l)
  let m := l.gather j fun O => term C' σ o y s j l O + ∑ i ∈ (O \ C).erase j, signed j i (pads s(j, i))
  pure ((m, ← locked C' σ o s j l) + (← streams C' σ s j l))

/-! ## The game -/
variable (R) in
/-- The adversary calls `Hash`, has a party send its Commit, shows a party an accept seed, or makes another call of the game on ideal steps. A call
comes with named values, which `hold` alone reads. -/
inductive Move
  | hash (z : Hash R) | commit (j : p.Party) (a : Name) | show (j : p.Party) (n i : ℕ) (k : R.K) | call (x : Call p) (named : Option Item → Named R)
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
/-- Commit, the verdict and Reclaim have no ideal call here, and a party takes `w*` only after its own Commit. -/
def Admits : Call p → Prop | .commit .. | .ask _ | .reclaim .. => False | .take j a _ => (j, a) ∈ W.committed | _ => True
def at' (y : Option Item) : Named R := (W.named y).getD {}
def setting (chals : List Chal) : Setting R := ⟨(W.book.key.map (·.1.2)).getD 0, W.at' none, fun y => W.at' (some y), chals⟩
/-- The record after a call with the reply `r` and the book `B`, and the sender, label and challenges of the message that this call sends. -/
def note (named : Option Item → Named R) (B : Book p) : (x : Call p) → x.Reply → Desk R × Option (p.Party × Label p × List Chal)
  | .hold j y, _ => ({ W with
      book := B, named := fun k => if B.mark j y ≠ none ∧ (k = none ∨ k = some y) then some ((W.named k).getD (named k)) else W.named k }, none)
  | .list j l, some _ => ({ W with book := B }, some (j, .list l, []))
  | .step j n .., some _ => ({ W with book := B }, (B.lists j n).map fun o => (j, .step o.view, o.chals))
  | _, _ => ({ W with book := B }, none)
/-- Party `j` has passed the batch of the attempt and has not sent its Commit. -/
def Waits (j : p.Party) (a : Name) : Prop := W.book.mark j (.attempt a) = some .waits ∧ (j, a) ∉ W.committed
/-- The kit at position `i` of the list that `j` keeps under the coin `n`. -/
def kitAt (j : p.Party) (n i : ℕ) : Option Name := (W.book.lists j n).bind fun o => if i < o.sent then some (position o.view i).kit else none
end Desk
/-- The fixed answers of the ideal steps that messages replace. -/
def blank : (x : Ask p) → x.Reply
  | .key | .verdict .. => none | .coin _ => () | .nonce .. | .kit .. | .commit .. | .plus .. | .complete _ | .mask .. => 0
/-- The ideal steps that stay. -/
def Stays : Ask p → Bool | .commit .. | .complete _ | .mask .. | .verdict .. => false | _ => true
/-- The true values. -/
def values (key : Key) (V : Vault p) : Values R where
  s₁ := modq key.2.1
  gram i := Row.three.gain * gram key.2 i
  μ a := (V.nonces a).mask
  toss n := R.enc (V.coins n)
  second a := (V.nonces a).second
  mask κ := (V.kits κ).mask
  bit κ b := if (V.kits κ).Passes .three b.val then 1 else 0
variable (Q : ℕ)
/-- A step of the book, in which the parties of `F` may reclaim. -/
def booked (key : Key) (F : Finset p.Party) (x : Call p) (s : Desk R × Vault p) : With R Bytes (fun _ => Out) ((x.Reply × Book p) × Vault p) :=
  (Book.step C F Q x s.1.book).serve (σ := Vault p) (fun
    | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
    | .inr z, V => if Stays z then sample (Vault.answer key z V) else pure (blank z, V)) s.2
/-- One move under a key. The first Commit on an attempt counts against the cap. -/
def move (key : Key) : (x : Move R) → Desk R × Vault p → With R Bytes (fun _ => Out) (x.Reply × Desk R × Vault p)
  | .hash z, s => (·, s) <$> look (.hash z)
  | .commit j a, (W, V) => if W.Waits j a then do
      let m := W.at' (some (.attempt a))
      let ((_, B), _) ← booked C Q key C' (.commit a (m.split C' a)) (W, V)
      if a ∈ B.committed then do
        let y ← sample (m.noise C' a (V.nonces a).x j); let u ← send C C' (W.setting []) (values key V) y j (.commit a)
        pure (some ⟨.commit a, u⟩, { W with book := B, committed := insert (j, a) W.committed }, V)
      else pure (none, W, V)
    else pure (none, W, V)
  | .show j n i k, (W, V) => (W.kitAt j n i).elim (pure (False, W, V)) fun κ => do
      if k = (W.at' (some (.kit κ))).accept C' (← look (.kitKeys κ)) j then
        (fun r => (True, { W with book := r.1.2 }, V)) <$> booked C Q key univ (.reclaim j n i) (W, V)
      else pure (False, W, V)
  | .call x named, (W, V) => if W.Admits x then do
      let ((r, B), V) ← booked C Q key C' x (W, V)
      let (W, sends) := W.note named B x r
      match sends with
      | some (j, l, chals) => (fun u => ((r, some ⟨l, u⟩), W, V)) <$> send C C' (W.setting chals) (values key V) 0 j l
      | none => pure ((r, none), W, V)
    else pure ((x.refuse, none), W, V)
/-- The game of `Statement/Signers` on messages, for a set `C' = C⁺` of `f` holders. -/
def game (A : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), W, _) ← aside Table.law (A.serve (σ := Desk R × Vault p) (fun
    | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Q key x s) ({}, {}))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)

end MoulinTables.Wire
