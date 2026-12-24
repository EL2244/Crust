import LargeFew.Statement.Wire.Rings

/-! # Frazil for large groups with few signers, on messages: the game

Key generation and batches stay ideal, and give points to the helpers. Salts, the hand-off, Take and steps 1 to 6 of Statement/Signers are messages and tests here. Honest parties
keep the memory of Book.step, and read nothing of the records of the functionality. The adversary adds messages up as it
likes, and tells any values. All else is as in Claims: one key, static corruption, classical calls, a uniform matrix, exact noise, ideal salts and digests, and no
copy of memory.

* Layer keys and own keys are ideal. Streams, pads and MACs of honest pairs, seeds and keys of honest signers, and what a batch draws for a kit are random functions
  of their labels, which nobody else calls. Streams, pads and MACs with a corrupt end are known and are left out. Most enter messages as known terms. A stream
  from a corrupt helper enters the terms for ξ_l before the cut. LargeFew/Known/Statement carries the bounds to messages that hold these streams, the pads among
  makers and the MACs of a hand-off, for one run of pair keys and values that are fixed before the game. No claim covers values that a corrupt party picks from
  answers in the game, or pads between an honest and a corrupt signer.
* Distinct values read independent streams by their types. The rules on labels, which make this true in bytes, are assumed.
* A label holds the view in place of d, and the keys of a chain in place of the chain value. Collisions of these digests and of roots, and calls that guess one, are
  not priced. Commitments to seeds are values of Hash, and their collisions are priced.
* The first hand-off on a name names the points of C⁺, and draws the noise of all honest makers under this name. A maker reads its own noise when it hands off, and
  nothing else reads it.
* The centres of the noise stay ideal. They come from shares that the adversary names and that are put right, as in Commit on the ideal steps, and not from points.
* A term d_a is sent whole, and is not cut to its top digits. Streams are added to the values that they hide.
* Signers read the true key. The record of a key at an outside signer is left out. -/
noncomputable section
namespace LargeFew.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name Position)
open LargeTables (Long)
open Moulin (Digits)
variable {p : Profile} (R : Rings p)

/-! ## Oracles -/
/-- A tag of 16 bytes. -/
abbrev Tag := Fin 128 → ZMod 2
/-- The padded values of a message. -/
abbrev Msg := Parts R (Cut R)
instance : Fintype (Cut R) := inferInstance
instance : Fintype (Msg R) := inferInstance
/-- The chain value of a body: ξ and σ⁰ of each earlier position, and ξ of its own step. -/
abbrev Chain := List (Xi R.w R.s × R.K) × Xi R.w R.s
/-- The oracle Hash: a commitment, and the stream of a body, the stream of a lock and a tag, on the view that sent the body. -/
inductive Hash
  | commit (j : p.Signer) (salt i : ℕ) (e : Word) | body (v : View p) (i : ℕ) (j : p.Signer) (k : Chain R)
  | lock (v : View p) (i : ℕ) (j : p.Signer) (k : R.K) | tell (v : View p) (i : ℕ) (j : p.Signer) (k : R.K)
/-- All oracles beside H and H₊. Only Hash is public. The last three are read by the translator alone. -/
inductive Table
  | hash (z : Hash R) | streams (x : p.Req) | makers (x : p.Req) (a : Name) | mac (x : p.Req) (a : p.Helper) (j : p.Signer) | guards (κ : Name)
  | seed (j : p.Signer) (salt i : ℕ) | pads (v : View p) | xi (v : View p) (l : p.Signer) | sigma (v : View p) (i : ℕ) (l : p.Signer) (b : Bool)
  | rows (x : p.Req) | seal (j : p.Signer) (salt i : ℕ) | ahead (v : View p) (i : ℕ) (j : p.Signer)
variable {R}
abbrev Hash.Val : Hash R → Type | commit .. => Digest | body .. => (p.Signer → Bool → R.K) × Tag | lock .. => Vec 5 Fq | tell .. => Tag
abbrev Table.Val : Table R → Type
  | hash z => z.Val | streams _ => p.Helper → p.Signer → Rows R | makers .. => Sym2 p.Helper → Vec 6 Fq | mac .. | seed .. => Word | guards _ => Guards R
  | pads _ => Sym2 p.Signer → Msg R | xi .. => Xi R.w R.s | sigma .. => R.K | rows _ => p.Helper → Rows R | «seal» .. => Digest | ahead .. => Vec 5 Fq
def Hash.law : (z : Hash R) → PMF z.Val | commit .. | body .. | lock .. | tell .. => unif _
/-- Each value is uniform. -/
def Table.law : (z : Table R) → PMF z.Val
  | hash z => z.law | streams _ | makers .. | mac .. | guards _ | seed .. | pads _ | xi .. | sigma .. | rows _ | «seal» .. | ahead .. => unif _
variable (R) in
/-- Code that calls a family X of calls and these oracles. -/
abbrev With (X : Type) (Y : X → Type) := Prog (X ⊕ Table R) (Two Y Table.Val)
variable {X : Type} {Y : X → Type}
def look (z : Table R) : With R X Y z.Val := call (R := Two Y Table.Val) (.inr z)
variable (C C' : Finset p.Helper) (Cs : Finset p.Signer)

/-! ## What a helper sends -/
variable (R) in
/-- The hand-off: rows with the messages for y, the terms d_a by group and slot, and the MACs. -/
structure Handed where (rows : Rows R) (terms : Fin p.most → Slot R → Vec 6 Fq) (macs : p.Signer → Word)
/-- A value for each attempt of the request, by group and slot. -/
def eachAttempt {M : Type → Type _} [Monad M] {A : Type} [Zero A] (x : p.Req) (f : Name → M A) : M (Fin p.most → Slot R → A) :=
  each p.most fun g => each R.κ fun s => if g ∈ x.groups ∧ s.val < x.slots then f (nameOf x.attempts g s) else pure 0
/-- The honest makers in R₂. -/
def makers (x : p.Req) (n : Name) : Finset p.Helper := univ.image (p.maker x n) \ C
/-- The MACs of a toward the honest members of S, but for itself. -/
def macs (x : p.Req) (a : p.Helper) : With R X Y (p.Signer → Word) :=
  each p.N' fun j => if j ∈ x.signers \ Cs ∧ p.self j ≠ some a then look (.mac x a j) else pure 0
/-- The rows and terms of a on the name x. -/
def hand (key : Key) (V : Vault p) (ν : Named R) (x : p.Req) (a : p.Helper) : With R X Y (Rows R × (Fin p.most → Slot R → Vec 6 Fq)) := do
  let G ← each p.most fun o => each R.κ fun s => if o ∈ x.wires ∧ s.val < x.slots then look (.guards (nameOf x.kits o s)) else pure 0
  let m := Wires.fill C' x.slots (truth x ν key.2 V.nonces V.kits G) (modq key.2.1) ν.points a
  let y (n : Name) : Pair := ∑ t with p.maker x n t = a, V.noise x n t
  let r ← look (.streams x)
  let d ← eachAttempt x fun n => if a ∈ makers C x n then
      (fun pad => image key.1.2 (y n) + ∑ l ∈ (makers C x n).erase a, signed a l (pad s(a, l))) <$> look (.makers x n) else pure 0
  pure (sentBy x a (m.rows (fun g s => modq (y (nameOf x.attempts g s)).1) - ∑ j ∈ x.signers \ Cs, r a j), d)

/-! ## What a signer sends -/
variable (R) in
/-- A message for steps 2 to 4: the padded values, with the streams of the bodies over the last part, and the tags under these streams. -/
abbrev Message := Msg R × (Fin 16 → Tag)
/-- The keys that l adds to its own terms for l. -/
def keys (v : View p) (l : p.Signer) : With R X Y (Parts R R.P) := do
  let ξ ← if ∃ i, Answers v i then look (.xi v l) else pure 0
  let σ : Fin 16 → Bool → R.K ← each 16 fun i => if Answers v i then do
      let a : R.K ← look (.sigma v i l false); let b : R.K ← look (.sigma v i l true); pure fun c => if c then b else a
    else pure 0
  pure (only v (0, 0, Pi.single l (R.wide.top ξ), fun i => Pi.single l (σ i)))
/-- The chain value of j at the body of position i. -/
def chain (v : View p) (i : ℕ) (j : p.Signer) : With R X Y (Chain R) := do
  pure (← (List.range i).mapM fun n => do pure (← look (.xi (home v n) j), ← look (.sigma (home v n) n j false)), ← look (.xi v j))
/-- The streams over the bodies, with the tags. -/
def bodies (v : View p) (j : p.Signer) : With R X Y (Message R) := do
  let b : Fin 16 → (p.Signer → Bool → R.K) × Tag ← each 16 fun i => if Answers v i then do
      let tag : Tag ← look (.hash (.tell v i j (← look (.sigma v i j true))))
      (· + (0, tag)) <$> look (.hash (.body v i j (← chain v i j)))
    else pure 0
  pure (only v (0, 0, 0, fun i => (b i).1), fun i => (b i).2)
/-- The shares of j under the name x, in each slot. -/
def shares (x : p.Req) (j : p.Signer) : With R X Y (Slot R → Rows R) := (fun r => weigh x C (r · j)) <$> look (.streams x)
/-- The terms for ξ_l are cut before the pad. -/
def clip (m : Parts R R.P) : Msg R := (m.1, m.2.1, fun l => cut (m.2.2.1 l), m.2.2.2)
/-- The message of j on the view v. -/
def send (j : p.Signer) (v : View p) : With R X Y (Message R) := do
  let t := terms (← shares C v.list.coin.1 j) v + (← keys v j); let pad ← look (.pads v)
  pure ((only v (clip t + ∑ l ∈ (v.list.signers \ Cs).erase j, signed j l (pad s(j, l))), 0) + (← bodies v j))
/-- The response of j at position i, on the view v that sent the body. -/
def respond (j : p.Signer) (v : View p) (i : ℕ) : With R X Y (Vec 5 Fq) := do
  let z := response (← shares C v.list.coin.1 j) v i
  (z + ·) <$> look (.hash (.lock v i j (← look (.sigma v i j true))))

/-! ## The game -/
variable (R) in
/-- The adversary calls Hash, has a helper hand off, has a signer draw a salt, tells a signer values that it tests or that a label holds, or makes another call of the
game on ideal steps. -/
inductive Move
  | hash (z : Hash R) | hand (a : p.Helper) (x : p.Req) (ν : Named R) | draw (j : p.Signer) (coins : ℕ)
  | take (j : p.Signer) (x : p.Req) (w : Name → Digits) (mac : Word)
  | list (j : p.Signer) (n : Coin p) (msg : Bytes) (root : p.Signer → Digest) (pairs : List (Name × Name)) | seeds (j : p.Signer) (n : Coin p) (e : Seeds p)
  | step (j : p.Signer) (n : Coin p) (said : p.Said) (count : ℕ) | respond (j : p.Signer) (n : Coin p) (i : ℕ)
  | show (j : p.Signer) (n : Coin p) (i : ℕ) (k : R.K) | call (x : Call p)
abbrev Move.Reply : Move R → Type
  | hash z => z.Val | hand .. => Option (Handed R) | draw .. => Option (ℕ × (Fin p.most → Digest)) | take .. | seeds .. | «show» .. => Prop
  | list .. => Option Word | step .. => Option (Message R) | respond .. => Option (Vec 5 Fq) | call x => x.Reply
variable (R) in
abbrev Player (α : Type) := Prog (Bytes ⊕ Move R) (Two (fun _ => Out) Move.Reply) α
/-- The calls that stand here as they are. -/
def Plain : Call p → Prop
  | .key | .nonce _ | .kit _ | .plus .. | .batch .. | .hold .. | .erase _ | .close .. | .spend .. | .restart _ => True | _ => False
/-- The sum of the MACs of all other honest members of L. -/
def macsHold (j : p.Signer) (x : p.Req) (mac : Word) : With R X Y Prop :=
  (fun g => mac = ∑ a, g a) <$> each p.N fun a => if a ∈ x.helpers \ C ∧ p.self j ≠ some a then look (.mac x a j) else pure 0
/-- The commitments that the told seeds give. The oracle is read through ask. -/
def opening (ask : p.Signer → ℕ → ℕ → Word → With R X Y Digest) (l : Listing p) (e : Seeds p) : With R X Y (p.Signer → Digest) :=
  each p.N' fun i => if i ∈ l.signers then ask i (l.coin.1.salt i) l.coin.2 (e i) else pure 0
/-- The told seeds hold the own seed at its place, are zero outside S, and their commitments c give the root. -/
def Gives (j : p.Signer) (l : Listing p) (own : Word) (e : Seeds p) (c : p.Signer → Digest) : Prop :=
  e j = own ∧ ∀ i, if i ∈ l.signers then c i = l.root i else e i = 0
variable (R) in
/-- The request holds one W* for each position that the last message masked, one e* and e'* for each that it opened, and no other. -/
def Formed (v : View p) (y : p.Said) : Prop := ∀ i : Fin 16, (¬ Masks v i → (R.form y).1 i = 0) ∧ (¬ Opens v i → (R.form y).2 i = 0)
variable (R) in
/-- The numbers D* = Tr(W*) modulo 2^64. -/
def numbers (v : View p) (y : p.Said) : List Long :=
  (List.range' v.told.length (v.picks.length - v.told.length)).map fun i => R.wide.number ((R.form y).1 (.ofNat 16 i))
variable (R) in
/-- The book, what the adversary has named, and the vault. -/
structure Desk where (book : Book p := {}) (named : p.Req → Option (Named R) := fun _ => none) (vault : Vault p := {})
variable (Q : ℕ) (key : Key)
/-- A step of the book, with the outcome gate of its test. A seed is read from the own key of the signer. -/
def booked (gate : Prop) (x : Call p) (W : Desk R) (seed : With R Bytes (fun _ => Out) Word := pure 0) : With R Bytes (fun _ => Out) (x.Reply × Desk R) :=
  (fun r => (r.1.1, { W with book := r.1.2, vault := r.2 })) <$> (Book.step C Cs Q gate x W.book).serve (σ := Vault p) (fun
    | .inl z, V => (·, V) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z)
    | .inr .seed, V | .inr (.complete ..), V => (·, V) <$> seed
    | .inr z, V => sample (Vault.answer key z V)) W.vault
/-- One move under a key. -/
def move : (x : Move R) → Desk R → With R Bytes (fun _ => Out) (x.Reply × Desk R)
  | .hash z, W => (·, W) <$> look (.hash z)
  | .hand a x ν, W => do
    let (r, W) ← booked C Cs Q key True (.hand a x) W
    if r then do
      let ν := (W.named x).getD ν
      let W ← (univ : Finset (Fin p.most × Slot R)).toList.foldlM (fun W z => let n := nameOf x.attempts z.1 z.2
        (·.2) <$> booked C Cs Q key True (.commit x n (ν.split n)) W) { W with named := update W.named x (some ν) }
      let u ← hand C C' Cs key W.vault ν x a
      (fun c => (some ⟨u.1, u.2, c⟩, W)) <$> macs Cs x a
    else pure (none, W)
  | .draw j coins, W => do
    let (r, W) ← booked C Cs Q key True (.draw j coins) W
    r.elim (pure (none, W)) fun n => (fun c => (some (n, c), W)) <$>
      each p.most fun i => if i.val < coins then do look (.hash (.commit j n i (← look (.seed j n i)))) else pure 0
  | .take j x w mac, W => do booked C Cs Q key (← if W.book.Takes j x then macsHold C j x mac else pure False) (.take j x w) W
  | .list j n msg root pairs, W => booked C Cs Q key True (.list j n msg root pairs 0) W (look (.seed j (n.1.salt j) n.2))
  -- The own seed is the one that has left on this list.
  | .seeds j n e, W => (W.book.lists j n).elim (pure (False, W)) fun v => do
    let ok ← if v.seeds = none then Gives j v.list (W.book.shown v.list j) e <$> opening (look <| .hash <| .commit · · · ·) v.list e else pure False
    booked C Cs Q key ok (.seeds j n e) W
  | .step j n y count, W => (W.book.lists j n).elim (pure (none, W)) fun v => do
    let (r, W) ← booked C Cs Q key (Formed R v y) (.step j n (numbers R v y) count y) W
    ((W.book.lists j n).filter fun _ => decide r).elim (pure (none, W)) fun v => (fun u => (some u, W)) <$> send C Cs j v
  | .respond j n i, W => do
    let (r, W) ← booked C Cs Q key True (.respond j n i) W
    ((W.book.lists j n).filter fun _ => decide r).elim (pure (none, W)) fun v => (fun u => (some u, W)) <$> respond C j (home v i) i
  | .show j n i k, W => (W.book.lists j n).elim (pure (False, W)) fun v => do
    let ok ← if p.chain ∧ i < v.answered then (k = ·) <$> look (.sigma (home v i) i j true) else pure False
    booked C Cs Q key ok (.show j n i) W
  | .call x, W => if Plain x then booked C Cs Q key True x W else pure (x.refuse, W)
/-- The game of Statement/Signers on messages, for a set C' = C⁺ of f holders. -/
def game (A : Player R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let ((msg, σ), W) ← aside Table.law (A.serve (σ := Desk R) (fun
    | .inl z, W => (·, W) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, W => move C C' Cs Q key x W) {})
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ msg ∉ W.book.signed)

end LargeFew.Wire
