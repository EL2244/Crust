import Sylvanite.Spec.Oracle
/-!
The sharing rule of Appendix F, on bytes, for any hash function `sha` with 32-byte values and any signature scheme.
The sighash is that of BIP 341 with the extension of BIP 342.
-/
open Sylvanite
namespace Upgrade.Sharing

abbrev Bytes := List UInt8
/-- Strings of `n` bytes. -/
abbrev Fixed (n : ℕ) := {b : Bytes // b.length = n}
/-- Strings whose length Bitcoin can encode. -/
abbrev Str := {b : Bytes // b.length < 2 ^ 64}
abbrev Digest := Fixed 32
abbrev Key := Fixed 48

/-- `n` in `w` bytes, little-endian. -/
def le : (w n : ℕ) → Bytes
  | 0, _ => []
  | w + 1, n => UInt8.ofNat (n % 256) :: le w (n / 256)

def num : Bytes → ℕ
  | [] => 0
  | b :: s => b.toNat + 256 * num s

/-- A string with its length in front (`CompactSize`). -/
def var (s : Str) : Bytes :=
  let n := s.1.length
  (if n < 253 then le 1 n else if n < 2 ^ 16 then 253 :: le 2 n else if n < 2 ^ 32 then 254 :: le 4 n
    else 255 :: le 8 n) ++ s.1

/-! ### Transactions and descriptions -/

/-- What an input signs of the coin that it spends. -/
structure Prevout where
  outpoint : Fixed 36
  amount : Fixed 8
  script : Str
  sequence : Fixed 4

structure Output where
  amount : Fixed 8
  script : Str

/-- An input, with all its witness elements. Among them are the script, the control block, which gives the leaf version,
and the annex. -/
structure Input extends Prevout where
  witness : List Bytes

structure Tx where
  version : Fixed 4
  locktime : Fixed 4
  ins : List Input
  outs : List Output

/-- Witness element `k` of input `i`. -/
def Tx.element (tx : Tx) (i k : ℕ) : Option Bytes := tx.ins[i]?.bind (·.witness[k]?)

/-- The description of a spend. -/
structure Desc where
  kind : UInt8
  version : Fixed 4
  locktime : Fixed 4
  /-- All inputs with the index of this one, or this one alone under `ANYONECANPAY`. -/
  ins : List Prevout × Fin (2 ^ 32) ⊕ Prevout
  /-- All outputs, the one output of `SINGLE`, or none. -/
  outs : List Output
  annex : Option Str
  leafVersion : UInt8
  script : Str
  codesep : Fixed 4

def record : UInt8 := 0x10
def reference : UInt8 := 0x20
def flags (kind : UInt8) : UInt8 := kind &&& 0x30

/-- With the flags cleared, the type is one of Taproot's seven, and not both flags are set. -/
def Allowed (kind : UInt8) : Prop := kind &&& 0xcf ∈ [0, 1, 2, 3, 0x81, 0x82, 0x83] ∧ flags kind ≠ 0x30

/-- The fields are those that the type calls for. -/
def Desc.Fits (d : Desc) : Prop :=
  Allowed d.kind ∧ (d.ins.isRight ↔ d.kind &&& 0x80 ≠ 0) ∧
    (d.kind &&& 3 = 2 → d.outs = []) ∧ (d.kind &&& 3 = 3 → d.outs.length = 1)

/-- Splits a witness into its annex, leaf version and script. -/
def parts (w : List Bytes) : Option (Option Bytes × UInt8 × Bytes) :=
  match w.reverse with
  | (0x50 :: a) :: (v :: _) :: s :: _ => some (some (0x50 :: a), v &&& 0xfe, s)
  | (0x50 :: _) :: _ :: _ => none
  | (v :: _) :: s :: _ => some (none, v &&& 0xfe, s)
  | _ => none

/-- `d` describes the spend by input `i` of `tx`. Its type and separator are free. -/
def Describes (d : Desc) (tx : Tx) (i : ℕ) : Prop :=
  d.Fits ∧ d.version = tx.version ∧ d.locktime = tx.locktime ∧ ∃ x ∈ tx.ins[i]?,
    d.ins.elim (fun l => l.1 = tx.ins.map (·.toPrevout) ∧ l.2 = i) (· = x.toPrevout) ∧
    (d.kind &&& 3 < 2 → d.outs = tx.outs) ∧ (d.kind &&& 3 = 3 → d.outs[0]? = tx.outs[i]?) ∧
    parts x.witness = some (d.annex.map (·.1), d.leafVersion, d.script.1)

/-! ### Hashes -/

def tag (s : String) : Bytes := s.toList.map fun c => UInt8.ofNat c.toNat

def Output.bytes (o : Output) : Bytes := o.amount.1 ++ var o.script
def Prevout.bytes (p : Prevout) : Bytes := p.outpoint.1 ++ p.amount.1 ++ var p.script ++ p.sequence.1

/-- The four strings that list the inputs. -/
def columns (l : List Prevout) : List Bytes :=
  [l.flatMap (·.outpoint.1), l.flatMap (·.amount.1), l.flatMap (var ·.script), l.flatMap (·.sequence.1)]

variable (sha : Bytes → Digest)

/-- The input to `sha` of a tagged hash. -/
def tagged (t : String) (m : Bytes) : Bytes := (sha (tag t)).1 ++ (sha (tag t)).1 ++ m

def leafInput (d : Desc) : Bytes := tagged sha "TapLeaf" (d.leafVersion :: var d.script)

def sighashInput (d : Desc) : Bytes :=
  let outs := (sha (d.outs.flatMap Output.bytes)).1
  tagged sha "TapSighash" <| [0, d.kind] ++ d.version.1 ++ d.locktime.1 ++
    d.ins.elim (fun l => (columns l.1).flatMap fun s => (sha s).1) (fun _ => []) ++
    (if d.kind &&& 3 < 2 then outs else []) ++
    [if d.annex.isSome then 3 else 2] ++
    d.ins.elim (fun l => le 4 l.2) Prevout.bytes ++
    d.annex.elim [] (fun a => (sha (var a)).1) ++
    (if d.kind &&& 3 = 3 then outs else []) ++
    (sha (leafInput sha d)).1 ++ [0] ++ d.codesep.1

def sighash (d : Desc) : Digest := sha (sighashInput sha d)

def listInput (K : Key) (L : List Digest) : Bytes := tagged sha "SharedSig" (K.1 ++ L.flatMap (·.1))

/-- `H(K, L)`. -/
def listHash (K : Key) (L : List Digest) : Digest := sha (listInput sha K L)

/-- The strings that are hashed to compute a sighash. -/
def Desc.hashed (d : Desc) : List Bytes :=
  [tag "TapSighash", sighashInput sha d, leafInput sha d, d.outs.flatMap Output.bytes] ++
    d.ins.elim (fun l => columns l.1) (fun _ => []) ++ (d.annex.map var).toList

/-! ### The rule -/

structure Record where
  key : Key
  list : List Digest
  sig : Bytes

/-- The record with the type `kind`. -/
def Record.bytes (ρ : Record) (kind : UInt8) : Bytes :=
  kind :: ρ.key.1 ++ le 1 ρ.list.length ++ ρ.list.flatMap (·.1) ++ le 2 ρ.sig.length ++ ρ.sig

/-- The element `e` is the record `ρ` followed by `rest`. -/
def Opens (e : Bytes) (ρ : Record) (rest : Bytes) : Prop :=
  ρ.list.length < 2 ^ 8 ∧ ρ.sig.length < 2 ^ 16 ∧
    ∃ kind, Allowed kind ∧ flags kind = record ∧ e = ρ.bytes kind ++ rest

/-- What an argument presents: an ordinary signature or a record. -/
def Presents (tx : Tx) (arg : Bytes) (p : Bytes ⊕ Record) : Prop :=
  match arg, p with
  | kind :: s, .inl σ => flags kind = 0 ∧ σ = s
  | kind :: s, .inr ρ => Opens (kind :: s) ρ [] ∨ flags kind = reference ∧ s.length = 4 ∧
      ∃ e ∈ tx.element (num (s.take 2)) (num (s.drop 2)), ∃ rest, Opens e ρ rest
  | [], _ => False

variable (verify : Key → Digest → Bytes → Prop)

/-- The three conditions on a record. -/
def Accepts (K : Key) (m : Digest) : Bytes ⊕ Record → Prop
  | .inl σ => verify K m σ
  | .inr ρ => ρ.key = K ∧ m ∈ ρ.list ∧ verify K (listHash sha K ρ.list) ρ.sig

/-- A check under the key `K` by input `i` of `tx`, whose description is `d`. For a hybrid, `arg` is the SHRINCS part
of the argument. -/
structure Check where
  tx : Tx
  i : ℕ
  K : Key
  d : Desc
  arg : Bytes

/-- The check passes with what its argument presents. -/
def Check.Passes (c : Check) (p : Bytes ⊕ Record) : Prop :=
  Describes c.d c.tx c.i ∧ c.arg.head? = some c.d.kind ∧ Presents c.tx c.arg p ∧ Accepts sha verify c.K (sighash sha c.d) p

/-- A request to a signer, with the description behind every sighash. -/
inductive Request
  | ordinary (d : Desc)
  | record (ds : List Desc)

def Request.descs : Request → List Desc
  | ordinary d => [d]
  | record ds => ds

/-- What the key signs. -/
def Request.message (K : Key) : Request → Digest
  | ordinary d => sighash sha d
  | record ds => listHash sha K (ds.map (sighash sha))

def Request.hashed (K : Key) : Request → List Bytes
  | ordinary d => d.hashed sha
  | record ds => tag "SharedSig" :: listInput sha K (ds.map (sighash sha)) :: ds.flatMap (Desc.hashed sha)

/-- The message and signature that a check exhibits. -/
def exhibit (K : Key) (m : Digest) : Bytes ⊕ Record → Digest × Bytes
  | .inl σ => (m, σ)
  | .inr ρ => (listHash sha K ρ.list, ρ.sig)

/-- The strings that a check under `K` with the description `d` hashes. -/
def checkHashed (K : Key) (d : Desc) : Bytes ⊕ Record → List Bytes
  | .inl _ => d.hashed sha
  | .inr ρ => tag "SharedSig" :: listInput sha K ρ.list :: d.hashed sha

/-- The first collision among the strings `l`. -/
def collision (l : List Bytes) : Option (Bytes × Bytes) :=
  (l ×ˢ l).find? fun p => p.1 ≠ p.2 ∧ sha p.1 = sha p.2

/-! ### The games -/

/-- A call to a key, with a payload in `X`, or any other call `q`, such as a query to a random oracle or a demand for seeds. -/
abbrev Call (Q X : Type) := Q ⊕ Key × X
abbrev Answer {Q X : Type} (R : Q → Type) : Call Q X → Type := SumR R fun _ => Option Bytes

/-- The keys and all else that an attacker can call. The signers may keep state, toss coins and refuse. -/
structure World (Q : Type) (R : Q → Type) where
  State : Type
  start : PMF State
  answer : ∀ c : Call Q Digest, State → PMF (Answer R c × State)
  /-- The keys that sign only on request, at the end of a run. -/
  guarded : State → Key → Prop

variable {Q : Type} {R : Q → Type} (W : World Q R)

/-- The world, with a list of the messages that were signed on request. -/
noncomputable def World.logged : ∀ c : Call Q Digest, W.State × List (Key × Digest) →
    PMF (Answer R c × W.State × List (Key × Digest))
  | .inl q, s => (W.answer (.inl q) s.1).map fun o => (o.1, o.2, s.2)
  | .inr x, s => (W.answer (.inr x) s.1).map fun o => (o.1, o.2, if o.1.isSome then x :: s.2 else s.2)

/-- The probability of a forgery: a valid signature under a guarded key on a message that it did not sign on request. -/
noncomputable def forgery (B : Comp (Call Q Digest) (Answer R) (Key × Digest × Bytes)) : ENNReal :=
  Pr (W.start.bind fun s => B.run W.logged (s, [])) fun (out, s, log) =>
    W.guarded s out.1 ∧ verify out.1 out.2.1 out.2.2 ∧ (out.1, out.2.1) ∉ log

/-- The probability that a program outputs a collision. -/
noncomputable def collides (B : Comp (Call Q Digest) (Answer R) (Option (Bytes × Bytes))) : ENNReal :=
  Pr (W.start.bind (B.run W.answer)) fun (out, _) => ∃ x y, out = some (x, y) ∧ x ≠ y ∧ sha x = sha y

open Classical in
/-- The signer computes the message from the descriptions, which it notes if the key signs. It refuses a malformed one. -/
noncomputable def signer (message : Key → Request → Digest) : ∀ c : Call Q Request, List (Key × Request) →
    Comp (Call Q Digest) (Answer R) (Answer R c × List (Key × Request))
  | .inl q, l => .query (.inl q) fun a => .pure (a, l)
  | .inr x, l => if ∀ d ∈ x.2.descs, d.Fits then
      .query (.inr (x.1, message x.1 x.2)) fun a => .pure (a, if a.isSome then x :: l else l)
    else .pure (none, l)

/-- An attacker ends with a check and what its argument presents. -/
abbrev Attacker (Q : Type) (R : Q → Type) := Comp (Call Q Request) (Answer R) (Check × (Bytes ⊕ Record))

/-- The probability that a check passes under a guarded key on a description that was not supplied for a signature that it gave,
for any rule `passes` and any way to compute the message. -/
noncomputable def unauthorized (message : Key → Request → Digest) (passes : Check → Bytes ⊕ Record → Prop)
    (A : Attacker Q R) : ENNReal :=
  Pr (W.start.bind ((A.sim (signer message) []).run W.answer)) fun ((out, l), s) =>
    W.guarded s out.1.K ∧ passes out.1 out.2 ∧ ∀ r, (out.1.K, r) ∈ l → out.1.d ∉ r.descs

/-- The forger outputs what the check exhibits. -/
noncomputable def forger (A : Attacker Q R) : Comp (Call Q Digest) (Answer R) (Key × Digest × Bytes) :=
  (A.sim (signer fun K r => r.message sha K) []).bind fun ((c, p), _) => .pure (c.K, exhibit sha c.K (sighash sha c.d) p)

/-- The collision finder looks among the strings that were hashed for the requests and for the check. -/
noncomputable def finder (A : Attacker Q R) : Comp (Call Q Digest) (Answer R) (Option (Bytes × Bytes)) :=
  (A.sim (signer fun K r => r.message sha K) []).bind fun ((c, p), l) =>
    .pure (collision sha (checkHashed sha c.K c.d p ++ l.flatMap fun x => x.2.hashed sha x.1))

/-! ### Malleability -/

/-- The elliptic-curve parts of hybrids, whose signatures have a fixed length for each key. -/
structure Curve where
  Key : Type
  width : Key → ℕ
  verify : Key → Digest → Bytes → Prop

variable {E : Curve}

/-- A check that the script of input `i` runs, under a key with the elliptic-curve parts `ec`. -/
structure Site (E : Curve) where
  i : ℕ
  /-- The argument is an element of the input's witness, or bytes that the script pushes. -/
  k : ℕ ⊕ Bytes
  K : Key
  ec : List E.Key
  codesep : Fixed 4

/-- How the argument at a site is read. -/
structure Reading where
  d : Desc
  arg : Bytes
  p : Bytes ⊕ Record
  ecSigs : List Bytes

def Site.argument (s : Site E) (tx : Tx) : Option Bytes := s.k.elim (tx.element s.i) some

def Site.check (s : Site E) (tx : Tx) (r : Reading) : Check := ⟨tx, s.i, s.K, r.d, r.arg⟩

def Site.Passes (s : Site E) (tx : Tx) (r : Reading) : Prop :=
  s.argument tx = some (r.arg ++ r.ecSigs.flatten) ∧ r.d.codesep = s.codesep ∧ (s.check tx r).Passes sha verify r.p ∧
    List.Forall₂ (fun k σ => σ.length = E.width k ∧ E.verify k (sighash sha r.d) σ) s.ec r.ecSigs

/-- What the signers issued. -/
structure Issued (E : Curve) where
  shrincs : List (Key × Request × Bytes)
  ec : E.Key → Digest → Bytes → Prop

/-- The signatures at a site were issued. Otherwise one of them is a forgery in the strong sense. -/
def Site.Genuine (s : Site E) (I : Issued E) (r : Reading) : Prop :=
  (∃ x ∈ I.shrincs, x.1 = s.K ∧ (x.2.1.message sha s.K, x.2.2) = exhibit sha s.K (sighash sha r.d) r.p) ∧
    List.Forall₂ (fun k σ => I.ec k (sighash sha r.d) σ) s.ec r.ecSigs

/-- The same transaction, with witnesses that differ only in the arguments at the sites. -/
structure Variant (sites : List (Site E)) (tx tx' : Tx) : Prop where
  version : tx'.version = tx.version
  locktime : tx'.locktime = tx.locktime
  outs : tx'.outs = tx.outs
  ins : tx'.ins.map (·.toPrevout) = tx.ins.map (·.toPrevout)
  leaves : tx'.ins.map (parts ·.witness) = tx.ins.map (parts ·.witness)
  elements : ∀ i k, tx'.element i k = tx.element i k ∨ ∃ s ∈ sites, s.i = i ∧ s.k = .inl k

/-- The signers' transaction: it spends distinct coins, and its checks pass with signatures that were issued. -/
structure Signed (sites : List (Site E)) (tx : Tx) (read : Site E → Reading) (I : Issued E) : Prop where
  inputs : (tx.ins.map (·.outpoint)).Nodup
  passes : ∀ s ∈ sites, s.Passes sha verify tx (read s) ∧ s.Genuine sha I (read s)
  fits : ∀ x ∈ I.shrincs, ∀ d ∈ x.2.1.descs, d.Fits

/-- Condition 1: each key signs a description at most once, alone or in a list, -/
def Once (I : Issued E) : Prop :=
  (∀ x ∈ I.shrincs, ∀ y ∈ I.shrincs, x.1 = y.1 → ∀ d ∈ x.2.1.descs, d ∈ y.2.1.descs → x = y) ∧
    ∀ k m σ σ', I.ec k m σ → I.ec k m σ' → σ = σ'

/-- and signs none for this transaction that its checks leave unused. -/
def Used (sites : List (Site E)) (tx : Tx) (read : Site E → Reading) (I : Issued E) : Prop :=
  ∀ x ∈ I.shrincs, ∀ d ∈ x.2.1.descs, ∀ i, Describes d tx i → ∃ s ∈ sites, s.K = x.1 ∧ (read s).d = d

/-- Condition 2: each record that a check presents appears in one element only. A record is its key, list and signature,
whatever its type. -/
def Single (sites : List (Site E)) (tx : Tx) (read : Site E → Reading) : Prop :=
  ∀ s ∈ sites, ∀ ρ, (read s).p = .inr ρ → ∀ i k i' k' rest rest', ∀ e ∈ tx.element i k, ∀ e' ∈ tx.element i' k',
    Opens e ρ rest → Opens e' ρ rest' → i = i' ∧ k = k'

/-- Condition 3: no other check of the script has the same key and separator, or an elliptic-curve part of the key signs,
for this input and separator, only the sighash that the check uses. -/
def Separated (sites : List (Site E)) (tx : Tx) (read : Site E → Reading) (I : Issued E) : Prop :=
  ∀ s ∈ sites, (∀ s' ∈ sites, s'.i = s.i → s'.K = s.K → s'.codesep = s.codesep → s' = s) ∨
    ∃ k ∈ s.ec, ∀ d σ, Describes d tx s.i → d.codesep = s.codesep → I.ec k (sighash sha d) σ →
      sighash sha d = sighash sha (read s).d

/-- The strings that are hashed for the requests and for the checks of both transactions. -/
def allHashed (sites : List (Site E)) (read read' : Site E → Reading) (I : Issued E) : List Bytes :=
  (sites.flatMap fun s => checkHashed sha s.K (read s).d (read s).p ++ checkHashed sha s.K (read' s).d (read' s).p) ++
    I.shrincs.flatMap fun x => x.2.1.hashed sha x.1

end Upgrade.Sharing
