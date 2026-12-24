import Refine.StatelessKeygen.Field
import Refine.Stateless.Statement.Calls
/-!
# The byte forms of key generation (section 14.3 of specs/nunatak-stateless.md, Tables 15 to 17)

Each form has a writer, named bytes, and a reader, named read. A reader takes bytes from the front of a string and gives a
value and the rest, or nothing where the specification says to refuse.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical
open Refine.Stateless (str8)

/-! ## Readers -/

abbrev Reads := StateT Bytes Option
def take (n : ℕ) : Reads Bytes := fun x => if n ≤ x.length then some (x.take n, x.drop n) else none
def must (P : Prop) : Reads Unit := fun x => if P then some ((), x) else none
def refuse {α : Type} : Reads α := fun _ => none
def byte : Reads ℕ := number <$> take 1
def num : Reads ℕ := number <$> take 4
def party : Reads ℕ := do let i ← byte; must (i < 4); pure i
def flag : Reads Bool := do let b ← byte; must (b < 2); pure (b = 1)
def times {α : Type} (p : Reads α) : ℕ → Reads (List α)
  | 0 => pure []
  | n + 1 => do let a ← p; let l ← times p n; pure (a :: l)
/-- A count of one byte, at most cap, and that many values. -/
def upTo {α : Type} (cap : ℕ) (p : Reads α) : Reads (List α) := do let n ← byte; must (n ≤ cap); times p n
/-- A flag, and a value if it is 1. -/
def maybe {α : Type} (p : Reads α) : Reads (Option α) := do if ← flag then some <$> p else pure none
/-- A string with its length in four bytes. -/
def string (cap : ℕ) : Reads Bytes := do let n ← num; must (n ≤ cap); take n
/-- n bytes for each party but i, and the filler at place i. -/
def places (i n : ℕ) (filler : Bytes) : Reads (List Bytes) := (List.range 4).mapM fun l => if l = i then pure filler else take n
def both {α β : Type} (p : Reads α) (r : Reads β) : Reads (α × β) := do let a ← p; let b ← r; pure (a, b)
/-- The value, if the reader takes every byte. -/
def Reads.all {α : Type} (p : Reads α) (x : Bytes) : Option α := (p x).bind fun y => if y.2 = [] then some y.1 else none

/-! ## Writers -/

abbrev n1 (n : ℕ) : Bytes := le 1 n
abbrev n4 (n : ℕ) : Bytes := le 4 n
def str4 (x : Bytes) : Bytes := n4 x.length ++ x
def zeros (n : ℕ) : Bytes := List.replicate n 0
def bit (b : Bool) : Bytes := n1 b.toNat
def counted {α : Type} (f : α → Bytes) (l : List α) : Bytes := n1 l.length ++ l.flatMap f
def flagged {α : Type} (f : α → Bytes) (x : Option α) : Bytes := x.elim (n1 0) fun a => n1 1 ++ f a
/-- The parties other than a and b, in increasing order. -/
def others (a b : ℕ) : List ℕ := (List.range 4).filter fun l => l ≠ a ∧ l ≠ b
/-- The entries of all places but i. -/
def apart (i : ℕ) (l : List Bytes) : Bytes := (others i i).flatMap (l[·]!)

/-! ## Fields (Table 15) -/

def valueBytes (v : List Fq) : Bytes := n4 v.length ++ v.flatMap (le 3 ·.val)
/-- n numbers of three bytes each, all below q. -/
def residues (n : ℕ) : Reads (List Fq) := do
  let x ← take (3 * n)
  let v := (List.range n).map fun i => number ((x.drop (3 * i)).take 3)
  must (∀ a ∈ v, a < q); pure (v.map (↑))
def values (cap : ℕ := 2 ^ 14) : Reads (List Fq) := do let n ← num; must (n ≤ cap); residues n
def K.bytes (e : K) : Bytes := (List.range 16).flatMap fun i => le 3 (e.coeff i).val
def K.read : Reads K := do let v ← residues 16; pure (K.mk (v[·]!))
/-- Signatures with their signers. -/
abbrev Sigs := List (ℕ × Bytes)
def signature : Reads Bytes := take 3309
def Sigs.bytes (s : Sigs) : Bytes := counted (fun x => n1 x.1 ++ x.2) s
def Sigs.read : Reads Sigs := upTo 4 (both party signature)
/-- MACs, one for each of the four places. -/
def macs : Reads (List Bytes) := times (take 32) 4

/-- A hello. The sender's own place among the keys is empty. -/
structure Hello where (src draw : ℕ) (keys : List Bytes) (sig : Bytes)
def Hello.body (h : Hello) : Bytes := n1 h.draw ++ apart h.src h.keys
def Hello.bytes (h : Hello) : Bytes := n1 h.src ++ h.body ++ h.sig
def Hello.read : Reads Hello := do
  let j ← party; let d ← byte; let keys ← places j 1568 []; let s ← signature; pure ⟨j, d, keys, s⟩
structure Item where (dest : ℕ) (hk ct masked : Bytes)
def Item.bytes (x : Item) : Bytes := n1 x.dest ++ x.hk ++ x.ct ++ str4 x.masked
def Item.read : Reads Item := do
  let j ← party; let hk ← take 64; let ct ← take 1568; let m ← string 256; pure ⟨j, hk, ct, m⟩
/-- A header. The dealer's own place in the table holds zeros. -/
structure Header where (src draw : ℕ) (table hashes : List Bytes) (sig : Bytes)
def Header.bytes (h : Header) : Bytes := n1 h.src ++ n1 h.draw ++ apart h.src h.table ++ counted id h.hashes ++ h.sig
def Header.read : Reads Header := do
  let i ← party; let d ← byte; let t ← places i 64 (zeros 64); let hs ← upTo 3 (take 64); let s ← signature
  pure ⟨i, d, t, hs, s⟩
abbrev Listed := List Header
def Listed.bytes (L : Listed) : Bytes := counted Header.bytes L
def Listed.read : Reads Listed := upTo 4 Header.read
structure Forward where (src : ℕ) (list : Bytes) (item : Item) (sig : Bytes)
def Forward.bytes (w : Forward) : Bytes := n1 w.src ++ w.list ++ w.item.bytes ++ w.sig
def Forward.read : Reads Forward := do
  let h ← party; let l ← take 64; let x ← Item.read; let s ← signature; pure ⟨h, l, x, s⟩
/-- A complaint shows a header, or the signature of a forward. -/
structure Complaint where (src accused : ℕ) (shown : Header ⊕ Bytes) (item : Item) (seed : Bytes)
def Complaint.bytes (c : Complaint) : Bytes :=
  n1 c.src ++ n1 c.accused ++ c.shown.elim (n1 0 ++ ·.bytes) (n1 1 ++ ·) ++ c.item.bytes ++ c.seed
def Complaint.read : Reads Complaint := do
  let j ← party; let i ← party
  let shown ← (do if ← flag then .inr <$> signature else .inl <$> Header.read)
  let x ← Item.read; let s ← take 64; pure ⟨j, i, shown, x, s⟩
structure Certificate where (accepts : Sigs) (key sig : Bytes)
def Certificate.bytes (c : Certificate) : Bytes := c.accepts.bytes ++ c.key ++ c.sig
def Certificate.read : Reads Certificate := do let a ← Sigs.read; let k ← take 1952; let s ← signature; pure ⟨a, k, s⟩
structure Window where (round lo hi : ℕ) (parties : List ℕ)
def Window.bytes (w : Window) : Bytes := n1 w.round ++ n4 w.lo ++ n4 w.hi ++ w.parties.flatMap n1
def Window.read : Reads Window := do
  let r ← byte; let lo ← num; let hi ← num; let p ← times party 3; must (lo < hi ∧ p.Nodup); pure ⟨r, lo, hi, p⟩
def windowBytes (ws : List Window) : Bytes := n4 ws.length ++ ws.flatMap Window.bytes
def windows : Reads (List Window) := do let n ← num; must (n ≤ 64); times Window.read n
structure Proof where (nu : K) (rounds : List K)
def Proof.bytes (p : Proof) : Bytes := p.nu.bytes ++ counted K.bytes p.rounds
def Proof.read : Reads Proof := do let nu ← K.read; let r ← upTo 50 K.read; pure ⟨nu, r⟩
structure Given where (src dest about : ℕ) (full : Bool) (body : Bytes)
def Given.bytes (g : Given) : Bytes := n1 g.src ++ n1 g.dest ++ n1 g.about ++ bit g.full ++ str4 g.body
def Given.read : Reads Given := do
  let g ← party; let p ← party; let w ← party; let f ← flag; let b ← string (2 ^ 17); pure ⟨g, p, w, f, b⟩

/-! ## Requests (Table 16) -/

/-- A prover, its proof, its MAC and its signature, if any. -/
abbrev Shown := ℕ × Proof × Bytes × Option Bytes
inductive Step
  | start | hellos (l : List Hello)
  | list (L : Listed) (deals : List (Header × Item)) (forwards : List Forward) (ws : List Window)
  | forward (L : Listed) (h : Hello)
  | commit (c : Option Certificate) (o₁ : List Fq) (ws : List Window)
  | prove (o₂ : List Fq) (ws : List Window)
  | ends (proofs : List Shown) | signProof
  | cubes (commits : Sigs) (ends : List (ℕ × List Fq × Bytes))
  | key (other : ℕ × List Fq) (tags : List Bytes) | final (other : ℕ × List Fq) (tags : List Bytes)
  | tags (P W : ℕ)
  | repair (L : Listed) (deals : List (Header × Item)) (forwards : List Forward) (replies : List (List Fq)) (finals commits : Sigs)
  | pairWith (h : Header) (x : Item) | marks
inductive Request | one (s : Step) | on (view : Bytes) (s : Step) | whole (l : List Step)

def listFields : Reads (Listed × List (Header × Item) × List Forward × List Window) :=
  both Listed.read (both (upTo 6 (both Header.read Item.read)) (both (upTo 4 Forward.read) windows))
def replies : Reads (List (List Fq)) := do let n ← byte; must (n = 4); times values 4
def Step.read : Reads Step := do
  match ← byte with
  | 0 => pure .start
  | 1 => .hellos <$> upTo 4 Hello.read
  | 2 => do let (L, d, f, w) ← listFields; pure (.list L d f w)
  | 3 => do let L ← Listed.read; let h ← Hello.read; pure (.forward L h)
  | 4 => do let c ← maybe Certificate.read; let o ← values; let w ← windows; pure (.commit c o w)
  | 5 => do let o ← values; let w ← windows; pure (.prove o w)
  | 6 => .ends <$> upTo 4 (both party (both Proof.read (both (take 32) (maybe signature))))
  | 7 => pure .signProof
  | 8 => do let c ← Sigs.read; let e ← upTo 4 (both party (both values (take 32))); pure (.cubes c e)
  | 9 => do let v ← both party values; let t ← macs; pure (.key v t)
  | 10 => do let v ← both party values; let t ← macs; pure (.final v t)
  | 11 => do let P ← party; let W ← party; pure (.tags P W)
  | 12 => do
    let (L, d, f, w) ← listFields; must (w = [])
    let r ← replies; let s ← Sigs.read; let c ← Sigs.read; pure (.repair L d f r s c)
  | 13 => do let h ← Header.read; let x ← Item.read; pure (.pairWith h x)
  | 14 => pure .marks
  | _ => refuse
/-- A step of this kind may stand at place k of n steps. -/
def InOrder (kind k n : ℕ) : Prop :=
  [2, 4, 5, 6, 8, 9, 10][k]? = some kind ∨ k + 1 = n ∧ (k = 1 ∧ kind = 3 ∨ k = 3 ∧ kind = 7)
def stepAt (n k : ℕ) : Reads Step := do
  let x ← string (2 ^ 18); must (∃ b ∈ x.head?, InOrder b.val k n); fun rest => (Step.read.all x).map (·, rest)
/-- The steps of a request. -/
def Request.stepList : Request → List Step
  | .one s | .on _ s => [s]
  | .whole l => l
/-- A request with no stamp. -/
def Request.bare (x : Bytes) : Option Request :=
  if x.head? = some 15 then (both (take 64) Step.read).all x.tail |>.map fun y => .on y.1 y.2
  else if x.head? = some 16 then
    (do let n ← byte; must (2 ≤ n ∧ n ≤ 7); (List.range n).mapM (stepAt n) : Reads _).all x.tail |>.map .whole
  else (Step.read.all x).map .one
/-- A request or a delivery x behind the byte 17 and a stamp s. -/
def stamped (s x : Bytes) : Bytes := n1 17 ++ s ++ x
/-- The bytes behind a stamp of 32 bytes, or all bytes if no stamp leads them. -/
def unstamped (x : Bytes) : Bytes := if 32 < x.length ∧ x.head? = some 17 then x.drop 33 else x
def Request.read (x : Bytes) : Option Request := Request.bare (unstamped x)

def listBytes (L : Listed) (d : List (Header × Item)) (f : List Forward) (w : List Window) : Bytes :=
  L.bytes ++ counted (fun x => x.1.bytes ++ x.2.bytes) d ++ counted Forward.bytes f ++ windowBytes w
def Step.bytes : Step → Bytes
  | .start => n1 0
  | .hellos l => n1 1 ++ counted Hello.bytes l
  | .list L d f w => n1 2 ++ listBytes L d f w
  | .forward L h => n1 3 ++ L.bytes ++ h.bytes
  | .commit c o w => n1 4 ++ flagged Certificate.bytes c ++ valueBytes o ++ windowBytes w
  | .prove o w => n1 5 ++ valueBytes o ++ windowBytes w
  | .ends l => n1 6 ++ counted (fun x => n1 x.1 ++ x.2.1.bytes ++ x.2.2.1 ++ flagged id x.2.2.2) l
  | .signProof => n1 7
  | .cubes c e => n1 8 ++ c.bytes ++ counted (fun x => n1 x.1 ++ valueBytes x.2.1 ++ x.2.2) e
  | .key v t => n1 9 ++ n1 v.1 ++ valueBytes v.2 ++ t.flatten
  | .final v t => n1 10 ++ n1 v.1 ++ valueBytes v.2 ++ t.flatten
  | .tags P W => n1 11 ++ n1 P ++ n1 W
  | .repair L d f r s c => n1 12 ++ listBytes L d f [] ++ counted valueBytes r ++ s.bytes ++ c.bytes
  | .pairWith h x => n1 13 ++ h.bytes ++ x.bytes
  | .marks => n1 14
def Request.bytes : Request → Bytes
  | .one s => s.bytes
  | .on v s => n1 15 ++ v ++ s.bytes
  | .whole l => n1 16 ++ counted (str4 ·.bytes) l

/-! ## Replies (Table 17) and the delivery -/

inductive Reply
  | hello (h : Hello) | deal (h : Header) (items : List Item) | accept (sig : Bytes) (points : List (List Fq))
  | complaint (c : Complaint) | missing (l : List (ℕ × ℕ)) | forward (w : Forward)
  | commit (sig : Option Bytes) (points : List (List Fq)) | proof (p : Proof) (tags : List Bytes)
  | complain (provers : List ℕ) | proofSig (sig : Bytes) | ends (v : List Fq) (tags : List Bytes)
  | vector (v : List Fq) (tags : List Bytes) | final (sig : Bytes) (given : List Given) | given (g : Given)
  | marks (mark : Option (Listed × Certificate)) (commits : Option (Listed × Sigs))
      (last : Option (Listed × List (List Fq) × Sigs))
def Reply.bytes : Reply → Bytes
  | .hello h => n1 0 ++ h.bytes
  | .deal h l => n1 1 ++ h.bytes ++ counted Item.bytes l
  | .accept s p => n1 2 ++ s ++ counted valueBytes p
  | .complaint c => n1 3 ++ c.bytes
  | .missing l => n1 4 ++ counted (fun x => n1 x.1 ++ n1 x.2) l
  | .forward w => n1 5 ++ w.bytes
  | .commit s p => n1 6 ++ flagged id s ++ counted valueBytes p
  | .proof p t => n1 7 ++ p.bytes ++ t.flatten
  | .complain l => n1 8 ++ counted n1 l
  | .proofSig s => n1 9 ++ s
  | .ends v t => n1 10 ++ valueBytes v ++ t.flatten
  | .vector v t => n1 11 ++ valueBytes v ++ t.flatten
  | .final s g => n1 12 ++ s ++ counted Given.bytes g
  | .given g => n1 13 ++ g.bytes
  | .marks m c l => n1 14 ++ flagged (fun x => x.1.bytes ++ x.2.bytes) m ++ flagged (fun x => x.1.bytes ++ x.2.bytes) c ++
      flagged (fun x => x.1.bytes ++ counted valueBytes x.2.1 ++ x.2.2.bytes) l
def Reply.read : Reads Reply := do
  match ← byte with
  | 0 => .hello <$> Hello.read
  | 1 => do let h ← Header.read; let l ← upTo 3 Item.read; pure (.deal h l)
  | 2 => do let s ← signature; let p ← upTo 64 values; pure (.accept s p)
  | 3 => .complaint <$> Complaint.read
  | 4 => .missing <$> upTo 12 (both party party)
  | 5 => .forward <$> Forward.read
  | 6 => do let s ← maybe signature; let p ← upTo 64 values; pure (.commit s p)
  | 7 => do let p ← Proof.read; let t ← macs; pure (.proof p t)
  | 8 => .complain <$> upTo 4 party
  | 9 => .proofSig <$> signature
  | 10 => do let v ← values; let t ← macs; pure (.ends v t)
  | 11 => do let v ← values; let t ← macs; pure (.vector v t)
  | 12 => do let s ← signature; let g ← upTo 12 Given.read; pure (.final s g)
  | 13 => .given <$> Given.read
  | 14 => do
    let m ← maybe (both Listed.read Certificate.read); let c ← maybe (both Listed.read Sigs.read)
    let l ← maybe (both Listed.read (both replies Sigs.read)); pure (.marks m c l)
  | _ => refuse
structure Delivery where (finals : Sigs) (given : List Given) (last : Bool)
def Delivery.bytes (d : Delivery) : Bytes := d.finals.bytes ++ counted Given.bytes d.given ++ bit d.last
def Delivery.read : Reads Delivery := do let s ← Sigs.read; let g ← upTo 12 Given.read; let l ← flag; pure ⟨s, g, l⟩

end Refine.StatelessKeygen
