import Gyre.Party.Statement.Progress
/-! # An honest coordinator marks no honest party as a liar

The parties in the list `C`, at most `f`, are corrupt and reply with any bytes. The honest parties hold points of one sharing. A
delivery to an honest party may be lost, or repeated within its round, and the reply to its last copy may be lost. The host
authenticates the links, and it drops each delivery and reply of an earlier round and each reply to an earlier copy. A caller takes
a new share at the delivery that stores it, and sends the certificate as the reply to that delivery or never. A party that has erased the sharing replies with
a bare end. Callers approve messages, ask to sign and put in other fair books at any time. An honest party may be marked silent
or gone, and it is never marked as a liar. Besides the lengths in `Whole` and `Framed`, the premises name the events that the
primitives must exclude in this run: a failed signature or decapsulation, a second key under one name, a second parcel under one
digest, and false points that pass the test of a dealing. Their chances are not bounded here. There is one coordinator, and each
honest party runs one process with no restart. The claim holds batch by batch: that the shares of a batch under attack are
points of one sharing, as the next batch assumes, is not claimed here. No claim here says that a failed batch marks anybody. -/
noncomputable section
namespace Gyre.Party
open Common Classical Polynomial
variable (O : Oracles) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop)
  (dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq))) (assemble : Bytes → Bytes → Vec 5 Fq → Vec 6 (ZMod 16) → Option Bytes)
  (C : List ℕ) (x : Task) (me : ℕ → Identity) (link fresh : ℕ → Bytes)

/-- Signatures have their length, and an encapsulation to a valid key succeeds. -/
structure Whole : Prop extends Sound O where
  signature : ∀ sk ctx m rnd, (O.sign sk ctx m rnd).length = sigBytes
  wraps : ∀ k coins, O.validKey k → coins.length = 32 → ∃ ct s, O.encapsulate k coins = some (ct, s) ∧ ct.length = kemBytes
/-- The links between honest parties decapsulate. -/
def Connects : Prop := ∀ i ∈ x.who.all, ∀ l ∈ x.who.all, i ∉ C → l ∉ C → i ≠ l → ∀ a ∈ linkTo O (link i) (x.who.linkKey l),
  O.decapsulate (O.linkKemSeed (link l)) a.1 = some a.2
/-- The book marks no honest party as a liar, and holds only objections by or against a corrupt party. -/
def Book.Fair (b : Book) : Prop := b.Fits x.who.keys.length ∧ (∀ i ∈ x.who.all, i ∉ C → b.lied.getD (i - 1) false = false) ∧
  ∀ r ∈ b.objections, (r.getD 0 0).val ∈ C ∨ (r.getD 1 0).val ∈ C
/-- The replies that a member may give to a delivery, and its next state. A new share goes with its certificate, or is refused. -/
def respond (id : Identity) (y : Member) (b : Bytes) : List Bytes × Member :=
  let r := { y with stored := none }.step O H E Ends (some id) b
  (r.1.toOption.toList ++ (r.2.stored.map (·.2)).toList, r.2)
/-- The bytes before a signature in a reply: in a certificate, a statement, a gift, a list of objections or a dealing. -/
def Prefaces (a : Bytes) : Prop := a = [7] ∨ a = [14] ∨ (a.head? = some 8 ∧ a.length = 1 + 64 * x.target.elim 0 (·.keys.length)) ∨
  (a.head? = some 11 ∧ a.length % (2 + sigBytes) = 3) ∨
  a.head? = some 1 ∧ ∃ m, x.who.T ≤ m ∧ m ≤ x.who.T + x.who.f ∧ a.length = 1 + 64 * m + packedLen (16 * (x.who.f + 1))
/-- Each signature of party `i` that stands at such a place of the reply verifies. -/
def Verified (i : ℕ) (b : Bytes) : Prop := ∀ coins purpose what a, what.length = 64 → (text purpose).length ≤ 255 → Prefaces x a →
  a ++ { me i with fresh := coins }.sign O purpose what <+: b → x.who.signed O i purpose what ({ me i with fresh := coins }.sign O purpose what)
namespace Lead
variable (c : Lead)
/-- Numbers and lengths of messages fit their four bytes. -/
def Framed : Prop := c.log.length < 2 ^ 32 - 2 ∧ ∀ e ∈ c.log, ∀ k, (e.common ++ e.own.getD k []).length < 2 ^ 32
/-- The parcel of dealer `j` that the test brought to `i`, and the seal that an answer to an objection brought. -/
def brought (j i : ℕ) : Bytes := (c.log[1]?).elim [] fun e => cut (e.own.getD (c.members.idxOf i) [])
  ((c.members.take (c.members.idxOf j)).map (c.batch.parcelLen · i)).sum (c.batch.parcelLen j i)
def resealed (j i : ℕ) : Bytes := (c.log[3]?).elim [] fun e => let mine := (c.objections.filter (·.1 = i)).map (·.2)
  cut (e.own.getD (c.members.idxOf i) []) (1 + mine.length + mine.idxOf j * sealBytes) sealBytes
/-- For each corrupt dealer, a name fixes its key, and the points that pass the tests of honest members lie on polynomials of
degree at most `f`. -/
def Straight : Prop := ∀ j ∈ c.members, j ∈ C → ∃ P : ℕ → Fq[X], (∀ t, (P t).natDegree ≤ c.batch.f) ∧ ∀ i ∈ c.members, i ∉ C →
  let named (k : Bytes) := k.length = 32 ∧ O.keyName k c.batch.sid j i = cut (c.brought j i) sealBytes 64
  ∀ k, named k → (∀ k', named k' → k' = k) ∧
    ∀ w ∈ c.batch.receive O j i (c.headers.getD (c.members.idxOf j) []) (c.brought j i) k, ∀ t, w.getD t 0 = (P t).eval (i : Fq)
/-- A seed of a corrupt dealer that gives its header and answers also gives its parcels, and its seals under spare keys open. -/
def Bound (xs : ℕ → Member) (j : ℕ) (b : Bytes) : Prop := ∀ y ∈ c.dealtAgain O [(j, b)] (c.members.idxOf j), ∀ i ∈ c.members, i ∉ C →
  c.brought j i = y.2.parcels.getD (c.place i) [] ∧ let opens (s : Bytes) :=
    (c.batch.unseal O true j i (xs i).spareSeed s (cut (c.brought j i) sealBytes 64)).isSome
  ((i, j) ∈ c.batch.objections → opens ((c.brought j i).take sealBytes)) ∧ ((i, j) ∈ c.objections → opens (c.resealed j i))
end Lead
/-- The states of the coordinator and of the honest members. -/
inductive Meets : Lead → (ℕ → Member) → Prop
  | start (held : ℕ → Option Share) (P : Fin 1280 → Fq[X]) (book hellos c xs) : lead O x book hellos = some c → book.Fair C x →
      (∀ t, (P t).natDegree ≤ x.who.f) → (∀ i ∉ C, ∀ s ∈ held i, ∀ t, s.s1 t = (P t).eval (i : Fq)) →
      (∀ i ∈ x.who.all, i ∉ C → ∀ h ∈ hellos.getD (i - 1) none, join O (me i) x i (link i) (held i) (fresh i) = some (xs i, h)) →
      Meets c xs
  | deliver {c xs} (i b) : Meets c xs → c.Framed → i ∉ C → (i, b) ∈ c.outgoing →
      Meets c (Function.update xs i (respond O H E Ends (me i) (xs i) b).2)
  | collect {c xs} (replies xs') : Meets c xs → c.Framed →
      (∀ i ∉ C, (xs' i = xs i ∧ ∀ b, (i, some b) ∈ replies → c.Ended b) ∨ ∃ d, (i, d) ∈ c.outgoing ∧
        xs' i = (respond O H E Ends (me i) (xs i) d).2 ∧ ∀ b, (i, some b) ∈ replies → b ∈ (respond O H E Ends (me i) (xs i) d).1 ∧ Verified O x me i b) →
      (c.mode = .dealing → (c.incoming O H E Ends dec assemble replies).2.Straight O C) →
      (c.mode = .seeds → ∀ j ∈ C, ∀ b, (j, some b) ∈ replies → c.Bound O C xs j b) →
      Meets (c.incoming O H E Ends dec assemble replies).2 xs'
  | sign {c xs} (m parties approvals) : Meets c xs → Meets (c.sign O m parties approvals).2 xs
  | approve {c xs} (i context m) : Meets c xs → Meets c (Function.update xs i ((xs i).approve O context m))
  | rebook {c xs} (book) : Meets c xs → book.Fair C x → Meets { c with book } xs
/-- **Naming.** With a decoder that meets `Decodes`, the book stays fair. -/
def Naming : Prop := ∀ C x me link fresh c xs, Whole O → C.length ≤ x.who.f → Connects O C x link →
  (∀ f n l, (l.map (·.1)).Nodup → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = n) → f ≤ 64 → n < 2 ^ 31 → Decodes f n l (dec f n l)) →
  Meets O H E Ends dec assemble C x me link fresh c xs → c.book.Fair C x
/-- Under one record, with one list of at most `f` corrupt parties for both books, the books of batches side by side merge at the
committee's `f` to a fair book, which names each party that has made more than `f` objections. -/
def Merges : Prop := ∀ C x (b c : Book), C.length ≤ x.who.f → b.Fair C x → c.Fair C x → let d := b.merge c x.who.f
  d.Fair C x ∧ ∀ i ∈ x.who.all, x.who.f < d.objections.countP (fun r => (r.getD 0 0).val = i) → d.lied.getD (i - 1) false = true
end Gyre.Party
