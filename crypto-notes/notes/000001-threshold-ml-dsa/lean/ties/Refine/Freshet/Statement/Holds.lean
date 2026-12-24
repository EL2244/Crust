import Refine.Freshet.Statement.Gather
import Refine.RangeKeys.Statement.Claims
import Rust.Freshet.Funs
/-!
# Rust values of freshet as values of the specification

Each Rust value is read by a function, and keeps an invariant: the lengths and ranges that its steps rely on, that words
which stand for values mod q lie below q, and that what it has computed ahead is what the specification computes anew.
-/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical
open Refine.Nilas (field Within nat signs modQ IsMat)
open Refine.RangeKeys (fq Red arrays rowsOf Wide)
open Refine.RangeKeys.Spec (lagrange points)
open Refine.QuorumLock (Elem elem AllReduced)

/-- The calls of X return and answer as O does: those of range-keys and nilas, ML-KEM-1024, whose keys and ciphertexts have
1,568 bytes, and the score of a row. -/
structure Runs (X : Ext) (O : Oracles) : Prop where
  range : Refine.RangeKeys.Runs X.toRangeKeys O.toRange
  valid : ∀ k : Slice U8, X.ext_key_fits k = ok (O.kemValid (bytes k.val))
  kemKey : ∀ s, X.ext_public_key s ⦃ k => bytes k.val = O.kemKey (bytes s.val) ∧ k.val.length = 1568 ⦄
  encaps : ∀ (k : Slice U8) r, X.ext_seal k r ⦃ y =>
    y.map (fun y => (bytes y.1.val, bytes y.2.val)) = O.encaps (bytes k.val) (bytes r.val) ∧ ∀ z ∈ y, z.1.val.length = 1568 ⦄
  decaps : ∀ s (c : Slice U8), X.ext_unseal s c ⦃ k => bytes k.val = O.decaps (bytes s.val) (bytes c.val) ⦄
  score : ∀ w (t : Slice U16), t.val.length = 256 → X.steer_row_score w t ⦃ r => r.val = O.score (nats w.val) (nats t.val) ⦄

/-! ## Settings, members, terms and tables -/

/-- The Rust setting holds the sizes of s, and the inverses of the numbers below N. -/
structure SettingIs (x : setting.Setting) (s : Setting) : Prop where
  (ok : s.Ok) (n : x.n.val = s.n) (f : x.f.val = s.f) (t : x.t.val = s.t) (slots : x.slots.val = s.slots)
  (degree : x.degree.val = s.degree) (groups : x.groups.val = s.groups) (bits : x.bits.val = s.bits) (span : x.span.val = s.span)
  (second : ints x.nonce_second.val = [1, 7, 49, s.last, 0, 0]) (red : Red x.inverses.val)
  (inverses : fq x.inverses.val = (List.range s.n).map fun d : ℕ => (d : Fq)⁻¹)
/-- Words have 64 bits, the outside calls answer as O, and the Rust setting holds s. -/
structure Under (X : Ext) (O : Oracles) (x : setting.Setting) (s : Setting) : Prop where
  (wide : Wide) (runs : Runs X O) (setting : SettingIs x s)
def membersOf (x : members.Members) : Members := ⟨bytes x.frame.val, bytes x.keys.val, bytes x.hash.val⟩
/-- The list holds one key for each party of the setting. -/
def Spec.Members.Fit (m : Members) (s : Setting) : Prop := m.keys.length = 1952 * s.n
def termsOf (x : table.Terms) : Terms := ⟨bytes x.note.val, x.first.val, x.views.val, x.span.val, bytes x.keys.val⟩
def entryOf (x : table.Entry) : Entry := ⟨x.nonce.val, x.shift.val, fun i => (nat x.w1.val i : ZMod 16)⟩
/-- The list holds the expansion of each key of the terms. -/
def KeysAre (l : List mldsa.verify.PublicKey) (τ : Terms) : Prop :=
  l.length = τ.count ∧ ∀ k key, l[k]? = some key → key.set = .MlDsa65 ∧ Refine.Mldsa.IsPublic key (keyAt τ.keys k)
def tableOf (x : table.Table) : Table :=
  ⟨⟨x.setting.n.val⟩, bytes x.tab.val, termsOf x.terms, nats x.base.val, bytes x.bytes.val, x.entries.val⟩
/-- What a reader tests of a table. -/
def Spec.Table.Ok (T : Table) : Prop := T.terms.Ok T.s ∧ T.s.Rising T.base ∧ T.base.length = T.s.t ∧
  T.bytes.length = T.entries + 774 * T.terms.views ∧ EntriesFit T.terms T.bytes T.entries
/-- The table keeps its keys expanded, and for each point outside the base the weights that carry a column there. -/
structure TableGood (x : table.Table) : Prop where
  (ok : (tableOf x).Ok) (setting : SettingIs x.setting (tableOf x).s) (keys : KeysAre x.keys.val (tableOf x).terms)
  (red : ∀ w ∈ x.extend.val, Red w.val)
  (extend : rowsOf x.extend.val = (List.range (x.setting.n.val + 1)).map fun a : ℕ =>
    if a ∈ (tableOf x).base then [] else lagrange (points (tableOf x).base) a)
def cardedOf (x : card.Carded) : Carded := ⟨bytes x.tab.val, termsOf x.terms⟩
def CardedGood (s : Setting) (x : card.Carded) : Prop := (termsOf x.terms).Ok s ∧ KeysAre x.keys.val (termsOf x.terms)

/-! ## A party -/

def holdingOf (x : holding.Holding) : Holding :=
  ⟨x.me.val, bytes x.tab.val, bytes x.bytes.val.val, arrays x.first.val, arrays x.second.val⟩
/-- The holding has the lengths of the table T, and keeps the transforms of its shares of the keys. -/
structure HoldingGood (T : Table) (x : holding.Holding) : Prop where
  (me : 1 ≤ x.me.val ∧ x.me.val ≤ T.s.n) (length : x.bytes.val.val.length = T.recordAt T.terms.views)
  (records : x.records.val = T.recordAt 0) (first : x.first.val.length = T.terms.views)
  (second : x.second.val.length = T.terms.views) (count : x.keys.val.val.length = T.s.groups * T.terms.count)
  (keys : ∀ g p, x.keys.val.val[g]? = some p → Refine.Mldsa.Red p ∧ Refine.Mldsa.rq p =
    Fips204.ntt (Vector.ofFn fun k => (field 23 ((bytes x.bytes.val.val).drop (97 + 736 * g)) k : Fq)))
def openedOf (x : notarization.Opened) : Opened := ⟨bytes x.tab.val, bytes x.dig.val, bytes x.salt.val, bytes x.message.val⟩
def challengeOf (x : notarization.Challenge) : Challenge :=
  ⟨x.place.val, entryOf x.entry, bytes x.mu.val, bytes x.c_tilde.val, signs x.c⟩
/-- The high bits lie below 16, and the challenge holds 0, 1 and q - 1 alone. -/
def ChallengeGood (x : notarization.Challenge) : Prop :=
  Within 16 6 x.entry.w1.val ∧ ∀ k, (Refine.Nilas.coeffs x.c k : ℤ) = signs x.c k % q

/-! ## A receiver -/
variable [Lock]

def elems (l : List Elem) : List F := l.map (elem U)
def claimOf (x : notarization.Claim) : Claim :=
  ⟨bytes x.tab.val, bytes x.dig.val, elems x.poly.val, bytes x.salt.val, bytes x.message.val⟩
def ballotOf (x : lock.Ballot) : Ballot := ⟨bytes x.check.val, bytes x.spice.val, elems x.row.val, bytes x.tags.val⟩
def tallyOf (x : lock.Tally) : Tally := ⟨x.lock.val, bytes x.dig.val, x.ballots.val.map (·.map ballotOf),
  (List.range' 1 x.ballots.val.length).filter (x.compared.val[· - 1]!), elems x.opened.val, x.tests.val⟩
variable (O : Oracles) (s : Setting)
/-- The tally has one place for each party. It keeps who has voted, who rejects whom among the compared parties, and whose
check fits the opened polynomial among the judged ones. An opened polynomial fits T checks. -/
structure TallyGood (x : lock.Tally) : Prop where
  (length : x.ballots.val.length = s.n)
  (ballots : ∀ b, some b ∈ x.ballots.val → b.spice.val.length = 16 ∧ AllReduced b.row.val (s.f + 1) ∧ b.tags.val.length = 10 * s.n)
  (present : ∀ i < s.n, x.present.val[i]! = true ↔ (tallyOf x).Has (i + 1))
  (compared : ∀ i ∈ (tallyOf x).compared, (tallyOf x).Has i)
  (rows : x.rejects.val.length = if (tallyOf x).compared = [] then 0 else s.n)
  (rejects : ∀ i r, x.rejects.val[i]? = some r → ∀ j < s.n, r.val[j]! = true ↔
    i + 1 ∈ (tallyOf x).compared ∧ j + 1 ∈ (tallyOf x).compared ∧ (tallyOf x).Refuses O (i + 1) (j + 1))
  (opened : x.opened.val = [] ∨ AllReduced x.opened.val (s.f + 1) ∧ s.t ≤ (s.parties.filter ((tallyOf x).Fits O)).length)
  (fits : ∀ i < s.n, x.fits.val[i]! = true ↔ x.judged.val[i]! = true ∧ (tallyOf x).Fits O (i + 1))
  (judged : ∀ i < s.n, x.judged.val[i]! = true → x.opened.val ≠ [] ∧ (tallyOf x).Has (i + 1))
def votesOf (x : notarization.Rows) : Rows := ⟨bytes x.tab.val, tallyOf x.tally⟩
def RowsGood (x : notarization.Rows) : Prop := x.tally.lock.val = 0 ∧ TallyGood O s x.tally
def sharesOf (x : finalization.Shares) : Shares := ⟨bytes x.dig.val, tallyOf x.tally, rowsOf x.values.val, x.clear.val,
  x.failed.val.map fun J => nats J.val, x.met.val, x.spent.val, x.decodings.val⟩
/-- Each voter has a share, a share in clear is that of a voter whose check fits, and the sets that failed rise and are no
more than the meetings with T voters. -/
structure SharesGood (x : finalization.Shares) : Prop where
  (lock : x.tally.lock.val = 1) (tally : TallyGood O s x.tally) (values : x.values.val.length = s.n)
  (shares : ∀ i v, x.values.val[i]? = some v → Red v.val ∧ ((tallyOf x.tally).Has (i + 1) → v.val.length = s.width))
  (clear : x.clear.val.length = s.n) (fits : ∀ i < s.n, x.clear.val[i]! = true → (tallyOf x.tally).Fits O (i + 1))
  (failed : ∀ J ∈ x.failed.val, (nats J.val).Pairwise (· < ·)) (count : x.failed.val.length ≤ x.met.val)

omit [Lock] in
/-- The steering holds the first two columns of A, and the places of all rotations of the first. -/
structure SteerIs (x : steer.Steer) (A : Mat) : Prop where
  (columns : ∀ c : Fin 2, Within q 6 (x.columns.val[c.val]!).val ∧ modQ 6 (x.columns.val[c.val]!).val = column A (c.castLE (by decide)))
  (turned : x.turned.val.map (fun p => nats p.val) = List.ofFn fun i => unrolled (phases (column A 0) i))

end Refine.Freshet
