import Refine.Freshet.Statement.Run
import Refine.Freshet.Statement.Prepare.Holds
import Rust.FreshetStored.Funs
/-!
# The stored form of a holding

The claims are on src/stored.rs. Stores gives the whole result of the public seal and load. Guarded says what the test of the check refuses,
and no claim bounds the chance that a changed body passes it, under the old end or a changed one.
Reloads joins both calls to the inner load, which the games and the runs call, and Prepare.Public plays the second game on them.

The check has no key, so a writer who forms it again can put in any holding under the number of the party (Rewrites). Load takes this
number from its caller and compares it last, so the whole string of another party is refused. A whole string loads as often as it is given, each time with no marks of votes (Forgets shows it for notarize votes), and no bound covers a second
load. No game lets an adversary read or write the string of an honest party, or counts the calls of G for the check. The call seal_bytes
(feature lab) is not translated.
-/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical
open Refine.RangeKeys (Wide Gives)
open prepare.party (Finished)

variable (O : Oracles)
/-- The check on the bytes of a holding, and the string to store. -/
def storeCheck (x : Bytes) : Bytes := bytesG O "freshet/stored" x 32
def storeForm (x : Bytes) : Bytes := x ++ storeCheck O x
/-- The inner load, and then the comparison with the number of the party. -/
def loadAs (T : Table) (me : ℕ) (x : Bytes) : Except Spec.Abort Holding :=
  load T x >>= fun h => if h.me = me then .ok h else .error .Members
/-- The test of the check comes first. -/
def loadStored (T : Table) (me : ℕ) (x : Bytes) : Except Spec.Abort Holding :=
  if x.length < 32 ∨ x.drop (x.length - 32) ≠ storeCheck O (x.take (x.length - 32)) then .error .Malformed
  else loadAs T me (x.take (x.length - 32))

/-- **Both calls** return, load on all bytes, and give these results. -/
def Stores : Prop := ∀ [X : Ext], Wide → Runs X O →
  (∀ y : Finished, Short y.holding.val.val → stored.«seal» y ⦃ r => bytes r.val.val = storeForm O (bytes y.holding.val.val) ⦄) ∧
  ∀ T (me : Usize) (b : Slice U8), TableGood T →
    stored.load T me b ⦃ r => Gives id holdingOf (HoldingGood (tableOf T)) r (loadStored O (tableOf T) me.val (bytes b.val)) ⦄

/-- **What the check guards.** A stored string loads as its body does by the inner load and the comparison. A string of another length, such as a bare or a cut one, is refused,
and so is a body with another end than its check. A string that ends in the check on x and loads has the body x, or two bodies have one check.
A string that loads names the party for which it loads, and it is refused for each other number. -/
def Guarded : Prop := ∀ T me x, loadStored O T me (storeForm O x) = loadAs T me x ∧
  (x.length ≠ T.recordAt T.terms.views + 32 → loadStored O T me x = .error .Malformed) ∧
  (∀ c : Bytes, c.length = 32 → c ≠ storeCheck O x → loadStored O T me (x ++ c) = .error .Malformed) ∧
  (∀ y h, loadStored O T me (y ++ storeCheck O x) = .ok h → h.bytes = y ∧ (y = x ∨ storeCheck O y = storeCheck O x)) ∧
  ∀ h, loadStored O T me x = .ok h → h.me = me ∧ x[0]!.val = me ∧ ∀ other ≠ me, loadStored O T other x = .error .Members

/-- G under the label of the check returns 32 bytes. -/
def Hashes32 [Ext] : Prop := ∀ l x : Slice U8, bytes l.val = Refine.Nilas.label "freshet/stored" →
  nilas.hash.g l x 32#usize ⦃ v => v.val.length = 32 ⦄
/-- A result of the inner load, with the holding of another party refused. -/
def forParty (me : Usize) : core.result.Result holding.Holding freshet.Abort → core.result.Result holding.Holding freshet.Abort
  | .Ok h => if h.me = me then .Ok h else .Err .Members
  | .Err e => .Err e
/-- **A host could run the public calls.** The two calls in turn give what the inner load gives on the bytes that vouch left, if these are
short or the inner load takes them, but refuse the holding of another party. The calls of both games and the crate's own bodies meet the
premise on G. -/
def Reloads : Prop := (∀ X O, Runs X O → @Hashes32 X) ∧ (∀ K Q, @Hashes32 (made K Q)) ∧
  ∀ [Ext] T me (y : Finished), Wide → Hashes32 → (Short y.holding.val.val ∨ TableGood T ∧ ∃ h, holding.Holding.load T y.holding = ok (.Ok h)) →
    (stored.«seal» y >>= fun z => stored.load T me z.val.deref) = holding.Holding.load T y.holding >>= fun r => ok (forParty me r)

def StoredRefines : Prop := (∀ O, Stores O ∧ Guarded O) ∧ Reloads

/-- The checks of the test vector. -/
def Case.checks : List Bytes := [0x24c34969ed53795d59a01ddebe64bf2e7f112c56cb3fa53d07e886488de2ade9,
  0xb2152262b17edf712f61f3035167fd5c569ef0416a27fc442351224ca4e36203, 0xc1bfbee6ae8e4b31b80d289ba4b2981a7582c0afce73f1c615e959eb0bfe93b3,
  0x7295e93b4edc9e66198eef8432268eaaea59b3da5c883b58d9c527b06fa8d461].map (be 32)
/-- **The holdings of the test vector load from their stored forms**, with the crate's own hashes, as in the run of Reaches. Each form ends in
the check of the vector. It loads for its own party alone, and it is refused without its last byte, and with any other end of 32 bytes. -/
def KeptLoads : Prop := Wide → ∀ K Q, letI := made K Q; ∃ s T, setting.Setting.new 4#usize = ok (.Ok s) ∧
  table.Table.decode s (Code.slice Case.table) = ok (.Ok T) ∧ ∀ i < 4, ∀ y : Finished, y.holding = ⟨⟨Code.slice Case.holdings[i]!⟩⟩ →
    ∃ z h, stored.«seal» y = ok z ∧ bytes z.val.val = Case.holdings[i]! ++ Case.checks[i]! ∧ holding.Holding.load T y.holding = ok (.Ok h) ∧
      h.me.val = i + 1 ∧ ∀ me, stored.load T me z.val.deref = ok (if me = h.me then .Ok h else .Err .Members) ∧
        ∀ w : Slice U8, (w.val = z.val.val.dropLast ∨ ∃ c : List U8, c.length = 32 ∧ w.val = y.holding.val.val ++ c ∧ w.val ≠ z.val.val) →
          stored.load T me w = ok (.Err .Malformed)
/-- **Control.** For each party of a table and all bytes of the right length after its number and the name of the table, these bytes with
their check load for this party. -/
def Rewrites : Prop := ∀ [X : Ext] O T (me : Fin 256) (rest : Bytes), Wide → Runs X O → TableGood T → 1 ≤ me.val → me.val ≤ T.setting.n.val →
  65 + rest.length = (tableOf T).recordAt T.terms.views.val → let x := me :: bytes T.tab.val ++ rest
  ∃ h : holding.Holding, stored.load T h.me (Code.slice (storeForm O x)) = ok (.Ok h) ∧ h.me.val = me.val ∧ bytes h.bytes.val.val = x
/-- **Control.** In the specification, after a notarize vote the stored form loads as before the vote, and votes on each message of the view.
The holding that voted refuses a message with another digest, if the first digest is not zero. -/
def Forgets : Prop := ∀ [Lock] O T me x M M' v h h', loadStored O T me (storeForm O x) = .ok h → h.notarize O T M = .ok (v, h') →
  T.placeOf M' = T.placeOf M → loadStored O T me (storeForm O h'.bytes) = .ok h ∧ (∃ w, h.notarize O T M' = .ok w) ∧
    (digest O h.tab M ≠ .replicate 64 0 → digest O h.tab M ≠ digest O h.tab M' → h'.notarize O T M' = .error .Voted)

end Refine.Freshet
