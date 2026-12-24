import Refine.AllLive.Statement.Link
import Refine.AllLive.Statement.Honest
/-! # Runs on the public calls

An honest run on the calls of link.rs gives what the run of Honest gives, and a session with heads gives only signatures that an inner
session gives. The head of a reply names its place, and a seal the name of its record, up to two named inputs of cSHAKE256 with one
value. No chance is claimed for such a pair. No claim says that a seal hides its key or cannot be forged, and whoever knows the lasting key
seals a parcel anew. -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record rows deal encapsulate load format)

/-- The run of honest on the public calls, with ask as the request of Commit. -/
def linked [all_live.Ext] (r : Row) (seeds : r.Party → Dig) (coins : Dig) (fresh : r.Party → Seed) (ask : Array U8 32#usize)
    (ctx msg : Slice U8) : OptionT Result (Bytes × Option Bytes) :=
  OptionT.mk (params.Row.find (pieces r) (u16 r.T) (u16 r.N)) >>= fun row =>
  (parties fun i => .lift (dealer.enrol (arr _ (seeds i)))) >>= gathered >>= fun keys =>
  passes (link.deal row keys (arr _ coins)) >>= fun (record, parcels) =>
  (parties fun i : r.Party => passes (link.Signer.load (arr _ (seeds i)) (u16 (i.val + 1)) record.deref
    parcels.val[i.val]!.deref)) >>= fun x =>
  passes (group.Group.read record.deref) >>= fun g =>
  (parties fun i => passes ((x i).commit ask.to_slice (arr _ (fresh i)))) >>= fun c =>
  (gathered fun i => (c i).2) >>= fun commits => passes (link.Session.committed g ask commits) >>= fun s =>
  steps (s.reveal g ctx msg) >>= fun (request, s) =>
  (parties fun i => passes ((x i).reveal (c i).1 request.deref ctx msg)) >>= fun v =>
  (gathered fun i => (v i).2) >>= fun sds => steps (s.revealed g sds) >>= fun (request, s) =>
  (parties fun i => passes ((x i).flag (v i).1 request.deref)) >>= fun f =>
  (gathered fun i => (f i).2) >>= fun bits => steps (s.flagged g bits) >>= fun
  | (none, _) => pure (bytes record.val, none)
  | (some request, s) =>
    (parties fun i => passes ((x i).respond (f i).1 request.deref)) >>= gathered >>= fun responses =>
    steps (s.responded g responses) >>= fun (σ, _) => pure (bytes record.val, σ.map fun σ => bytes σ.val)
/-- **Heads and seals of an honest run pass.** Under the premises of Sums both runs give one result, so Correct speaks of this run too. -/
def Same : Prop := ∀ (φ : Fns) (O : Oracles) [all_live.Ext], Computes φ O → ∀ r ∈ rows, ∀ seeds coins fresh ask (ctx msg : Slice U8),
  (∀ i, let ek i := φ.ek (seeds i); let c := run (κ := φ) O (encapsulate (dealt φ r (seedFor O r coins ek)) ek i)
    φ.dec (seeds i) c.1 = c.2) →
  (linked r seeds coins fresh ask ctx msg).run = (honest r seeds coins fresh ctx msg).run

/-- The sessions that the public calls reach under the group g, as in Reached. -/
inductive Led [all_live.Ext] (g : group.Group) : link.Session → Bytes × Bytes → Prop
  | committed {ask vs s} : link.Session.committed g ask vs = ok (.Ok s) → Led g s ([], [])
  | reveal {s m ctx msg out s'} : Led g s m → s.reveal g ctx msg = ok (.Ok out, s') → Led g s' (bytes ctx.val, bytes msg.val)
  | refused {s m ctx msg e s'} : Led g s m → s.reveal g ctx msg = ok (.Err e, s') → Led g s' m
  | revealed {s m vs y s'} : Led g s m → s.revealed g vs = ok (y, s') → Led g s' m
  | flagged {s m vs y s'} : Led g s m → s.flagged g vs = ok (y, s') → Led g s' m
  | responded {s m vs y s'} : Led g s m → s.responded g vs = ok (y, s') → Led g s' m
/-- Such a session under the group of the bytes record gives σ for the context and the message m. -/
def Shows [all_live.Ext] (record : Slice U8) (m : Bytes × Bytes) (σ : Bytes) : Prop := ∃ g s vs out s',
  group.Group.read record = ok (.Ok g) ∧ Led g s m ∧ s.responded g vs = ok (.Ok (some out), s') ∧ bytes out.val = σ
/-- **Each signature of a public session is one of an inner session.** So the game's verifier accepts it, and with the crate's own
hash.rs Verify does not reject it. -/
def Stays : Prop := (∀ (φ : Fns) (O : Oracles) [all_live.Ext], Computes φ O → ∀ record m σ, Shows record m σ → Outputs record m σ ∧
    ∀ r ∈ rows, ∀ rec : Record r, Fits rec.toHead → bytes record.val = recordBytes r rec → m.1.length < 256 ∧
      run (κ := φ) (r := r) O (accepts AllLive.fips 55 (pkOf O rec) (format m.1 m.2) (Fips204.decodeSig σ))) ∧
  ∀ (X : all_live.Ext) φ O, Computes (X := X) φ O → ∀ record m σ, @Shows (bodies X) record m σ →
    ∀ v ∈ verify (((bytes record.val).drop 3).take 1952) m.1 m.2 σ, v = some true

/-- The inputs x and y differ, and cSHAKE256 under this label gives the same n bytes on both. -/
def Clash (label : String) (n : ℕ) (x y : Bytes) : Prop := x ≠ y ∧ first (standard.h label x) n = first (standard.h label y) n
/-- **The head of a reply names its session, place, step and request.** This holds for each function on these inputs with values of 64 bytes. -/
def HeadNames : Prop := ∀ (n n' : Dig) (i i' k k' : ℕ) (a a' v : Bytes), i < 2 ^ 16 → i' < 2 ^ 16 → k < 256 → k' < 256 →
  replyHead n i k a <+: v → replyHead n' i' k' a' <+: v → (n, i, k, a) = (n', i', k', a') ∨
    Clash "reply" 64 (bs n ++ le16 i ++ [.ofNat 256 k] ++ a) (bs n' ++ le16 i' ++ [.ofNat 256 k'] ++ a')
/-- **A late reply names nobody.** At each of the four steps, a value under the head of another name, place, step or request is set aside,
and a session stays as it is. Two sessions under one name are not covered. -/
def Late : Prop := ∀ (φ : Fns) (O : Oracles) [all_live.Ext], Computes φ O → ∀ b g (vs : Slice (alloc.vec.Vec U8)) j n' i' k' a',
  group.Group.read b = ok (.Ok g) → j < vs.length → i' < 2 ^ 16 → k' < 256 → replyHead n' i' k' a' <+: (owned vs.val).getD j [] →
  let Aside (n : Dig) (k : ℕ) (a : Bytes) (P : Abort → Prop) := (n, j + 1, k, a) ≠ (n', i', k', a') → P .Refused ∨ P .Nobody ∨
    Clash "reply" 64 (bs n ++ le16 (j + 1) ++ [.ofNat 256 k] ++ a) (bs n' ++ le16 i' ++ [.ofNat 256 k'] ++ a')
  (∀ ask, Aside (dig g.gid) 0 (bytes ask.val) fun e => link.Session.committed g ask vs = ok (.Err e)) ∧
  ∀ s m, Led g s m → let n := dig s.session; let a := bytes s.list.val
    Aside n 1 a (fun e => s.revealed g vs = ok (.Err e, s)) ∧ Aside n 2 a (fun e => s.flagged g vs = ok (.Err e, s)) ∧
    Aside n 3 a fun e => s.responded g vs = ok (.Err e, s)
/-- **A seal binds the name of its record and its place.** If a parcel of a deal, with the seal of the deal, loads under any record, seed and
number, then the lasting key that it opens to, the number and the name of that record are those of the deal. -/
def TagBinds : Prop := ∀ (φ : Fns) (O : Oracles) [all_live.Ext], Computes φ O → ∀ r ∈ rows, ∀ x keys s record parcels, IsRow x r →
  link.deal x keys s = ok (.Ok (record, parcels)) →
  let ek : r.Party → Rime.B 1568 := fun i => fix 1568 ((owned keys.val).getD i.val []); let c := seedFor O r (dig s) ek
  ∃ d ∈ run (κ := φ) O (deal (dealt φ r c) (encapsulate (dealt φ r c) ek) ek), bytes record.val = recordBytes r d.record ∧
    ∀ (i : r.Party) sd n b y, link.Signer.load sd n b parcels.val[i.val]!.deref = ok (.Ok y) →
      ∃ r' ∈ rows, ∃ (rec : Record r') (j : r'.Party), bytes b.val = recordBytes r' rec ∧ n.val = j.val + 1 ∧
        ∃ a ∈ run (κ := φ) O (load rec j (dig sd) (parcelOf r' (parcelBytes (d.parcels i)))),
          a.keys j = d.keys i i ∧ j.val = i.val ∧ gidOf φ O rec = gidOf φ O d.record ∨ Clash "record-tag" 32
            (bs (a.keys j) ++ le16 (j.val + 1) ++ bs (gidOf φ O rec)) (bs (d.keys i i) ++ le16 (i.val + 1) ++ bs (gidOf φ O d.record))

/-! ## The tests bite -/
section
variable [all_live.Ext]
/-- The parcel p loads, and p' differs from it in the seal alone. -/
def OtherTag (s : Array U8 64#usize) (i : U16) (b p p' : Slice U8) : Prop := (∃ x, link.Signer.load s i b p = ok (.Ok x)) ∧ untagged p' = untagged p ∧ p' ≠ p
/-- A loaded party x commits to c and reveals on q, and q' differs from q in the head alone. -/
def OtherHead (x : link.Signer) (c : party.Committed) (q q' ctx msg : Slice U8) : Prop :=
  (∃ s i b p, link.Signer.load s i b p = ok (.Ok x)) ∧
  (∃ ask fresh out, x.commit ask fresh = ok (.Ok (c, out))) ∧ (∃ y, x.reveal c q ctx msg = ok (.Ok y)) ∧
  body q' = body q ∧ 32 ≤ q'.length ∧ q' ≠ q
/-- A reached session takes the seeds vs, and vs' differ from them in heads alone. -/
def OtherReply (g : group.Group) (s : link.Session) (vs vs' : Slice (alloc.vec.Vec U8)) : Prop :=
  (∃ b m, group.Group.read b = ok (.Ok g) ∧ Led g s m) ∧
  (∃ y s', s.revealed g vs = ok (.Ok y, s')) ∧ (owned vs'.val).map (·.drop 64) = (owned vs.val).map (·.drop 64) ∧ vs' ≠ vs
end
/-- **A changed seal or head is refused.** The inner Reveal passes on the request, and the seed stays in. The session stays as it is. -/
def Bites : Prop := ∀ (φ : Fns) (O : Oracles) [all_live.Ext], Computes φ O →
  (∀ s i b p p', OtherTag s i b p p' → link.Signer.load s i b p' = ok (.Err .Coordinator)) ∧
  (∀ x c q q' ctx msg, OtherHead x c q q' ctx msg → x.reveal c q' ctx msg = ok (.Err .Refused) ∧
    ∃ y, x.inner.reveal c (body q') ctx msg = ok (.Ok y)) ∧
  ∀ g s vs vs', OtherReply g s vs vs' → s.revealed g vs' = ok (.Err .Nobody, s)

/-! ## Witnesses -/
/-- Under some outside calls an honest run on the public calls signs, with each request of Commit, and the premises of the first half of
Stays, of TagBinds and of the three parts of Bites are met. No run meets the second half of Stays, a session that signs at SHAKE. In the
proof the matrix, the pieces and the nonces are zero. -/
def LinkedRun : Prop := ∃ (φ : Fns) (O : Oracles) (X : all_live.Ext), Computes (X := X) φ O ∧
  (∃ r ∈ rows, ∃ seeds coins fresh ctx msg record σ, ∀ ask, (linked r seeds coins fresh ask ctx msg).run = ok (some (record, some σ))) ∧
  (∃ r ∈ rows, ∃ x keys s record parcels, IsRow x r ∧ link.deal x keys s = ok (.Ok (record, parcels)) ∧
    ∃ (i : r.Party) (sd n b y : _), link.Signer.load sd n b parcels.val[i.val]!.deref = ok (.Ok y)) ∧
  (∃ record m σ, Shows record m σ) ∧ (∃ s i b p p', OtherTag s i b p p') ∧ (∃ x c q q' ctx msg, OtherHead x c q q' ctx msg) ∧
  ∃ g s vs vs', OtherReply g s vs vs'
/-- Control: under some outside calls a sealed parcel loads under one record, and under another record (a changed copy in the proof)
the inner load passes and the public load refuses. Two heads and two seals differ at cSHAKE256 itself. -/
def SealBites : Prop := (∃ (φ : Fns) (O : Oracles) (X : all_live.Ext), Computes (X := X) φ O ∧ ∃ s n b b' p,
    (∃ x, link.Signer.load s n b p = ok (.Ok x)) ∧ (∃ x, party.Signer.load s n b' (untagged p) = ok (.Ok x)) ∧
    link.Signer.load s n b' p = ok (.Err .Coordinator)) ∧ recordTag 0 1 0 ≠ recordTag 0 1 1 ∧ replyHead 0 1 1 [] ≠ replyHead 0 1 2 []
/-- The premises of Late are met at a session that would take seeds, by a head of another step, and the result is Nobody. -/
def LateMet : Prop := ∃ (φ : Fns) (O : Oracles) (X : all_live.Ext), Computes (X := X) φ O ∧
  ∃ (b : Slice U8) (g : group.Group) (s : link.Session) (m : Bytes × Bytes) (vs vs' : Slice (alloc.vec.Vec U8)),
    group.Group.read b = ok (.Ok g) ∧ Led g s m ∧ (∃ y s', s.revealed g vs = ok (.Ok y, s')) ∧ 0 < vs'.length ∧
    replyHead (dig s.session) 1 2 [] <+: (owned vs'.val).getD 0 [] ∧
    replyHead (dig s.session) 1 1 (bytes s.list.val) ≠ replyHead (dig s.session) 1 2 [] ∧ s.revealed g vs' = ok (.Err .Nobody, s)
end AllLive.Tie
