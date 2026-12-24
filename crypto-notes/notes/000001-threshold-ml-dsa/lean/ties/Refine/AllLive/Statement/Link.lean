import Refine.AllLive.Statement.Reads
import Refine.AllLive.Statement.Bodies
import Rust.AllLiveLink.Funs
/-! # Heads, and the seal on a parcel

The public deal, Signer and Session stand in link.rs. They wrap those of Calls and Coordinator, here named inner. The claims say that each public call
returns on all incoming bytes, at states that the crate made, and they fix its whole result by that of the inner call: which tests come
first, which bytes go in, and which head or seal (the tag on the record) goes on.

The two hashes of link.rs are translated with it, so the heads of replies and the seals are cSHAKE256 here, whatever functions answer the
calls of hash.rs. The head of a request is a part of the session's name.
The proof in proofs/all-live.md reads both as random oracles. Here no count covers their calls, so no claim gives a chance that two heads meet or that
a seal hides its key. No claim says that the heads of two requests differ, and Commit answers any 32 bytes. One value under another head
gives Nobody, so a cheater stays unnamed at no cost and shields another. -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record Signer rows H deal encapsulate)

/-- The head of the reply of party i at a step (64 bytes), and the tag that seals its parcel, under its lasting key, to the name of a group. -/
def replyHead (nm : Dig) (i step : ℕ) (asked : Bytes) : Bytes :=
  first (standard.h "reply" (bs nm ++ le16 i ++ [.ofNat 256 step] ++ asked)) 64
def recordTag (lasting : Rime.Key) (i : ℕ) (gid : Dig) : Bytes := first (standard.h "record-tag" (bs lasting ++ le16 i ++ bs gid)) 32
/-- The head of the request of a step (1 Reveal, 2 Flag, 3 Respond): 32 bytes of the session's name. -/
def short (ssid : Dig) (step : ℕ) : Bytes := ((bs ssid).drop (16 * (step - 1))).take 32
/-- A request without its first 32 bytes, and a parcel without its last 32. -/
def body (m : Slice U8) : Slice U8 := .from (m.val.drop 32) ((List.length_drop ▸ Nat.sub_le ..).trans m.property)
def untagged (p : Slice U8) : Slice U8 := .from (p.val.take (p.length - 32)) ((List.length_take_le' ..).trans p.property)
/-- The inner call x returns. The result out is its refusal, or P holds of its value. -/
def After {α β : Type} (x : Result (Res α)) (out : Res β) (P : α → Prop) : Prop :=
  ∃ res, x = ok res ∧ match res with | .Err e => out = .Err e | .Ok y => P y
/-- A state that a signer of the row of a made, or one of any row under another name or number. -/
def Made {r : Row} (a : Signer r) (S : (r' : Row) → Signer r' → Prop) : Prop :=
  (∃ a', S r a') ∨ ∃ r' ∈ rows, ∃ a', S r' a' ∧ ForeignTo a' a
/-- Each value begins with the head of its place. -/
def Under (nm : Dig) (step : ℕ) (asked : Bytes) (vs : Slice (alloc.vec.Vec U8)) : Prop :=
  ∀ j < vs.length, replyHead nm (j + 1) step asked <+: (owned vs.val).getD j []
def Stripped (vs ws : Slice (alloc.vec.Vec U8)) : Prop := owned ws.val = (owned vs.val).map (·.drop 64)
/-- A step of a session on the replies vs. A call out of turn and a reply under another head leave the session as it is. Else the
inner step runs on the replies without their heads. -/
def Turn {α β : Type} (s : link.Session) (ready : Prop) (step : ℕ) (vs : Slice (alloc.vec.Vec U8))
    (inner : Slice (alloc.vec.Vec U8) → Result (Res α × coordinator.Session)) (y : Res β × link.Session)
    (P : α → coordinator.Session → Prop) : Prop :=
  if ¬ ready then y = (.Err .Refused, s) else if ¬ Under (dig s.session) step (bytes s.list.val) vs then y = (.Err .Nobody, s) else
    ∃ ws res s', Stripped vs ws ∧ inner ws = ok (res, s') ∧
      match res with | .Err e => y = (.Err e, { s with inner := s' }) | .Ok v => P v s'

variable [X : all_live.Ext] (φ : Fns) (O : Oracles) (R : (r : Row) → Links r)
/-- The claims on the dealer and a party. -/
structure PartyHeads : Prop where
  names : ∀ r ∈ rows, (∀ g rec, (R r).group g rec → link.Group.id g ⦃ n => dig n = gidOf φ O rec ⦄) ∧
    (∀ (x : link.Signer) a, (R r).signer x.inner a →
      x.party ⦃ i => i.val = a.i.val + 1 ⦄ ∧ x.group ⦃ g => g = x.inner.g ∧ dig g.gid = a.g.gid ⦄) ∧
    ∀ v a z, (R r).revealed v a z → dig v.session = z.2.ssid
  heads : (∀ v, link.Revealed.head v ⦃ h => bytes h.val = short (dig v.session) 2 ⦄) ∧
    ∀ f : link.Flagged, f.head ⦃ h => bytes h.val = short (dig f.session) 3 ⦄
  deal : ∀ r ∈ rows, ∀ x, IsRow x r → ∀ (keys : Slice (alloc.vec.Vec U8)) s, link.deal x keys s ⦃ out =>
    After (dealer.deal x keys s) out fun y =>
      let ek : r.Party → Rime.B 1568 := fun i => fix 1568 ((owned keys.val).getD i.val []); let c := seedFor O r (dig s) ek
      ∃ d ∈ run (κ := φ) O (deal (dealt φ r c) (encapsulate (dealt φ r c) ek) ek), Gives out fun z => z.1 = y.1 ∧
        owned z.2.val = (List.finRange r.N).map fun i =>
          parcelBytes (d.parcels i) ++ recordTag (d.keys i i) (i.val + 1) (gidOf φ O d.record) ⦄
  /-- V8: a parcel loads only if its last 32 bytes are the seal for the party's key, index and gid. -/
  load : ∀ s i b p, link.Signer.load s i b p ⦃ out => After (party.Signer.load s i b (untagged p)) out fun x =>
    ∀ r ∈ rows, ∀ a, (R r).signer x a →
      out = if bytes p.val = bytes (untagged p).val ++ recordTag (a.keys a.i) (a.i.val + 1) a.g.gid then .Ok ⟨x⟩
        else .Err .Coordinator ⦄
  commit : ∀ r ∈ rows, ∀ (x : link.Signer) a, (R r).signer x.inner a → ∀ (req : Slice U8) fresh, x.commit req fresh ⦃ out =>
    if req.length ≠ 32 then out = .Err .Malformed else After (x.inner.commit fresh) out fun y =>
      Gives out fun z => z.1 = y.1 ∧ bytes z.2.val = replyHead a.g.gid (a.i.val + 1) 0 (bytes req.val) ++ bytes y.2.val ⦄
  /-- V9: the seed leaves only under the head of the session that the party forms. -/
  reveal : ∀ r ∈ rows, ∀ (x : link.Signer) a c, (R r).signer x.inner a → Made a (fun r' a' => ∃ m, (R r').committed c a' m) →
    ∀ req ctx msg : Slice U8, x.reveal c req ctx msg ⦃ out =>
    if req.length < 32 then out = .Err .Malformed else After (x.inner.reveal c (body req) ctx msg) out fun y =>
      if ¬ short (dig y.1.session) 1 <+: bytes req.val then out = .Err .Refused else
      Gives out fun z => z.1 = y.1 ∧ bytes z.2.val = replyHead (dig y.1.session) (a.i.val + 1) 1 [] ++ bytes y.2.val ⦄
  flag : ∀ r ∈ rows, ∀ (x : link.Signer) a v, (R r).signer x.inner a → Made a (fun r' a' => ∃ z, (R r').revealed v a' z) →
    ∀ req : Slice U8, x.flag v req ⦃ out =>
    if ¬ short (dig v.session) 2 <+: bytes req.val then out = .Err .Refused else After (x.inner.flag v (body req)) out fun y =>
      Gives out fun z => z.1 = ⟨y.1, v.session⟩ ∧ bytes z.2.val = replyHead (dig v.session) (a.i.val + 1) 2 [] ++ bytes y.2.val ⦄
  respond : ∀ r ∈ rows, ∀ (x : link.Signer) a (f : link.Flagged), (R r).signer x.inner a →
    Made a (fun r' a' => ∃ z, (R r').flagged f.inner a' z) → ∀ req : Slice U8, x.respond f req ⦃ out =>
    if ¬ short (dig f.session) 3 <+: bytes req.val then out = .Err .Refused else After (x.inner.respond f.inner (body req)) out fun y =>
      Gives out fun z => bytes z.val = replyHead (dig f.session) (a.i.val + 1) 3 (bytes (body req).val) ++ bytes y.val ⦄

variable (desk : (r : Row) → coordinator.Session → Record r → Desk r → Prop)
/-- The session s holds the desk d, and the group g is that of its record or has another name. -/
def Called (r : Row) (s : link.Session) (rec : Record r) (d : Desk r) (g : group.Group) : Prop := desk r s.inner rec d ∧
  ((R r).group g rec ∧ dig g.gid = d.gid ∨ ∃ r' ∈ rows, ∃ rec', (R r').group g rec' ∧ gidOf φ O rec' ≠ d.gid)
/-- The claims on the coordinator. -/
structure DeskHeads : Prop where
  tests : (∀ g req j v, link.Session.commits g req j v ⦃ b =>
      b ↔ replyHead (dig g.gid) j.val 0 (bytes req.val) <+: bytes v.val ⦄) ∧
    (∀ (s : link.Session) j v, s.answers j v ⦃ b =>
      b ↔ replyHead (dig s.session) j.val s.step.val (bytes s.list.val) <+: bytes v.val ⦄) ∧
    (∀ s : link.Session, s.passed = coordinator.Session.impl.passed s.inner) ∧
    ∀ r ∈ rows, ∀ s rec d g, desk r s rec d → (R r).group g rec → dig g.gid = d.gid
  committed : ∀ r ∈ rows, ∀ g rec, (R r).group g rec → ∀ req (vs : Slice (alloc.vec.Vec U8)),
    link.Session.committed g req vs ⦃ out =>
    if vs.length ≠ r.N then out = .Err .Refused else if ¬ Under (gidOf φ O rec) 0 (bytes req.val) vs then out = .Err .Nobody else
    ∃ ws, Stripped vs ws ∧ After (coordinator.Session.committed g ws) out fun s =>
      Gives out fun z => z.inner = s ∧ dig z.session = 0 ∧ z.step = 0#u8 ∧ z.list.val = [] ⦄
  /-- The session's name hashes the desk's values and μ, as the model's Reveal hashes those of its request. -/
  reveal : ∀ r ∈ rows, ∀ s rec d g, Called φ O R desk r s rec d g → ∀ ctx msg, s.reveal g ctx msg ⦃ y =>
    ∃ res s', s.inner.reveal g ctx msg = ok (res, s') ∧ match res with
    | .Err e => y = (.Err e, { s with inner := s' })
    | .Ok v => ∃ z a, y = (.Ok z, { s with inner := s', session := a, step := 1#u8 }) ∧ bytes z.val = short (dig a) 1 ++ bytes v.val ∧
      dig a = run (κ := φ) O (H (.session d.gid (muOf φ O rec (bytes ctx.val) (bytes msg.val)) d.cms d.sum) :
        AllLive.Code r φ.kem Dig) ⦄
  revealed : ∀ r ∈ rows, ∀ s rec d g, Called φ O R desk r s rec d g → ∀ vs, s.revealed g vs ⦃ y =>
    Turn s (dig g.gid = d.gid ∧ d.stage = 2 ∧ vs.length = r.N) 1 vs (s.inner.revealed g) y fun v s' =>
      ∃ z, y = (.Ok z, { s with inner := s', step := 2#u8 }) ∧ bytes z.val = short (dig s.session) 2 ++ bytes v.val ⦄
  flagged : ∀ r ∈ rows, ∀ s rec d g, Called φ O R desk r s rec d g → ∀ vs, s.flagged g vs ⦃ y =>
    Turn s (dig g.gid = d.gid ∧ d.stage = 3 ∧ vs.length = r.N) 2 vs (s.inner.flagged g) y fun
      | none, s' => y = (.Ok none, { s with inner := s', step := 3#u8 })
      | some l, s' => ∃ z, y = (.Ok (some z), { s with inner := s', step := 3#u8, list := l }) ∧
        bytes z.val = short (dig s.session) 3 ++ bytes l.val ⦄
  responded : ∀ r ∈ rows, ∀ s rec d g, Called φ O R desk r s rec d g → ∀ vs, s.responded g vs ⦃ y =>
    Turn s (dig g.gid = d.gid ∧ d.stage = 4 ∧ vs.length = r.N) 3 vs (s.inner.responded g) y fun v s' =>
      y = (.Ok v, { s with inner := s' }) ⦄

omit X
/-- **The public calls wrap the inner ones**, under relations for which the claims of Refines hold. -/
def Wraps : Prop := ∀ (φ : Fns) (O : Oracles) [all_live.Ext], Computes φ O →
  ∃ (R : (r : Row) → Links r) (desk : (r : Row) → coordinator.Session → Record r → Desk r → Prop),
    (Claims φ O R ∧ CoordinatorClaims φ O R desk ∧ Reads O R) ∧ PartyHeads φ O R ∧ DeskHeads φ O R desk
end AllLive.Tie
