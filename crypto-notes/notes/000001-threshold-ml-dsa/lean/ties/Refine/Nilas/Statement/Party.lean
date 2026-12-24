import Refine.Nilas.Statement.Oracles
/-!
# The crate nilas refines Nilas's parties: the claims

Each claim quantifies over every `X` and `O` with `Runs X O`, every group that holds a committee, and every request of
bytes. A Rust state holds a model run by a relation (`HoldsOffer`, `HoldsOpened`, `HoldsSigner`); a nonce or bound
nonce that the application keeps holds the model's nonce of its number. The model may keep a nonce that the crate has
used up at a refusal, since a Rust value that a step consumes cannot be offered again. That rests on Rust's ownership:
the five types of states have no `Clone`, which Lean does not see. The hedge is no part of a model run, so each claim
says apart that the step keeps it.
-/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust nilas Classical

variable (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes)

/-! ## Requests and replies on bytes -/

/-- `T` digests of 64 bytes, one after the other. -/
def digestsOf (T : ℕ) (x : Bytes) : List Dig := (List.range T).map fun j => fix 64 ((x.drop (64 * j)).take 64)
/-- `T` openings of 48 bytes, one after the other, if the length is right. -/
def openingsOf (T : ℕ) (x : Bytes) : Option (List Seed) :=
  if x.length = 48 * T then some ((List.range T).map fun j => fix 48 ((x.drop (48 * j)).take 48)) else none
/-- The request of Open: `S`, `T` digests, a salt and the sum of the bodies, each value below `q`. -/
def openOf (T : ℕ) (x : Bytes) : Option (List ℕ × List Dig × Nilas.Salt × Vec 6 Fq) :=
  if x.length = 65 * T + 32 + 4416 ∧ ∀ i < 1536, field 23 (x.drop (65 * T + 32)) i < q then
    some ((x.take T).map Fin.val, digestsOf T (x.drop T), fix 32 (x.drop (65 * T)),
      fun i => (field 23 (x.drop (65 * T + 32)) i : Fq))
  else none
/-- The terms at the head of a request of Open, and the place after them, if the request holds them. -/
def termsOf (x : Bytes) : Option (Nilas.Terms × ℕ) :=
  if 17 ≤ x.length ∧ 17 + (x.getD 16 0).val ≤ x.length then
    some (⟨number (x.take 8), number ((x.drop 8).take 8), (x.drop 17).take (x.getD 16 0).val⟩, 17 + (x.getD 16 0).val)
  else none
/-- The request of Reveal: a salt, `T` digests, the sum of the padded commitments at `b` bits, and the context (after
its length byte) and the message that the coordinator asks the party to approve. -/
def revealOf (T b : ℕ) (x : Bytes) : Option (Nilas.Salt × List Dig × Pad b × Bytes × Bytes) :=
  let a := 32 + 64 * T + 192 * b
  if a < x.length ∧ (x.getD a 0).val ≤ x.length - a - 1 then
    some (fix 32 x, digestsOf T (x.drop 32), (fun i => (field b (x.drop (32 + 64 * T)) i : ZMod (2 ^ b))),
      (x.drop (a + 1)).take (x.getD a 0).val, x.drop (a + 1 + (x.getD a 0).val))
  else none
/-- A vector mod `q` packed at 23 bits. -/
def bodyBytes (v : Vec 6 Fq) : Bytes := bitPack 23 fun i => (v i).val
/-- A pad mod `2^b` packed at `b` bits. -/
def padBytes {b : ℕ} (v : Pad b) : Bytes := bitPack b fun i => (v i).val
/-- A response: each value plus `2^(b - 1)`, mod `2^b`, at `b` bits. -/
def responseBytes (b : ℕ) (z : Vec 5 ℤ) : Bytes := bitPack b fun i => ((z i + 2 ^ (b - 1)) % 2 ^ b).toNat
/-- The model's refusal that a Rust refusal names. A group other than the share's (`List`) is no step of the model. -/
def abortOf : nilas.Abort → Option Nilas.Abort
  | .Malformed => some .malformed | .SignerSet => some .signerSet | .OwnCommitment => some .ownCommitment
  | .Terms => some .terms | .Opening => some .opening | .Budget => some .budget | .Identity => some .identity
  | .Vouch => some .vouch | .Response => some .response | .List => none | .Disagreement => none

/-! ## Rust states as model runs -/

/-- What every run of the party holds from Offer on: the committee, its hash and the party's number in it. -/
def Base (r : Nilas.Run Bytes P.b) (party : ℕ) : Prop :=
  r.L = L ∧ r.h = ans O set P.b (.list L) ∧ r.i = party ∧ 1 ≤ party ∧ party ≤ L.n
/-- The Rust offer holds the run right after Offer. -/
def HoldsOffer (x : party.Offer) (r : Nilas.Run Bytes P.b) : Prop :=
  Base O set P L r x.party.val ∧ fixed 64 x.list.val = r.h ∧ fixed 32 x.rho.val = (aOf O).1 ∧
  intVec 5 x.secret.s1.val = r.s.1 ∧ Small (2 ^ 24) 5 x.secret.s1.val ∧
  fixed 48 x.opening.val = r.op ∧ fixed 64 x.digest.val = r.cm ∧ r.opened = none ∧ r.key = none ∧
  r.made = 0 ∧ r.count = 0 ∧ r.answered = 0 ∧ r.ledger = 0 ∧ ∀ n, r.nonces n = none
/-- The Rust share holds the opened key `o` of the run: signer set, place, key id, turned `s₁` and the count of nonces. -/
def HoldsShare (x : party.Share) (r : Nilas.Run Bytes P.b) (o : Nilas.Opened) : Prop :=
  Base O set P L r (nats x.signers.val)[x.place.val]! ∧ fixed 64 x.list.val = r.h ∧
  fixed 32 x.rho.val = (aOf O).1 ∧ nats x.signers.val = o.S ∧
  Nilas.SignerSet P.T L o.S r.i ∧ x.place.val = r.place o.S ∧
  x.place.val < o.S.length ∧ fixed 64 x.kid.val = o.kid ∧ o.r = ans O set P.b (.turn o.kid) ∧
  intVec 5 x.secret.s1.val = rot (Nilas.turn o.r x.place.val) r.s.1 ∧ Small (2 ^ 24) 5 x.secret.s1.val ∧
  x.made.val = r.made ∧ r.made ≤ P.cap ∧ ∀ n, r.made ≤ n → r.nonces n = none
/-- The Rust opened share holds the run after Open and before Finish. -/
def HoldsOpened (x : party.Opened) (r : Nilas.Run Bytes P.b) : Prop :=
  ∃ o, r.opened = some o ∧ r.key = none ∧ HoldsShare O set P L x.share r o ∧
  x.digests.val.length = 64 * P.T ∧ digestsOf P.T (bytes x.digests.val) = o.ds ∧ Within q 6 x.sum.val ∧
  modQ 6 x.sum.val = o.sum ∧ terms x.terms = o.terms ∧ o.terms.free.length ≤ 255 ∧ r.count = 0 ∧ r.answered = 0 ∧ r.ledger = 0
/-- The Rust signer holds the run after Finish: the hash `tr` of its key, its counts and its ledger. -/
def HoldsSigner (x : party.Signer) (r : Nilas.Run Bytes P.b) : Prop :=
  ∃ o t, r.opened = some o ∧ r.key = some t ∧ HoldsShare O set P L x.share r o ∧
  List.ofFn (fixed 64 x.tr.val) = take 64 (O.h (PK.of (aOf O) t).encode) ∧
  x.revealed.val = r.count ∧ x.answered.val = r.answered ∧ r.answered ≤ r.count ∧ r.count ≤ P.cap ∧
  sums x.ledger = r.ledger ∧ ∀ j, r.ledger j ≤ P.B * 2 ^ 32
/-- A nonce that the application keeps holds the model's unbound nonce `e` of the key id and place. -/
def HoldsNonce (x : party.Nonce) (kid : Dig) (place : ℕ) (e : Nilas.Nonce P.b) : Prop :=
  fixed 64 x.kid.val = kid ∧ x.place.val = place ∧ intVec 5 x.y.val = e.y.1 ∧ Small (2 ^ 24) 5 x.y.val ∧
  fixed 48 x.opening.val = e.op ∧ fixed 64 x.digest.val = e.cm ∧ e.bound = none
/-- A bound nonce that the application keeps holds the model's bound nonce `e`. -/
def HoldsBound (x : party.Bound) (kid : Dig) (place : ℕ) (e : Nilas.Nonce P.b) : Prop :=
  fixed 64 x.kid.val = kid ∧ x.place.val = place ∧ intVec 5 x.y.val = e.y.1 ∧ Small (2 ^ 24) 5 x.y.val ∧
  ∃ β : Nilas.Binding P.b, e.bound = some β ∧ List.ofFn (fixed 64 x.mu.val) = β.mu ∧ fixed 32 x.salt.val = β.salt ∧
    x.digests.val.length = 64 * P.T ∧ digestsOf P.T (bytes x.digests.val) = β.ds ∧ Within (2 ^ P.b) 6 x.sum.val ∧
    modB P.b 6 x.sum.val = β.sum ∧ β.g = ans O set P.b (.spin kid β.mu β.salt β.ds)

/-! ## The claims -/

/-- **Offer.** A party number outside the committee is refused; otherwise the reply is the model's offer on the crate's
drawn share and opening, and the offer holds the run. -/
def Offers : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (i : U8) (seed lasting : Std.Array U8 64#usize) (p : ℕ), Runs X O →
    GroupIs O grp P L set → @party.Offer.new X grp i seed lasting ⦃ res => match res with
    | .Err k => k = .SignerSet ∧ ¬ (1 ≤ i.val ∧ i.val ≤ L.n)
    | .Ok (x, reply) =>
      let d := shareDraw O grp.row (bytes seed.val) (bytes lasting.val) (ans O set P.b (.list L)) i.val
      fixed 64 x.secret.hedge.val = d.2.2 ∧
      match eval (ans O set P.b) (Nilas.offer P (aOf O) p L i.val d.1 d.2.1) with
      | some (r, cm, body) => HoldsOffer O set P L x r ∧ bytes reply.val = List.ofFn cm ++ bodyBytes body
      | none => False ⦄

/-- **Open.** The request begins with the terms that the coordinator sent; terms other than the application's are a
disagreement, which the model's party never approves. A rest of the wrong length or with a value of the sum not below
`q` is malformed; otherwise the step is the model's open on the decoded request, with the application's terms. -/
def Opens : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (x : party.Offer) (r : Nilas.Run Bytes P.b) (request : Slice U8)
    (τ : certificate.Terms), Runs X O → GroupIs O grp P L set → HoldsOffer O set P L x r →
    request.val.length + 256 ≤ Usize.max →
    @party.Offer.open X x grp request τ ⦃ res => match termsOf (bytes request.val) with
    | none => res = .Err .Malformed
    | some (τ', e) => if τ' ≠ terms τ then res = .Err .Disagreement else
    match openOf P.T ((bytes request.val).drop e) with
    | none => res = .Err .Malformed
    | some (S, ds, salt, sum) => match eval (ans O set P.b) (Nilas.open P S ds salt sum (terms τ) r), res with
      | some (.ok op, r'), .Ok (y, reply) => HoldsOpened O set P L y r' ∧ y.share.secret.hedge = x.secret.hedge ∧
          bytes reply.val = List.ofFn op
      | some (.error k, _), .Err k' => abortOf k' = some k
      | _, _ => False ⦄

/-- **Commit**, from an opened share or a signer: the model's commit on the crate's drawn nonce, stored at the next
number; the application keeps the nonce. -/
def Commits : Prop :=
  (∀ (X : nilas.Ext) (grp : list.Group) (x : party.Opened) (r : Nilas.Run Bytes P.b) (seed : Std.Array U8 64#usize),
    Runs X O → GroupIs O grp P L set → HoldsOpened O set P L x r →
    @party.Opened.commit X x grp seed ⦃ out => out.2.share.secret.hedge = x.share.secret.hedge ∧ ∃ o, r.opened = some o ∧
      let d := nonceDraw O grp.row (bytes seed.val) (bytes x.share.secret.hedge.val) o.kid r.made
      match eval (ans O set P.b) (Nilas.commit P (aOf O) d.1 d.2 r), out.1 with
      | some (.ok (cm, pad), r'), .Ok (n, reply) => HoldsOpened O set P L out.2 r' ∧
          (∃ e, r'.nonces r.made = some e ∧ HoldsNonce P n o.kid x.share.place.val e) ∧
          bytes reply.val = List.ofFn cm ++ padBytes pad
      | some (.error k, r'), .Err k' => abortOf k' = some k ∧ HoldsOpened O set P L out.2 r'
      | _, _ => False ⦄) ∧
  ∀ (X : nilas.Ext) (grp : list.Group) (x : party.Signer) (r : Nilas.Run Bytes P.b) (seed : Std.Array U8 64#usize),
    Runs X O → GroupIs O grp P L set → HoldsSigner O set P L x r →
    @party.Signer.commit X x grp seed ⦃ out => out.2.share.secret.hedge = x.share.secret.hedge ∧ ∃ o, r.opened = some o ∧
      let d := nonceDraw O grp.row (bytes seed.val) (bytes x.share.secret.hedge.val) o.kid r.made
      match eval (ans O set P.b) (Nilas.commit P (aOf O) d.1 d.2 r), out.1 with
      | some (.ok (cm, pad), r'), .Ok (n, reply) => HoldsSigner O set P L out.2 r' ∧
          (∃ e, r'.nonces r.made = some e ∧ HoldsNonce P n o.kid x.share.place.val e) ∧
          bytes reply.val = List.ofFn cm ++ padBytes pad
      | some (.error k, r'), .Err k' => abortOf k' = some k ∧ HoldsSigner O set P L out.2 r'
      | _, _ => False ⦄

/-- **Finish.** The openings are tested and the key formed as in the model; the statement is the model's vouch, the string
that the party's identity key signs. -/
def Finishes : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (x : party.Opened) (r : Nilas.Run Bytes P.b) (request : Slice U8),
    Runs X O → GroupIs O grp P L set → HoldsOpened O set P L x r →
    @party.Opened.finish X x grp request ⦃ res => match openingsOf P.T (bytes request.val) with
    | none => res = .Err .Malformed
    | some ops =>
      match eval (ans O set P.b) (Nilas.finish P (aOf O) ops r), res with
      | some (.ok m, r'), .Ok (y, st) => HoldsSigner O set P L y r' ∧ y.share.secret.hedge = x.share.secret.hedge ∧ st.party.val = r.i ∧
          Nilas.formatted Nilas.vouchContext (bytes st.bytes.val) = m
      | some (.error k, _), .Err k' => abortOf k' = some k
      | _, _ => False ⦄

/-- **Vouch.** A statement on another list is refused. Else it is signed under the context of vouches by the identity key of its party, if the key that
the identity holds is the one that the committee lists. The model signs a run's vouch once, at Finish. -/
def Vouches : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (st : party.Statement) (id : certificate.Identity) (rnd : Std.Array U8 32#usize),
    Runs X O → GroupIs O grp P L set → 1 ≤ st.party.val → st.party.val ≤ L.n → 64 ≤ st.bytes.val.length →
    @party.Statement.vouch X st grp id rnd ⦃ res =>
      if fix 64 (bytes st.bytes.val) ≠ ans O set P.b (.list L) then res = .Err .List
      else if L.key st.party.val = some (bytes id.public.val) then
        match O.sign (setNo id.set) (bytes id.secret.val) (Nilas.formatted Nilas.vouchContext (bytes st.bytes.val))
          (fixed 32 rnd.val), res with
        | some σ, .Ok v => bytes v.val = σ
        | none, .Err k => k = .Identity
        | _, _ => False
      else res = .Err .Identity ⦄

/-- **Load.** The process of the identity key reads a statement from its bytes. The refusals come in the crate's order: the encoding
of the terms, the total length and the byte `T` (`Malformed`), the hash of the list and the seed of the matrix (`List`), a signer set
that holds the party (`SignerSet`), and the dates (`Terms`). A string that passes is kept whole, for this party. Each statement that
Finish makes, on terms with the dates that Open tests, comes back as the same value under the group and the place of its run.
That only such bytes reach the call is the host's duty. -/
def Loads : Prop :=
  (∀ (grp : list.Group) (i : U8) (x : Slice U8), GroupIs O grp P L set → x.val.length + 256 ≤ Usize.max →
    party.Statement.load grp i x ⦃ res => let c := bytes x.val
      match termsOf (c.drop (65 + P.T + 1952)) with
      | none => res = .Err .Malformed
      | some (τ, n) =>
        if c.length ≠ 65 + P.T + 1952 + n ∨ (c.getD 64 0).val ≠ P.T then res = .Err .Malformed
        else if fix 64 c ≠ ans O set P.b (.list L) ∨ fix 32 (c.drop (65 + P.T)) ≠ (aOf O).1 then res = .Err .List
        else if ¬ Nilas.SignerSet P.T L (((c.drop 65).take P.T).map Fin.val) i.val then res = .Err .SignerSet
        else if ¬ (τ.notBefore ≤ τ.notAfter ∧ τ.notAfter ≤ L.last) then res = .Err .Terms
        else ∃ st, res = .Ok st ∧ st.party = i ∧ st.bytes.val = x.val ⦄) ∧
  ∀ (X : nilas.Ext) (grp : list.Group) (x : party.Opened) (r : Nilas.Run Bytes P.b) (o : Nilas.Opened) (request : Slice U8)
    (y : party.Signer) (st : party.Statement), Runs X O → GroupIs O grp P L set → HoldsOpened O set P L x r → r.opened = some o →
    o.terms.notBefore ≤ o.terms.notAfter → o.terms.notAfter ≤ L.last →
    @party.Opened.finish X x grp request = ok (.Ok (y, st)) → party.Statement.load grp st.party st.bytes.deref = ok (.Ok st)

/-- **Reveal.** The application names its nonce and the message it approves; a request that asks for another context or
message is a disagreement, and leaves the signer as it was. Otherwise the step is the model's reveal of that nonce's
number on the decoded request and the message. -/
def Reveals : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (x : party.Signer) (r : Nilas.Run Bytes P.b) (nc : party.Nonce) (n : ℕ)
    (e : Nilas.Nonce P.b) (o : Nilas.Opened) (request ctx M : Slice U8),
    Runs X O → GroupIs O grp P L set → HoldsSigner O set P L x r → r.opened = some o → r.nonces n = some e →
    HoldsNonce P nc o.kid x.share.place.val e →
    @party.Signer.reveal X x grp nc request ctx M ⦃ out => out.2.share.secret.hedge = x.share.secret.hedge ∧
    match revealOf P.T P.b (bytes request.val) with
    | none => out.1 = .Err .Malformed ∧ HoldsSigner O set P L out.2 r
    | some (salt, ds, sum, ctx', M') => if (ctx', M') ≠ (bytes ctx.val, bytes M.val) then
        out.1 = .Err .Disagreement ∧ HoldsSigner O set P L out.2 r else
      match eval (ans O set P.b) (Nilas.reveal P (aOf O) n salt ds sum (bytes ctx.val) (bytes M.val) r), out.1 with
      | some (.ok op, r'), .Ok (bd, reply) => HoldsSigner O set P L out.2 r' ∧ bytes reply.val = List.ofFn op ∧
          ∃ e', r'.nonces n = some e' ∧ HoldsBound O set P bd o.kid x.share.place.val e'
      | some (.error k, r'), .Err k' => abortOf k' = some k ∧ HoldsSigner O set P L out.2 r'
      | _, _ => False ⦄

/-- **Answer.** The application names its bound nonce; the step is the model's answer on the decoded openings, and the
reply is the response at the row's `z_bits`. -/
def Answers : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (x : party.Signer) (r : Nilas.Run Bytes P.b) (bd : party.Bound) (n : ℕ)
    (e : Nilas.Nonce P.b) (o : Nilas.Opened) (request : Slice U8),
    Runs X O → GroupIs O grp P L set → HoldsSigner O set P L x r → r.opened = some o → r.nonces n = some e →
    HoldsBound O set P bd o.kid x.share.place.val e →
    @party.Signer.answer X x grp bd request ⦃ out => out.2.share.secret.hedge = x.share.secret.hedge ∧
    match openingsOf P.T (bytes request.val) with
    | none => out.1 = .Err .Malformed ∧ HoldsSigner O set P L out.2 r
    | some ops => match eval (ans O set P.b) (Nilas.answer P (aOf O) n ops r), out.1 with
      | some (.ok z, r'), .Ok reply => HoldsSigner O set P L out.2 r' ∧
          bytes reply.val = responseBytes grp.row.z_bits.val z
      | some (.error k, r'), .Err k' => abortOf k' = some k ∧ HoldsSigner O set P L out.2 r'
      | _, _ => False ⦄

/-- **A foreign group.** Each step of a share refuses a group whose list or matrix is not the share's, and keeps its state. -/
def ForeignGroups : Prop :=
  (∀ (X : nilas.Ext) (grp : list.Group) (x : party.Offer) (request : Slice U8) (τ : certificate.Terms),
    grp.list.hash ≠ x.list ∨ grp.basis.rho ≠ x.rho → @party.Offer.open X x grp request τ ⦃ res => res = .Err .List ⦄) ∧
  (∀ (X : nilas.Ext) (grp : list.Group) (x : party.Opened) (seed : Std.Array U8 64#usize),
    grp.list.hash ≠ x.share.list ∨ grp.basis.rho ≠ x.share.rho →
    @party.Opened.commit X x grp seed ⦃ out => out = (.Err .List, x) ⦄) ∧
  (∀ (X : nilas.Ext) (grp : list.Group) (x : party.Signer) (seed : Std.Array U8 64#usize),
    grp.list.hash ≠ x.share.list ∨ grp.basis.rho ≠ x.share.rho →
    @party.Signer.commit X x grp seed ⦃ out => out = (.Err .List, x) ⦄) ∧
  (∀ (X : nilas.Ext) (grp : list.Group) (x : party.Opened) (request : Slice U8),
    grp.list.hash ≠ x.share.list ∨ grp.basis.rho ≠ x.share.rho →
    @party.Opened.finish X x grp request ⦃ res => res = .Err .List ⦄) ∧
  (∀ (X : nilas.Ext) (grp : list.Group) (x : party.Signer) (nc : party.Nonce) (request ctx M : Slice U8),
    grp.list.hash ≠ x.share.list ∨ grp.basis.rho ≠ x.share.rho →
    @party.Signer.reveal X x grp nc request ctx M ⦃ out => out = (.Err .List, x) ⦄) ∧
  ∀ (X : nilas.Ext) (grp : list.Group) (x : party.Signer) (bd : party.Bound) (request : Slice U8),
    grp.list.hash ≠ x.share.list ∨ grp.basis.rho ≠ x.share.rho →
    @party.Signer.answer X x grp bd request ⦃ out => out = (.Err .List, x) ⦄

/-- **A foreign nonce.** Reveal and Answer refuse a nonce of another key or place once the request has passed its first
tests, and keep the signer. -/
def ForeignNonces : Prop :=
  (∀ (X : nilas.Ext) (grp : list.Group) (x : party.Signer) (r : Nilas.Run Bytes P.b) (nc : party.Nonce)
    (request ctx M : Slice U8), GroupIs O grp P L set → HoldsSigner O set P L x r →
    nc.kid ≠ x.share.kid ∨ nc.place ≠ x.share.place → @party.Signer.reveal X x grp nc request ctx M ⦃ out => out.2 = x ∧
      out.1 = .Err (match revealOf P.T P.b (bytes request.val) with
        | none => .Malformed
        | some (_, _, _, ctx', M') => if (ctx', M') ≠ (bytes ctx.val, bytes M.val) then .Disagreement else .OwnCommitment) ⦄) ∧
  ∀ (X : nilas.Ext) (grp : list.Group) (x : party.Signer) (r : Nilas.Run Bytes P.b) (bd : party.Bound)
    (request : Slice U8), GroupIs O grp P L set → HoldsSigner O set P L x r →
    bd.kid ≠ x.share.kid ∨ bd.place ≠ x.share.place → @party.Signer.answer X x grp bd request ⦃ out => out.2 = x ∧
      out.1 = .Err (if request.val.length = 48 * P.T then .OwnCommitment else .Malformed) ⦄

/-- **What the application reads.** The terms, signers and message that a request asks it to approve, the test of one
opening ahead of Finish or Answer, and the string to vouch for. -/
def Shows : Prop :=
  (∀ request : Slice U8, request.val.length + 256 ≤ Usize.max → party.terms_of request ⦃ res =>
    match termsOf (bytes request.val), res with
    | some (τ, _), .Ok t => terms t = τ
    | none, .Err k => k = .Malformed
    | _, _ => False ⦄) ∧
  (∀ (grp : list.Group) (request : Slice U8), GroupIs O grp P L set → party.message_of grp request ⦃ res =>
    match revealOf P.T P.b (bytes request.val), res with
    | some (_, _, _, ctx, M), .Ok (c, m) => bytes c.val = ctx ∧ bytes m.val = M
    | none, .Err k => k = .Malformed
    | _, _ => False ⦄) ∧
  (∀ (X : nilas.Ext) (grp : list.Group) (x : party.Opened) (r : Nilas.Run Bytes P.b) (o : Nilas.Opened) (j : Usize)
    (op : Slice U8), Runs X O → GroupIs O grp P L set → HoldsOpened O set P L x r → r.opened = some o →
    @party.Opened.accepts X x grp j op ⦃ b => b = true ↔ j.val < P.T ∧ op.val.length = 48 ∧
      o.ds[j.val]? = some (ans O set P.b (.share r.h o.S[j.val]! (fixed 48 op.val))).1 ⦄) ∧
  (∀ (X : nilas.Ext) (grp : list.Group) (x : party.Signer) (r : Nilas.Run Bytes P.b) (o : Nilas.Opened)
    (bd : party.Bound) (e : Nilas.Nonce P.b) (β : Nilas.Binding P.b) (j : Usize) (op : Slice U8), Runs X O →
    GroupIs O grp P L set → HoldsSigner O set P L x r → r.opened = some o →
    HoldsBound O set P bd o.kid x.share.place.val e → e.bound = some β →
    @party.Bound.accepts X bd grp x j op ⦃ b => b = true ↔ j.val < P.T ∧ op.val.length = 48 ∧
      β.ds[j.val]? = some (ans O set P.b (.nonce o.kid o.S[j.val]! (fixed 48 op.val))).1 ⦄) ∧
  (∀ st : party.Statement, party.Statement.impl.bytes st ⦃ s => s.val = st.bytes.val ⦄) ∧
  ∀ (grp : list.Group) (request : Slice U8), GroupIs O grp P L set → request.val.length + 256 ≤ Usize.max →
    party.signers_of grp request ⦃ res => match termsOf (bytes request.val) with
    | some (_, e) => if request.val.length < e + P.T then res = .Err .Malformed
        else ∃ S, res = .Ok S ∧ S.val = (request.val.drop e).take P.T
    | none => res = .Err .Malformed ⦄

end Refine.Nilas
