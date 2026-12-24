import Refine.Nilas.Statement.Bodies
import Refine.Nilas.Statement.Calls
import Nilas.Statement.Correct
/-!
# Correctness on the translated calls

These claims carry the main parts of `Nilas.Correct` to the crate. `Outputs` says that whatever the parties send, a certificate
that the coordinator gives passes the crate's test, and a signature that it gives passes the crate's verifier. `HonestSigns`
says that honest parties pass each step from the list to the responses of a first session, and that the responses give a
signature if the noise is small. `LaterSigns` says the same of a session from any later state, where a party may refuse on its
budget. In each session the nonces are made after Finish, and no other step of a signer falls between its Commit and its
Answer. How often the noise is small is not carried.

Combine hashes and expands through the crate mldsa, so the claims take outside calls whose `H`, ExpandA and Verify at ML-DSA-65
are the real ones (`Real65`), as the crate's own bodies are. The hash G under its labels is any function.
-/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust nilas nilas.coordinator Classical

/-- `H`, ExpandA and Verify at ML-DSA-65 are FIPS 204's, and ExpandA ends on the seed of the matrix. -/
def Real65 (O : Oracles) : Prop := RealH O ∧ RealA O ∧ ExpandsA O ∧ ∀ pk M' σ, O.verify 0 pk M' σ = true ↔
  Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk M' σ = some true
/-- A context and a message that fit a request. -/
def Fit (ctx M : Slice U8) : Prop := ctx.val.length + M.val.length + 2 ^ 14 ≤ Usize.max

section
variable [nilas.Ext] (grp : list.Group)
/-- On some replies, Reveal under `k` and Answer under `k'` give the session `a` on the message. -/
def Asks (k k' : Key) (ctx M : Slice U8) (a : Asked) : Prop := Fit ctx M ∧ ∃ commitments salt e request openings request',
  Key.reveal k grp commitments salt ctx M = ok (.Ok (e, request)) ∧ Session.answer e grp k' openings = ok (.Ok (a, request'))
/-- The states of the key `k` after any calls of combine on its sessions, in any order and with any outcome. -/
inductive Later (k : Key) : Key → Prop
  | now : Later k k
  | next {k₁ k₂ k₃ k₄ ctx M a responses out} : Later k k₁ → Later k k₂ → Later k k₃ → Asks grp k₁ k₂ ctx M a →
      Key.combine k₃ grp a responses = ok (out, k₄) → Later k k₄
end

/-- **Outputs verify.** Take any replies on which the coordinator makes a key. A certificate that it gives passes the test, with
the coordinator's signers, key and terms. On each session of the key combine returns, and a signature that it gives passes the
verifier at each time inside the terms. -/
def Outputs : Prop := ∀ (O : Oracles) (X : nilas.Ext) x grp S offers salt τ o request openings k request',
  Runs X O → Real65 O → @list.Group.new X x (arr 32#usize O.domain) = ok (.Ok grp) →
  @Opening.new X grp S offers salt τ = ok (.Ok (o, request)) → @Opening.finish X o grp openings = ok (.Ok (k, request')) →
  ∀ vouches cert, @Key.certificate X k grp vouches = ok (.Ok cert) →
    ∃ key, @certificate.check X grp.list cert.deref = ok (.Ok key) ∧
      key.signers.val = S.val ∧ key.pk.val = k.pk.val ∧ terms key.terms = terms τ ∧
      ∀ k₁ k₂ k₃ ctx M a responses, @Later X grp k k₁ → @Later X grp k k₂ → @Later X grp k k₃ → @Asks X grp k₁ k₂ ctx M a →
        ∃ out k₄, Key.combine k₃ grp a responses = ok (out, k₄) ∧ ∀ σ (now : U64), out = .Ok (some σ) →
          τ.not_before.val ≤ now.val → now.val ≤ τ.not_after.val →
          @certificate.Certified.verify X key now ctx M σ.deref = ok true

/-- **Where a sampler of the standard does not end.** If ExpandA passes its bound on the seed, Finish gives no key: it blames
as the model does, or else refuses with nobody to blame. If 256 bytes of `H(c~)` do not fill the challenge, combine gives no
signature, and its test of the lengths, its ledger and its blame are the model's. -/
def Unended : Prop := ∀ (O : Oracles) set P L grp, GroupIs O grp P L set →
  (∀ (X : nilas.Ext) x o openings, Runs X O → ¬ ExpandsA O → HoldsOpening O set P L x o →
    @Opening.finish X x grp openings ⦃ res => match lengthsOf o.S (replies openings) 48 with
    | .error f => Refuses res f
    | .ok () => match Nilas.Opening.finish P (ans O set P.b) L o ((replies openings).map (fix 48)) with
      | .ok _ => Refuses res (Nilas.unblamed .malformed)
      | .error f => Refuses res f ⦄) ∧
  ∀ x k y a zs, ¬ FullBall a.ct → HoldsKey O set P L x k → HoldsAsked O P y a → y.kid = x.kid →
    Key.combine x grp y zs ⦃ out => match lengthsOf k.S (replies zs) (160 * grp.row.z_bits.val) with
    | .error f => Refuses out.1 f ∧ HoldsKey O set P L out.2
        (Nilas.KeyState.combine P (aOf O) (boundsOf grp.row) k a ((replies zs).map (responseOf grp.row.z_bits.val))).1
    | .ok () => let z := (replies zs).map (responseOf grp.row.z_bits.val)
      HoldsKey O set P L out.2 (Nilas.KeyState.combine P (aOf O) (boundsOf grp.row) k a z).1 ∧
      if ¬ ∀ j, k.ledger j + ShortLived.charge a.c j ≤ P.B * 2 ^ 32 then Refuses out.1 (Nilas.unblamed .budget) else
      match Nilas.firstBad k.S z fun j v => Nilas.Plausible (boundsOf grp.row) a.c v (Nilas.gap (aOf O).2
        (ShortLived.dec ((a.opened[j]?).getD 0)) (Nilas.turn a.g j) a.c ((k.shares[j]?).getD 0) v) with
      | some p => Refuses out.1 (Nilas.blame p .response)
      | none => out.1 = .Ok none ⦄

/-! ## An honest run -/
/-- The call returns `Ok` with a value that meets `k`. -/
def One {α ε : Type} (r : Result (core.result.Result α ε)) (k : α → Prop) : Prop := ∃ v, r = ok (.Ok v) ∧ k v
/-- The call of each party of `S` returns `Ok`, and the values meet `k`. -/
def All {α : Type} (S : Slice U8) (r : U8 → Result (core.result.Result α Abort)) (k : (U8 → α) → Prop) : Prop :=
  ∃ v, (∀ i ∈ S.val, r i = ok (.Ok (v i))) ∧ k v
/-- The same for calls that change the party's state. -/
def AllMove {α σ : Type} (S : Slice U8) (r : U8 → Result (core.result.Result α Abort × σ)) (k : (U8 → α) → (U8 → σ) → Prop) :
    Prop := ∃ v s, (∀ i ∈ S.val, r i = ok (.Ok (v i), s i)) ∧ k v s
/-- The replies in the order of `S`, as the coordinator takes them. -/
def sent (S : Slice U8) (v : U8 → alloc.vec.Vec U8) : Slice (alloc.vec.Vec U8) :=
  .from (S.val.map v) (by rw [List.length_map]; exact S.property)
/-- The inputs of a session: the parties' fresh bytes, the coordinator's salt, the context and the message. -/
structure Round where (fresh : U8 → Std.Array U8 64#usize) (salt' : Std.Array U8 32#usize) (ctx M : Slice U8)
/-- The inputs of a run: for each party its identity and fresh bytes, and the coordinator's signer set, salt and terms. -/
structure Inputs extends Round where
  (id : U8 → certificate.Identity) (seed lasting : U8 → Std.Array U8 64#usize) (rnd : U8 → Std.Array U8 32#usize)
  (S : Slice U8) (salt : Std.Array U8 32#usize) (τ : certificate.Terms)

/-- The session has small noise in the sense of `Nilas.SessionSigns`, for the shares `s` and the nonces `y`. Each response fits the
`bits` of the wire, and 256 bytes of `H(c~)` fill the challenge. -/
def Quiet {b : ℕ} (A : Mat) (r : Fin 128 → ZMod 512) (S : List ℕ) (q : Nilas.Asked b) (s y : ℕ → Common.Pair) (bits : ℕ) : Prop :=
  let W := ShortLived.dec (Nilas.turned q.g q.opened); let zs := Nilas.responses q.g r q.c S s y
  let E := Nilas.noise A q.c q.g r S s y W
  size (centred E) < 261888 ∧ size (centred (modq (zs.sum + Nilas.unit q.kappa))) < 524288 - 196 ∧
  weight (Nilas.hintsFor (W + rot q.kappa.val (ShortLived.column A) - E) q.w1) ≤ 55 ∧
  (∀ z ∈ zs, size z < 2 ^ (bits - 1)) ∧ FullBall q.ct

section
variable (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) [nilas.Ext] (grp : list.Group)
/-- The coordinator's key `k` holds the key `km` that the shares `s` give, and each signer `w i` holds a run of this key with its share. -/
def Ready (S : Slice U8) (k : Key) (km : Nilas.KeyState) (w : U8 → party.Signer) (s : ℕ → Common.Pair) : Prop :=
  HoldsKey O set P L k km ∧ km.S = nats S.val ∧
  km.t = Nilas.turned (ans O set P.b (.turn km.kid)) (km.S.map fun i => image (aOf O).2 (s i)) ∧
  ∀ i ∈ S.val, ∃ r, HoldsSigner O set P L (w i) r ∧ Nilas.Holds (ans O set P.b) km i.val (s i.val) r
/-- The charge of the challenge `c` fits the budget beside the ledger `l` and `n` other Reveals with no answer. -/
def Room (l : Fin 128 → ℕ) (n : ℕ) (c : Fin 256 → ℤ) : Prop :=
  ∀ ζ, l ζ + ShortLived.worst * n + ShortLived.charge c ζ ≤ P.B * 2 ^ 32
/-- A session, where each call takes the bytes that the calls before it returned. All steps pass up to the request of Answer,
and the challenge is the one that the drawn nonces give. Each party answers exactly if its ledger has room, and else refuses on
the budget. The signers are then ready again. The session ends in `last`, which is given the challenge, whether all parties
answered, whether the session is quiet, and whether combine under a state of the key gives a signature on their answers that the
verifier takes under `key` at each time inside its terms. -/
def Signing (S : Slice U8) (k : Key) (km : Nilas.KeyState) (w : U8 → party.Signer) (s : ℕ → Common.Pair) (v : Round)
    (key : certificate.Certified) (last : (c : Fin 256 → ℤ) → (answered quiet : Prop) → (signs : Key → Prop) → Prop) : Prop :=
  AllMove S (fun i => party.Signer.commit (w i) grp (v.fresh i)) fun c w₁ =>
  One (Key.reveal k grp (sent S fun i => (c i).2) v.salt' v.ctx v.M) fun e =>
  AllMove S (fun i => party.Signer.reveal (w₁ i) grp (c i).1 e.2.deref v.ctx v.M) fun b w₂ =>
  One (Session.answer e.1 grp k (sent S fun i => (b i).2)) fun a =>
  let nonce (i : ℕ) := let j := unbyte (.ofNat 256 i)
    nonceDraw O grp.row (bytes (v.fresh j).val) (bytes (w j).share.secret.hedge.val) km.kid (w j).share.made.val
  let A := (aOf O).2
  let mu := take 64 (O.h (take 64 (O.h (PK.of (aOf O) km.t).encode) ++ Nilas.formatted (bytes v.ctx.val) (bytes v.M.val)))
  let ds := km.S.map fun i => (ans O set P.b (.nonce km.kid i (nonce i).2)).1
  ∃ q, HoldsAsked O P a.1 q ∧ q.g = ans O set P.b (.spin km.kid mu (fixed 32 v.salt'.val) ds) ∧
    q.opened = km.S.map (fun i => ShortLived.enc P.b (image A (nonce i).1)) ∧ (let W := ShortLived.dec (Nilas.turned q.g q.opened)
      q.kappa = ShortLived.pick P.R A W ∧ q.w1 = ShortLived.steered P.R A W) ∧ q.ct = take 48 (O.h (mu ++ w1Encode q.w1)) ∧
  ∃ (z : U8 → core.result.Result (alloc.vec.Vec U8) Abort) (w₃ : U8 → party.Signer),
    (∀ i ∈ S.val, party.Signer.answer (w₂ i) grp (b i).1 a.2.deref = ok (z i, w₃ i) ∧
      if Room P (sums (w i).ledger) ((w i).revealed.val - (w i).answered.val) q.c then ∃ x, z i = .Ok x else z i = .Err .Budget) ∧
    Ready O set P L S k km w₃ s ∧
    last q.c (∀ i ∈ S.val, ∃ x, z i = .Ok x)
      (Quiet A (ans O set P.b (.turn km.kid)) km.S q s (fun i => (nonce i).1) grp.row.z_bits.val)
      fun k' => ∃ x σ k'', (∀ i ∈ S.val, z i = .Ok (x i)) ∧ Key.combine k' grp a.1 (sent S x) = ok (.Ok (some σ), k'') ∧
        ∀ now : U64, key.terms.not_before.val ≤ now.val → now.val ≤ key.terms.not_after.val →
          certificate.Certified.verify key now v.ctx v.M σ.deref = ok true

/-- The run in the group `grp`, from the offers to the end of a first session. Two steps rest on a condition, which `given` joins
to the rest of the run. Each identity must give a signature on its statement, since Sign may pass its bound. The key is then the
one that the drawn shares give, the signers are ready with empty counts and ledgers, and all of them answer. And the session must
be quiet. Then combine gives a signature that the verifier takes. -/
def Played (u : Inputs) (given : Prop → Prop → Prop) : Prop :=
  All u.S (fun i => party.Offer.new grp i (u.seed i) (u.lasting i)) fun offer =>
  One (Opening.new grp u.S (sent u.S fun i => (offer i).2) u.salt u.τ) fun o =>
  All u.S (fun i => party.Offer.open (offer i).1 grp o.2.deref u.τ) fun opened =>
  One (Opening.finish o.1 grp (sent u.S fun i => (opened i).2)) fun k =>
  All u.S (fun i => party.Opened.finish (opened i).1 grp k.2.deref) fun done =>
  given (∀ i ∈ u.S.val, (O.sign (setNo (u.id i).set) (bytes (u.id i).secret.val)
    (Nilas.formatted Nilas.vouchContext (bytes (done i).2.bytes.val)) (fixed 32 (u.rnd i).val)).isSome) <|
  All u.S (fun i => party.Statement.vouch (done i).2 grp (u.id i) (u.rnd i)) fun vouch =>
  One (Key.certificate k.1 grp (sent u.S vouch)) fun cert => One (certificate.check grp.list cert.deref) fun key =>
  let P := paramsOf grp.row grp.list.t.val (pure 0) (pure 0)
  let share (i : ℕ) := let j := unbyte (.ofNat 256 i)
    shareDraw O grp.row (bytes (u.seed j).val) (bytes (u.lasting j).val) (fixed 64 grp.list.hash.val) i
  ∃ set L km, GroupIs O grp P L set ∧ Ready O set P L u.S k.1 km (fun i => (done i).1) (fun i => (share i).1) ∧ km.ledger = 0 ∧
    bytes key.pk.val = (PK.of (aOf O) km.t).encode ∧ terms key.terms = terms u.τ ∧
    (∀ i ∈ u.S.val, let w := (done i).1; w.share.made.val = 0 ∧ w.revealed.val = 0 ∧ sums w.ledger = 0 ∧
      fixed 64 w.share.secret.hedge.val = (share i.val).2.2) ∧
    Signing O set P L grp u.S k.1 km (fun i => (done i).1) (fun i => (share i).1) u.toRound key
      fun _ answered quiet signs => answered ∧ given quiet (signs k.1)
end

/-- Verify takes each signature that the identity gives. -/
def Sound (O : Oracles) (id : certificate.Identity) : Prop := ∀ m rnd, ∀ σ ∈ O.sign (setNo id.set) (bytes id.secret.val) m rnd,
  σ.length = sigLen (setNo id.set) ∧ O.verify (setNo id.set) (bytes id.public.val) m σ = true
/-- The inputs are honest for the list `x`, which holds no key twice: `T` rising places, terms that fit, a short context, and sound identities that the list
holds. -/
def Honest (O : Oracles) (x : Bytes) (u : Inputs) : Prop := let L := (listOf x).1
  ListGood x ∧ u.S.val.length = L.t ∧ Rising L.n (nats u.S.val) ∧ (terms u.τ).Fit L ∧ u.ctx.val.length ≤ 255 ∧ Fit u.ctx u.M ∧
  ∀ i ∈ u.S.val, setNo (u.id i).set = (listOf x).2 ∧ L.key i.val = some (bytes (u.id i).public.val) ∧ Sound O (u.id i)
/-- **An honest run signs.** For each threshold and on all seeds, honest parties and the coordinator pass each step of key
generation and of a first session, once the identities have signed. If the session is quiet, combine gives a signature that the
verifier takes. -/
def HonestSigns : Prop := ∀ (O : Oracles) (X : nilas.Ext) (x : Slice U8) (u : Inputs), Runs X O → Real65 O →
  Honest O (bytes x.val) u → One (@list.Group.new X x (arr 32#usize O.domain)) fun grp => @Played O X grp u (· → ·)
/-- **A later session signs.** Take signers that are ready and under the cap on nonces and on Reveals, in any state of their
counts and ledgers. The session passes as `Signing` says. If all parties answer and the session is quiet, combine gives a signature
that the verifier takes, under each state of the key whose ledger has room. -/
def LaterSigns : Prop := ∀ (O : Oracles) set P L (X : nilas.Ext) grp S k km w s (v : Round) (key : certificate.Certified),
  Runs X O → Real65 O → GroupIs O grp P L set → Ready O set P L S k km w s →
  (∀ i ∈ S.val, (w i).share.made.val < P.cap ∧ (w i).revealed.val < P.cap) → v.ctx.val.length ≤ 255 → Fit v.ctx v.M →
  bytes key.pk.val = (PK.of (aOf O) km.t).encode →
  @Signing O set P L X grp S k km w s v key fun c answered quiet signs => answered → quiet →
    ∀ k' l, HoldsKey O set P L k' { km with ledger := l } → Room P l 0 c → signs k'
/-- **The crate's own bodies meet these premises**, where ExpandA ends on the seed, and the identities that it makes are sound. -/
def RealSigns : Prop := ∀ O, IsReal O → (ExpandsA O → Real65 O) ∧ ∀ (X : nilas.Ext) s seed id, Runs X O → s ≠ .MlDsa44 →
  @certificate.Identity.from_seed X s seed = ok (some id) → id.set = s ∧ Sound O id
/-- The shares that the parties draw give a key vector whose high part is not 0, under the turns of each key id. -/
def Keyed (O : Oracles) (grp : list.Group) (u : Inputs) : Prop := ∀ set kid, high (Nilas.turned (ans O set grp.row.w_bits.val (.turn kid))
  (u.S.val.map fun j => image (aOf O).2
    (shareDraw O grp.row (bytes (u.seed j).val) (bytes (u.lasting j).val) (fixed 64 grp.list.hash.val) j.val).1)) ≠ 0
/-- **Such a run exists**, with the real `H`, ExpandA and Verify at ML-DSA-65, under a key that is not 0. Both conditions hold, and it gives
a signature. The hash G, and so the shares and nonces, and the identity keys of ML-DSA-87 are chosen for this run: one party draws a
published secret key and the nonce `-X^0`, and the other draws zeros. -/
def SignsLive : Prop := ∃ (O : Oracles) (X : nilas.Ext) (x : Slice U8) (u : Inputs), Runs X O ∧ Real65 O ∧
  Honest O (bytes x.val) u ∧ One (@list.Group.new X x (arr 32#usize O.domain)) fun grp => @Played O X grp u (· ∧ ·) ∧ Keyed O grp u
end Refine.Nilas
