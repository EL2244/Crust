import Refine.Nilas.Statement.Party
import Nilas.Statement.Coordinator
/-!
# The crate nilas refines Nilas's coordinator: the claims

The coordinator's steps take one reply of each signer. As the crate's `lengths` does, a count of replies other than
the signer set's is the coordinator's own fault, and a reply of the wrong length blames the first party that sent one;
Open's offers then blame the first whose body has a value not below `q`. The typed model steps then run on the decoded
replies. The signature that combine assembles, and the key that finish expands, come from mldsa's own hashes, so those
claims have premises on these hashes. Finish takes a seed of the matrix on which the real ExpandA ends. Combine takes oracles whose `H` and ExpandA are the real
ones, and a challenge that 256 bytes of `H` fill.
-/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Result Common Rust nilas Classical

variable (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes)

/-! ## Faults and replies -/

/-- The Rust fault is the model's. -/
def FaultIs (f : coordinator.Fault) (g : Nilas.Fault) : Prop :=
  f.party.map (·.val) = g.party ∧ abortOf f.why = some g.why
/-- The model's fault as a Rust result: the Rust result is a refusal with that fault. -/
def Refuses {β : Type} (res : core.result.Result β coordinator.Fault) (g : Nilas.Fault) : Prop :=
  ∃ f, res = .Err f ∧ FaultIs f g
/-- The replies tested as the crate's lengths does: their count, then each one's length. -/
def lengthsOf (S : List ℕ) (xs : List Bytes) (len : ℕ) : Except Nilas.Fault Unit :=
  if xs.length ≠ S.length then .error (Nilas.unblamed .malformed)
  else match Nilas.firstBad S xs (fun _ x => x.length = len) with
    | some p => .error (Nilas.blame p .malformed)
    | none => .ok ()
/-- The replies as bytes. -/
def replies (v : Slice (alloc.vec.Vec U8)) : List Bytes := v.val.map fun x => bytes x.val
/-- An offer: a digest and a body at 23 bits. -/
def offerOf (x : Bytes) : Dig × Vec 6 Fq := (fix 64 x, fun i => (field 23 (x.drop 64) i : Fq))
/-- A nonce's commitment: a digest and a padded value at `b` bits. -/
def commitmentOf (b : ℕ) (x : Bytes) : Dig × Pad b := (fix 64 x, fun i => (field b (x.drop 64) i : ZMod (2 ^ b)))
/-- A response at `b` bits, each value less `2^(b - 1)`. -/
def responseOf (b : ℕ) (x : Bytes) : Vec 5 ℤ := fun i => centre b (field b x i)
/-- The bounds of the public test of a response that a row gives. -/
def boundsOf (w : params.Row) : Nilas.Bounds :=
  ⟨w.z_sup.val, w.z_poly.val, w.e_sup.val, w.e_norm.val, w.v0.val, w.vs.val, 147 * 128⟩
/-- A certificate on bytes: `T`, the signer set, the key, the terms and the vouches. -/
def certificateBytes (c : Nilas.Certificate Bytes) : Bytes :=
  Nilas.le 1 c.S.length ++ byteList c.S ++ (PK.mk c.rho c.A c.t1).encode ++ c.terms.bytes ++ c.vouches.flatten
/-- A signature on bytes, by FIPS 204's sigEncode of ML-DSA-65. -/
def signatureBytes (s : Sig) : Bytes :=
  Fips204.sigEncode Fips204.ml65 s.ct (Vector.ofFn fun i : Fin 5 => Vector.ofFn fun k => (s.z (finProdFinEquiv (i, k))).valMinAbs)
    (Vector.ofFn fun i : Fin 6 => Vector.ofFn fun k => s.h (finProdFinEquiv (i, k)))

/-! ## Real hashes -/

/-- `H` is SHAKE256. -/
def RealH : Prop := ∀ x i, O.h x i = Fips204.real.H x i.val
/-- ExpandA is FIPS 204's, wherever it ends within mldsa's bounds. -/
def RealA : Prop := ∀ (ρ : Rho) (Â : Vector (Vector Fips204.Rq 5) 6),
  Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn ρ) = some Â →
    ∀ r c k, O.mat ρ r c k = (Fips204.intt Â[r][c])[k]
/-- ExpandA of FIPS 204, within mldsa's bounds, succeeds on the seed of the oracles' matrix. -/
def ExpandsA : Prop := (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn (aOf O).1)).isSome
/-- The first 256 bytes of `H(c~)` fill the challenge, so that SampleInBall of the standard reads no further. -/
def FullBall (ct : Bytes) : Prop := (Fips204.sampleInBall Fips204.ml65 Fips204.real ⟨256, 0, 0, 0⟩ ct).isSome

/-! ## Rust states as model states -/

/-- Digests one after the other, as the Rust holds them. -/
def DigestsAre (x : List U8) (ds : List Dig) : Prop := x.length = 64 * ds.length ∧ digestsOf ds.length (bytes x) = ds
/-- The origin of a key holds the hash of the committee and the seed of the matrix. -/
def HoldsOrigin (x : coordinator.Origin) : Prop :=
  fixed 64 x.list.val = ans O set P.b (.list L) ∧ fixed 32 x.rho.val = (aOf O).1
/-- The Rust key generation that waits for openings holds the model's; its signer set is one of the committee. -/
def HoldsOpening (x : coordinator.Opening) (o : Nilas.Opening) : Prop :=
  o.S.length = P.T ∧ _root_.Nilas.Rising L o.S ∧ o.ds.length = o.S.length ∧ o.bodies.length = o.S.length ∧
  nats x.signers.val = o.S ∧ terms x.terms = o.terms ∧ o.terms.free.length ≤ 255 ∧ fixed 64 x.kid.val = o.kid ∧ DigestsAre x.digests.val o.ds ∧
  x.bodies.val.length = o.bodies.length ∧ (∀ j < o.bodies.length, Within q 6 (x.bodies.val[j]!).val ∧
    modQ 6 (x.bodies.val[j]!).val = o.bodies[j]!) ∧ HoldsOrigin O set P L x.origin
/-- The Rust key holds the model's key state: its public shares, its encoded and expanded key, and its ledger. -/
def HoldsKey (x : coordinator.Key) (k : Nilas.KeyState) : Prop :=
  k.S.length = P.T ∧ _root_.Nilas.Rising L k.S ∧ k.shares.length = k.S.length ∧ nats x.signers.val = k.S ∧
  terms x.terms = k.terms ∧ k.terms.free.length ≤ 255 ∧ fixed 64 x.kid.val = k.kid ∧
  x.shares.val.length = k.shares.length ∧ (∀ j < k.shares.length, Within q 6 (x.shares.val[j]!).val ∧
    modQ 6 (x.shares.val[j]!).val = k.shares[j]!) ∧ k.t = k.shares.sum ∧
  bytes x.pk.val = (PK.of (aOf O) k.t).encode ∧ Refine.Mldsa.IsPublic x.expanded (bytes x.pk.val) ∧
  sums x.ledger = k.ledger ∧ (∀ j, k.ledger j ≤ P.B * 2 ^ 32) ∧ HoldsOrigin O set P L x.origin
/-- The Rust session that waits for openings holds the model's, with one entry for each of the `T` signers. -/
def HoldsSession (x : coordinator.Session) (s : Nilas.Session P.b) : Prop :=
  s.ds.length = P.T ∧ s.bodies.length = P.T ∧ List.ofFn (fixed 64 x.mu.val) = s.mu ∧ DigestsAre x.digests.val s.ds ∧ x.bodies.val.length = s.bodies.length ∧
  (∀ j < s.bodies.length, Within (2 ^ P.b) 6 (x.bodies.val[j]!).val ∧ modB P.b 6 (x.bodies.val[j]!).val = s.bodies[j]!) ∧
  x.spins.val.length = s.ds.length ∧ (∀ j < s.ds.length, (x.spins.val[j]!).val < 512 ∧
    ((x.spins.val[j]!).val : ZMod 512) = Nilas.turn s.g j) ∧ Within (2 ^ P.b) 6 x.sum.val ∧ modB P.b 6 x.sum.val = s.sum
/-- The Rust session that waits for responses holds the model's, whose challenge is SampleInBall of `H(c~)`. -/
def HoldsAsked (x : coordinator.Asked) (a : Nilas.Asked P.b) : Prop :=
  a.opened.length = P.T ∧ x.spins.val.length = P.T ∧ a.c = sampleInBall (O.h a.ct) ∧
  x.opened.val.length = a.opened.length ∧ (∀ j < a.opened.length, Within (2 ^ P.b) 6 (x.opened.val[j]!).val ∧
    modB P.b 6 (x.opened.val[j]!).val = a.opened[j]!) ∧
  (∀ j < x.spins.val.length, (x.spins.val[j]!).val < 512 ∧ ((x.spins.val[j]!).val : ZMod 512) = Nilas.turn a.g j) ∧
  x.challenge.kappa.val = a.kappa.val ∧ Within 16 6 x.challenge.w1.val ∧
  (fun i : Fin (6 * 256) => (nat x.challenge.w1.val i : ZMod 16)) = a.w1 ∧ bytes x.challenge.c_tilde.val = a.ct ∧
  Within q 1 [x.challenge.c] ∧ ∀ k, (coeffs x.challenge.c k : ℤ) = a.c k % q

/-! ## The claims -/

/-- **Opening.new.** The signer set and the terms are tested first, then the offers' count and lengths, then their
values below `q`; the request is the model's. -/
def CoordinatorOpens : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (S : Slice U8) (offers : Slice (alloc.vec.Vec U8)) (salt : Std.Array U8 32#usize)
    (τ : certificate.Terms), Runs X O → GroupIs O grp P L set →
    @coordinator.Opening.new X grp S offers salt τ ⦃ res =>
      let Sn := nats S.val; let xs := replies offers
      if ¬ (Sn.length = P.T ∧ _root_.Nilas.Rising L Sn) then Refuses res (Nilas.unblamed .signerSet)
      else if ¬ (terms τ).Fit L then Refuses res (Nilas.unblamed .terms)
      else match lengthsOf Sn xs (64 + 4416) with
      | .error f => Refuses res f
      | .ok () => match Nilas.firstBad Sn xs (fun _ x => ∀ i < 1536, field 23 (x.drop 64) i < q) with
        | some p => Refuses res (Nilas.blame p .malformed)
        | none => match Nilas.Opening.new P (ans O set P.b) L Sn (xs.map offerOf) (fixed 32 salt.val) (terms τ) with
          | .ok (o, S', ds, salt', sum) => ∃ x req, res = .Ok (x, req) ∧ HoldsOpening O set P L x o ∧
              bytes req.val = (terms τ).bytes ++ byteList S' ++ joined ds ++ List.ofFn salt' ++ bodyBytes sum
          | .error f => Refuses res f ⦄

/-- **Opening.finish.** The openings are tested in order; the key and its public shares are the model's. -/
def CoordinatorFinishes : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (x : coordinator.Opening) (o : Nilas.Opening) (ops : Slice (alloc.vec.Vec U8)),
    Runs X O → ExpandsA O → GroupIs O grp P L set → HoldsOpening O set P L x o →
    @coordinator.Opening.finish X x grp ops ⦃ res => match lengthsOf o.S (replies ops) 48 with
    | .error f => Refuses res f
    | .ok () => match Nilas.Opening.finish P (ans O set P.b) L o ((replies ops).map (fix 48)) with
      | .ok (k, ops') => ∃ y req, res = .Ok (y, req) ∧ HoldsKey O set P L y k ∧ bytes req.val = (ops'.map List.ofFn).flatten
      | .error f => Refuses res f ⦄

/-- **Key.certificate.** Each vouch is tested under its party's listed key; the certificate is the model's, on bytes. -/
def CoordinatorCertifies : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (x : coordinator.Key) (k : Nilas.KeyState) (vs : Slice (alloc.vec.Vec U8)),
    Runs X O → GroupIs O grp P L set → HoldsKey O set P L x k →
    @coordinator.Key.certificate X x grp vs ⦃ res =>
      match lengthsOf k.S (replies vs) (if set = 65 then 3309 else 4627) with
      | .error f => Refuses res f
      | .ok () => match Nilas.KeyState.certificate P (ans O set P.b) (aOf O) L
          (fun key m σ => O.verify set key m σ = true) k (replies vs) with
        | .ok c => ∃ out, res = .Ok out ∧ bytes out.val = certificateBytes c
        | .error f => Refuses res f ⦄

/-- **Key.reveal.** The commitments' count and lengths, then the context, are tested; the request is the model's. -/
def CoordinatorReveals : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (x : coordinator.Key) (k : Nilas.KeyState) (cms : Slice (alloc.vec.Vec U8))
    (salt : Std.Array U8 32#usize) (ctx M : Slice U8), Runs X O → GroupIs O grp P L set → HoldsKey O set P L x k →
    ctx.val.length + M.val.length + 2 ^ 14 ≤ Usize.max →
    @coordinator.Key.reveal X x grp cms salt ctx M ⦃ res => match lengthsOf k.S (replies cms) (64 + 192 * P.b) with
    | .error f => Refuses res f
    | .ok () => match Nilas.KeyState.reveal P (ans O set P.b) (aOf O) k ((replies cms).map (commitmentOf P.b))
        (fixed 32 salt.val) (bytes ctx.val) (bytes M.val) with
      | .ok (s, salt', ds, sum) => ∃ y req, res = .Ok (y, req) ∧ HoldsSession P y s ∧ y.kid = x.kid ∧
          bytes req.val = List.ofFn salt' ++ joined ds ++ padBytes sum ++ Nilas.le 1 ctx.val.length ++ bytes ctx.val ++ bytes M.val
      | .error f => Refuses res f ⦄

/-- **Session.answer.** The openings are tested in order; the challenge and the opened commitments are the model's. -/
def CoordinatorAnswers : Prop :=
  ∀ (X : nilas.Ext) (grp : list.Group) (x : coordinator.Key) (k : Nilas.KeyState) (y : coordinator.Session)
    (s : Nilas.Session P.b) (ops : Slice (alloc.vec.Vec U8)), Runs X O → GroupIs O grp P L set → HoldsKey O set P L x k →
    HoldsSession P y s → y.kid = x.kid → @coordinator.Session.answer X y grp x ops ⦃ res => match lengthsOf k.S (replies ops) 48 with
    | .error f => Refuses res f
    | .ok () => match Nilas.Session.answer P (ans O set P.b) (aOf O) k s ((replies ops).map (fix 48)) with
      | .ok (a, ops') => ∃ z req, res = .Ok (z, req) ∧ HoldsAsked O P z a ∧ z.kid = x.kid ∧
          bytes req.val = (ops'.map List.ofFn).flatten
      | .error f => Refuses res f ⦄

/-- **Key.combine.** The responses' count and lengths are tested, and the signature, the blame or the failed session with nobody
to blame is the model's. The ledger is the model's also after a wrong length, so one reply of each signer spends the challenge if it
fits the ledger, and else a blame for a wrong length charges nothing. -/
def CoordinatorCombines : Prop :=
  ∀ (grp : list.Group) (x : coordinator.Key) (k : Nilas.KeyState) (y : coordinator.Asked)
    (a : Nilas.Asked P.b) (zs : Slice (alloc.vec.Vec U8)), RealH O → RealA O → FullBall a.ct →
    GroupIs O grp P L set → HoldsKey O set P L x k → HoldsAsked O P y a → y.kid = x.kid →
    coordinator.Key.combine x grp y zs ⦃ out => match lengthsOf k.S (replies zs) (160 * grp.row.z_bits.val) with
    | .error f => Refuses out.1 f ∧ HoldsKey O set P L out.2
        (Nilas.KeyState.combine P (aOf O) (boundsOf grp.row) k a ((replies zs).map (responseOf grp.row.z_bits.val))).1
    | .ok () =>
      let r := Nilas.KeyState.combine P (aOf O) (boundsOf grp.row) k a ((replies zs).map (responseOf grp.row.z_bits.val))
      HoldsKey O set P L out.2 r.1 ∧ match r.2, out.1 with
      | .ok (some σ), .Ok (some v) => bytes v.val = signatureBytes σ
      | .ok none, .Ok none => True
      | .error f, .Err f' => FaultIs f' f
      | _, _ => False ⦄

/-- **Queries.** Whether the key is spent, whether a session has room beside open ones, whether the signers' ledgers take
a challenge of this key beside at most `cap` open sessions, and the public key. -/
def CoordinatorQueries : Prop :=
  (∀ (grp : list.Group) (x : coordinator.Key) (k : Nilas.KeyState), GroupIs O grp P L set →
    HoldsKey O set P L x k → coordinator.Key.spent x grp ⦃ b => b = true ↔ k.Spent P ⦄) ∧
  (∀ (grp : list.Group) (x : coordinator.Key) (k : Nilas.KeyState) (o : U32), GroupIs O grp P L set →
    HoldsKey O set P L x k → coordinator.Key.room_beside x grp o ⦃ b => b = true ↔ k.RoomBeside P o.val ⦄) ∧
  (∀ (grp : list.Group) (x : coordinator.Key) (k : Nilas.KeyState) (y : coordinator.Asked) (a : Nilas.Asked P.b) (o : U32),
    GroupIs O grp P L set → HoldsKey O set P L x k → HoldsAsked O P y a →
    coordinator.Key.fits x grp y o ⦃ b => b = true ↔ y.kid = x.kid ∧ o.val ≤ P.cap ∧
      ∀ j, k.ledger j + ShortLived.worst * o.val + ShortLived.charge a.c j ≤ P.B * 2 ^ 32 ⦄) ∧
  ∀ (x : coordinator.Key) (k : Nilas.KeyState), HoldsKey O set P L x k →
    coordinator.Key.public_key x ⦃ pk => bytes pk.val = (PK.of (aOf O) k.t).encode ⦄

/-- **The public test of a response**, and the gap that it reads. The words of `c` are a challenge `s` mod `q`. The test
needs the sizes that decoded responses and gaps have, and a challenge of at most 49 signs. -/
def Blames : Prop :=
  (∀ (m : mldsa.ring.Matrix) (A : Mat) (w t : WordsK) (g : U16) (c : Words) (s : Fin 256 → ℤ) (z : IntsL), IsMat m A →
    Within q 6 w.val → Within q 6 t.val → g.val < 512 → Within q 1 [c] → (∀ k, (coeffs c k : Fq) = s k) →
    Small q 5 z.val → blame.gap m w g c t z ⦃ e =>
      intVec 6 e.val = Nilas.gap A (modQ 6 w.val) (g.val : ZMod 512) s (modQ 6 t.val) (intVec 5 z.val) ⦄) ∧
  ∀ (w : params.Row) (c : Words) (z : IntsL) (e : IntsK), ∑ k, (signs c k).natAbs ≤ 49 → Small (2 ^ 23) 5 z.val →
    Small (2 ^ 22) 6 e.val → blame.plausible w c z e ⦃ b =>
      b = true ↔ Nilas.Plausible (boundsOf w) (signs c) (intVec 5 z.val) (intVec 6 e.val) ⦄

/-- **Tests on arrival.** One opening of a share or of a nonce, one vouch or one response passes exactly if its place is
one of the `T`, its length fits and the model's test of that place passes. A session of another key passes nothing. -/
def Arrivals : Prop := ∀ (X : nilas.Ext) (grp : list.Group) (j : Usize) (v : Slice U8), Runs X O → GroupIs O grp P L set →
  (∀ x o, HoldsOpening O set P L x o → @coordinator.Opening.accepts X x grp j v ⦃ b => b = true ↔ j.val < P.T ∧ v.val.length = 48 ∧
    o.ds[j.val]? = some (ans O set P.b (.share (ans O set P.b (.list L)) o.S[j.val]! (fixed 48 v.val))).1 ⦄) ∧
  ∀ x k, HoldsKey O set P L x k →
    (∀ y s, HoldsSession P y s → @coordinator.Session.accepts X y grp x j v ⦃ b => b = true ↔ y.kid = x.kid ∧ j.val < P.T ∧
      v.val.length = 48 ∧ s.ds[j.val]? = some (ans O set P.b (.nonce k.kid k.S[j.val]! (fixed 48 v.val))).1 ⦄) ∧
    @coordinator.Key.accepts_vouch X x grp j v ⦃ b => b = true ↔ j.val < P.T ∧
      v.val.length = (if set = 65 then 3309 else 4627) ∧ O.verify set (L.keys.getD (k.S[j.val]! - 1) [])
        (Nilas.formatted Nilas.vouchContext (Nilas.Vouch.bytes ⟨ans O set P.b (.list L), k.S, PK.of (aOf O) k.t, k.terms⟩))
        (bytes v.val) = true ⦄ ∧
    ∀ y a, HoldsAsked O P y a → coordinator.Key.accepts_response x grp y j v ⦃ b => b = true ↔ y.kid = x.kid ∧ j.val < P.T ∧
      v.val.length = 160 * grp.row.z_bits.val ∧ let z := responseOf grp.row.z_bits.val (bytes v.val)
      Nilas.Plausible (boundsOf grp.row) a.c z (Nilas.gap (aOf O).2 (ShortLived.dec ((a.opened[j.val]?).getD 0))
        (Nilas.turn a.g j.val) a.c ((k.shares[j.val]?).getD 0) z) ⦄

/-- **Names.** The calls `kid` of an opened share, a signer, and the coordinator's opening and key give the model's key id. The id leaves the sum out, so signers that got different sums can hold one id and different keys. The games on the code name runs by number and never call `kid`. -/
def Names : Prop :=
  (∀ x r o, HoldsOpened O set P L x r → r.opened = some o → party.Opened.kid x ⦃ k => fixed 64 k.val = o.kid ⦄) ∧
  (∀ x r o, HoldsSigner O set P L x r → r.opened = some o → party.Signer.kid x ⦃ k => fixed 64 k.val = o.kid ⦄) ∧
  (∀ x o, HoldsOpening O set P L x o → coordinator.Opening.impl.kid x ⦃ k => fixed 64 k.val = o.kid ⦄) ∧
  ∀ x y, HoldsKey O set P L x y → coordinator.Key.impl.kid x ⦃ k => fixed 64 k.val = y.kid ⦄

/-- **A foreign key.** Answer and combine refuse a session of another key, with nobody to blame, and such a session does not fit. -/
def ForeignKeys : Prop :=
  (∀ (X : nilas.Ext) (grp : list.Group) (x : coordinator.Key) (y : coordinator.Session) (ops : Slice (alloc.vec.Vec U8)),
    y.kid ≠ x.kid → @coordinator.Session.answer X y grp x ops ⦃ res => res = .Err ⟨none, .List⟩ ⦄) ∧
  ∀ (grp : list.Group) (x : coordinator.Key) (y : coordinator.Asked), y.kid ≠ x.kid →
    (∀ zs, coordinator.Key.combine x grp y zs ⦃ out => out = (.Err ⟨none, .List⟩, x) ⦄) ∧
    ∀ o, coordinator.Key.fits x grp y o ⦃ b => b = false ⦄

/-- The group has another hash of the list, or another seed of the matrix, than the origin. -/
def Other (grp : list.Group) (x : coordinator.Origin) : Prop := grp.list.hash ≠ x.list ∨ grp.basis.rho ≠ x.rho
/-- **Another group.** Each step refuses a group with another hash or seed than that of its key, with nobody to blame, and keeps the
key. There the tests on arrival pass nothing, the key counts as spent, and no session has room. Two lists with one hash are outside. -/
def OtherGroups : Prop := ∀ (X : nilas.Ext) (grp : list.Group),
  (∀ x : coordinator.Opening, Other grp x.origin →
    (∀ ops, @coordinator.Opening.finish X x grp ops ⦃ res => res = .Err ⟨none, .List⟩ ⦄) ∧
    ∀ j v, @coordinator.Opening.accepts X x grp j v ⦃ b => b = false ⦄) ∧
  ∀ x : coordinator.Key, Other grp x.origin →
    (∀ vs, @coordinator.Key.certificate X x grp vs ⦃ res => res = .Err ⟨none, .List⟩ ⦄) ∧
    (∀ cms salt ctx M, @coordinator.Key.reveal X x grp cms salt ctx M ⦃ res => res = .Err ⟨none, .List⟩ ⦄) ∧
    (∀ y ops, @coordinator.Session.answer X y grp x ops ⦃ res => res = .Err ⟨none, .List⟩ ⦄) ∧
    (∀ y zs, coordinator.Key.combine x grp y zs ⦃ out => out = (.Err ⟨none, .List⟩, x) ⦄) ∧
    (∀ j v, @coordinator.Key.accepts_vouch X x grp j v ⦃ b => b = false ⦄) ∧
    (∀ y j v, @coordinator.Session.accepts X y grp x j v ⦃ b => b = false ⦄) ∧
    (∀ y j v, coordinator.Key.accepts_response x grp y j v ⦃ b => b = false ⦄) ∧
    coordinator.Key.spent x grp ⦃ b => b = true ⦄ ∧ (∀ o, coordinator.Key.room_beside x grp o ⦃ b => b = false ⦄) ∧
    ∀ y o, coordinator.Key.fits x grp y o ⦃ b => b = false ⦄

end Refine.Nilas
end
