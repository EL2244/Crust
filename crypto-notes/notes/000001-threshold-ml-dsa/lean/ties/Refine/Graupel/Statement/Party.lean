import Refine.Graupel.Statement.Engine
/-! # A party of the crate takes the model's steps

A Rust state holds one run of the model, and from B4 on one batch. Each claim takes any state under its relation and
any incoming bytes. On bytes that encode a message of the model, the call gives the reply and the state of Graupel.step,
or the abort that names the failed test. On all other bytes it gives the abort for malformed input. -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

/-- The public values of a key in a row. -/
def groupBytes (g : key.GroupKey) : Bytes :=
  bytes g.handle.val ++ [byte g.threshold, byte g.parties] ++ bytes g.public_key.val ++ bytes g.table.val
/-- The report on a share, which a key file signs: the order, the committee's hash, the key and the handle it came from. -/
def reportBytes (k : key.KeyShare) : Bytes :=
  le 8 k.order.val ++ bytes k.committee.val ++ groupBytes k.group ++ bytes k.origin.val
/-- The hash of reports returns R. -/
def Reports (X : Ext) (R : Bytes → Digest) : Prop :=
  ∀ x : Slice U8, x.length ≤ 2 ^ 24 → X.hash_report x ⦃ d => dig d = R (bytes x.val) ⦄

/-- The hashes, the engine, the loaded table and the party's secrets. R is the hash of reports, and file the key file's M'
that the party may sign, empty if its share is not marked. -/
structure Setting where
  {E : Evaluator} {Eng Blk Att : Type}
  (X : Ext) (σ : Reading) (O : (z : Oracle) → z.Ans) (F : Primitives E)
  (oracles : Oracles X σ O) (hashes : Hashes X F.hash) (prfs : Prfs X F.prf)
  (p : Secrets) (sizes : 2 ≤ p.T ∧ p.T ≤ p.N ∧ p.N ≤ 128 ∧ p.id.val < p.N)
  (matrix : p.table.A = O (.expandA p.table.ρ))
  (I : engine.Engine Eng Blk Att) (table : table.Table Eng) (law : Law I table.engine E σ F.hash p.table)
  (R : Bytes → Digest) (reports : Reports X R) (file : Bytes)
  (ring : IsRing table.ring) (signing : HoldsCiphertext table.signing_row (p.table.bodiesOk.2.1, p.table.halvesOk.2.1))


namespace Setting
variable (C : Setting)
/-- One step of the model, with the string s where it draws. -/
def step (s : State C.E) (r : ℕ) (x : Input) (string : Seed := 0) : Output × State C.E :=
  value (answers C.O C.F C.p.keys) string (_root_.Graupel.step s r x)

/-! ## Rust values as values of the model -/
/-- The group key holds the party's public values, and the handle is its hash. -/
def HoldsGroup (g : key.GroupKey) : Prop :=
  g.threshold.val = C.p.T ∧ g.parties.val = C.p.N ∧ bytes g.public_key.val = C.p.table.pk.encode ∧
  ∀ x : Slice U8, bytes x.val = groupBytes g → C.X.hash_key_id x ⦃ d => dig d = C.p.handle ⦄
def HoldsShare (k : key.KeyShare) : Prop :=
  C.HoldsGroup k.group ∧ Names k.party C.p.id ∧
  Limbs 15360 k.share.val.val (coefficient C.p.share) ∧
  k.pair_keys.val.val.length = 32 * C.p.N ∧
  (∀ j : Party, j.val < C.p.N → j ≠ C.p.id → Are ((k.pair_keys.val.val.drop (32 * j)).take 32) (C.p.keys j)) ∧
  Are k.coin_key.val.val (C.p.keys C.p.id) ∧
  C.file = if k.mark then 255 :: List.ofFn (C.R (reportBytes k)) else []
def HoldsKey (k : fips.PublicKey) : Prop :=
  bytes k.bytes.val = C.p.table.pk.encode ∧ IsMat k.a C.p.table.A ∧
  bytes k.tr.val = take 64 (C.O (.H C.p.table.pk.encode))
def HoldsTask (x : session.Task) (t : Task) : Prop :=
  x.blocks.val = t.extra + 1 ∧ bytes x.signers.val = numbers t.signers ∧ C.p.T ≤ #t.signers
def HoldsPads (x : pads.Pads) (S : Finset Party) : Prop :=
  bytes x.signers.val = numbers S ∧ x.place.val = #{j ∈ S | j < C.p.id} ∧ x.keys.val.val.length = 32 * #S ∧
  ∀ j ∈ S, j ≠ C.p.id → Are ((x.keys.val.val.drop (32 * #{i ∈ S | i < j})).take 32) (C.p.keys j)
def HoldsSigner (x : party.Signer) (t : Task) (string : Seed) : Prop :=
  C.HoldsTask x.task t ∧ C.p.id ∈ t.signers ∧ x.place.val = #{j ∈ t.signers | j < C.p.id} ∧ Names x.party C.p.id ∧
  C.HoldsKey x.key ∧ dig x.key_id = C.p.handle ∧ x.table = C.table.hash ∧
  Slots x.share.slots.val.val (lagrange t.signers C.p.id • C.p.share) ∧
  (x.share.first ↔ IsLeast (t.signers : Set Party) C.p.id) ∧
  C.HoldsPads x.pads t.signers ∧ Are x.coin_key.val.val (C.p.keys C.p.id) ∧ Are x.fresh.val.val string ∧
  bytes x.key_file.val = C.file
/-- The entry at the place of attempt a holds what the model keeps of it. -/
def HoldsOwn (own : List (party.Own C.Eng C.Blk C.Att)) (string : Seed) (a : Attempt) (k : Kept C.E) : Prop :=
  ∃ o ∈ own[a.val]?, nats o.y.val.val = vals k.y ∧ Are o.opener.val.val k.opener ∧
    C.law.Part o.ciphertexts k.block a.position ∧ k.string = string
/-- Entry 6 c + r holds the rounded coefficients of -a, a and -a, for the entry a of A at row r and column c. -/
def HoldsOffsets (x : pick.Offsets) : Prop :=
  x.entries.val.length = 12 ∧ ∀ (c : Fin 2) (r : Fin 6), ∃ y ∈ x.entries.val[6 * c.val + r.val]?,
    nats y.val = List.ofFn fun n : Fin 768 => let a := C.p.table.A r (c.castLE (by decide)) (.ofNat 256 n)
      (round14 (fun _ => if n.val / 256 = 1 then a else -a) 0).val

def Committed (x : party.CoinCommitted) : Run C.E → Prop
  | .coinCommitted t string tid o c => C.HoldsSigner x.signer t string ∧ dig x.signer.task.id = tid ∧
      dig x.commitment = c ∧ Are x.opener.val.val o
  | _ => False
def Opened (x : party.CoinOpened) : Run C.E → Prop
  | .coinOpened t string tid o L => C.HoldsSigner x.signer t string ∧ dig x.signer.task.id = tid ∧
      On (· ∈ t.signers) L ∧ bytes x.commitments.val = row (entries L) ∧ Are x.opener.val.val o
  | _ => False
def Bound (x : party.NoncesCommitted C.Eng C.Blk C.Att) : Option (Batch C.E) → Prop
  | some (.committed t kept) => ∃ string, C.HoldsSigner x.signer t string ∧ On t.Has kept ∧
      x.own.val.length = 7 * (t.extra + 1) ∧ (∀ a, ∀ v ∈ kept a, C.HoldsOwn x.own.val string a v.1) ∧
      bytes x.commitments.val = row ((entries kept).map (·.2))
  | _ => False
/-- A prepared batch, whose unused attempts are those that the model keeps. -/
def HoldsBatch (x : party.Batch C.Eng C.Blk C.Att) (string : Seed) (t : Task) (view : Digest) (bodies : Bodies)
    (kept : ByAttempt (Kept C.E)) : Prop :=
  C.HoldsSigner x.signer t string ∧ C.HoldsOffsets x.offsets ∧ dig x.view = view ∧ Shaped t bodies ∧
  x.own.val.length = 7 * (t.extra + 1) ∧
  x.used.val = (List.range (7 * (t.extra + 1))).map (fun a => (kept (.ofNat 56 a)).isNone) ∧
  (∀ a, ∀ v ∈ kept a, t.Has a ∧ C.HoldsOwn x.own.val string a v) ∧
  x.«public».val.length = 7 * (t.extra + 1) ∧ ∀ a, t.Has a → ∃ y ∈ x.«public».val[a.val]?, y.number.val = a.val ∧
    bytes y.commitments.val = row (entries (bodies a).2) ∧ nats y.sum.val.val = vals (bodies a).1
/-- The nonce share and the opener of each used attempt are empty, but for the attempts that a session holds. -/
def Cleared (own : List (party.Own C.Eng C.Blk C.Att)) (t : Task) (kept : ByAttempt (Kept C.E)) (busy : Attempt → Prop) : Prop :=
  ∀ a, t.Has a → kept a = none → ¬ busy a → ∃ o ∈ own[a.val]?, o.y.val.val = [] ∧ o.opener.val.val = []
/-- The batch with no word of the share, no pair key, and zero bytes for the coin key and the string. -/
def erased (x : party.Batch C.Eng C.Blk C.Att) : party.Batch C.Eng C.Blk C.Att :=
  { x with signer := { x.signer with
      share := { x.signer.share with slots := ⟨alloc.vec.Vec.new U32⟩ }
      pads := { x.signer.pads with keys := ⟨alloc.vec.Vec.new U8⟩ }
      coin_key := ⟨Std.Array.repeat 32#usize 0#u8⟩
      fresh := ⟨Std.Array.repeat 48#usize 0#u8⟩ } }
/-- A batch outside a session. Its used attempts are cleared, and it is erased exactly when no attempt is left. This speaks
of values and not of memory. -/
def Ready (x : party.Batch C.Eng C.Blk C.Att) : Option (Batch C.E) → Prop
  | some (.ready t view bodies kept) => ∃ string b, C.HoldsBatch b string t view bodies kept ∧
      C.Cleared b.own.val t kept (fun _ => False) ∧ x = if ∀ a, kept a = none then C.erased b else b
  | _ => False
/-- A signing run after W1, with its batch. -/
def Requested (x : party.WOpened C.Eng C.Blk C.Att) : Run C.E → Option (Batch C.E) → Prop
  | .opened t rid view μ bodies taken, some (.ready t' view' bodies' kept) => t' = t ∧ bodies' = bodies ∧
      ∃ string, C.HoldsBatch x.batch string t view' bodies kept ∧ dig x.batch.id = rid ∧ dig x.view = view ∧
      bytes x.mu.val = μ ∧ (support taken).Nonempty ∧ bytes x.attempts.val = attemptBytes (support taken) ∧
      bytes x.openers.val.val = row ((entries taken).map (·.opener)) ∧
      (∀ a, ∀ v ∈ taken a, t.Has a ∧ kept a = none ∧ C.HoldsOwn x.batch.own.val string a v) ∧
      C.Cleared x.batch.own.val t kept fun a => (taken a).isSome
  | _, _ => False
/-- An attempt with its challenge and the encryption of v. -/
def HoldsLive (x : party.Live) (a : Attempt) (k : Kept C.E × Pick) : Prop :=
  let ct := C.E.ctValue C.p.table k.1.block a.position k.2.2
  x.number.val = a.val ∧ Are x.pick.c_tilde.val k.2.1 ∧ IntsAre x.pick.c.val k.2.2 ∧ GoodChallenge k.2.2 ∧
  HoldsCiphertext x.statistic ct ∧ dig x.source = C.F.hash (.ciphertext ct)
/-- A signing run after W2, with its batch. -/
def Told (x : party.StatisticShared C.Eng C.Blk C.Att) : Run C.E → Option (Batch C.E) → Prop
  | .told t rid view live, some (.ready t' view' bodies kept) => t' = t ∧
      ∃ string, C.HoldsBatch x.batch string t view' bodies kept ∧ dig x.batch.id = rid ∧ dig x.view = view ∧
      List.Forall₂ (fun y (v : Attempt × Kept C.E × Pick) => C.HoldsLive y v.1 v.2) x.live.val
        (entries fun a => (live a).map (a, ·)) ∧
      (∀ a, ∀ v ∈ live a, t.Has a ∧ kept a = none ∧ C.HoldsOwn x.batch.own.val string a v.1) ∧
      C.Cleared x.batch.own.val t kept fun a => (live a).isSome
  | _, _ => False

/-! ## The claims -/
variable (s : State C.E) (r : ℕ)

/-- **B1.** The seed is the batch's string. -/
def Starts : Prop := ∀ k (x : Slice U8) (seed : Str 48#usize), C.HoldsShare k → s.run r = .idle →
  (∀ t, bytes x.val = taskBytes C.p.handle t → let y := C.step s r (.start t) (fixed 48 seed.val)
    @party.start C.X _ k C.table x seed ⦃ out => match out with
      | .Ok (st, m) => reply 0 y.1 = some (bytes m.val) ∧ C.Committed st (y.2.run r) ∧ k.group.table = C.table.hash
      | .Err k' => if y.1 = .refused then k' = .BadTask else k' = .WrongTable ∧ k.group.table ≠ C.table.hash ⦄) ∧
  ((∀ t, bytes x.val ≠ taskBytes C.p.handle t) → @party.start C.X _ k C.table x seed ⦃ out => out = .Err .BadTask ⦄)

/-- **B2.** -/
def OpensCoin : Prop := ∀ st (x : Slice U8) t string tid o c, s.run r = .coinCommitted t string tid o c →
  C.Committed st (s.run r) →
  (∀ L, On (· ∈ t.signers) L → bytes x.val = row (entries L) → let y := C.step s r (.coinCommitments L)
    party.CoinCommitted.open_coin st x ⦃ out => match out with
      | .Ok (st', m) => reply 0 y.1 = some (bytes m.val) ∧ C.Opened st' (y.2.run r)
      | .Err k => y.1 = .dropped ∧ k = .OwnEntryChanged ⦄) ∧
  (x.length ≠ 64 * #t.signers → party.CoinCommitted.open_coin st x ⦃ out => out = .Err .Malformed ⦄)

/-- **B3 and B4.** The model drops a batch whose identifier the party has seen. In Rust that test is the caller's. -/
def CommitsNonces : Prop := ∀ st (x : Slice U8) t string tid own L, s.run r = .coinOpened t string tid own L →
  C.Opened st (s.run r) →
  (∀ o, On (· ∈ t.signers) o → bytes x.val = row (entries o) → let y := C.step s r (.coinOpeners o)
    @party.CoinOpened.commit_nonces C.X _ _ _ C.I st C.table x ⦃ out => match out with
      | .Ok (st', m) => if s.batch (dig st'.batch) = none then reply 0 y.1 = some (bytes m.val) ∧
          y.2.run r = .bound (dig st'.batch) ∧ C.Bound st' (y.2.batch (dig st'.batch)) else y.1 = .dropped
      | .Err k => y.1 = .dropped ∧ k = if o C.p.id ≠ some own then .OwnEntryChanged
          else if ∃ j, ∃ v ∈ o j, L j ≠ some (C.O (.coinCommit tid j v)).1 then .BadOpening else .NoiseTooLarge ⦄) ∧
  (x.length ≠ 48 * #t.signers →
    @party.CoinOpened.commit_nonces C.X _ _ _ C.I st C.table x ⦃ out => out = .Err .Malformed ⦄)

/-- **The last reply of preprocessing.** -/
def Finishes : Prop := ∀ st (x : Slice U8) t kept, s.run r = .bound (dig st.batch) →
  s.batch (dig st.batch) = some (.committed t kept) → C.Bound st (s.batch (dig st.batch)) →
  (∀ bodies, Shaped t bodies → bytes x.val = bodiesBytes t bodies → let y := C.step s r (.bodies bodies)
    @party.NoncesCommitted.finish C.X _ _ _ C.I st x ⦃ out => match out with
      | .Ok b => y.1 = .done ∧ b.id = st.batch ∧ C.Ready b (y.2.batch (dig b.id))
      | .Err k => y.1 = .dropped ∧ k = .OwnEntryChanged ⦄) ∧
  (x.length ≠ 7 * (t.extra + 1) * (64 * #t.signers + 2688) →
    @party.NoncesCommitted.finish C.X _ _ _ C.I st x ⦃ out => out = .Err .Malformed ⦄)

/-- **W1.** The caller approves a key, signers and a message M'. An M' that starts with 255 is a key
file's, which a party signs only if it is its own. A refusal gives the batch back as it was. -/
def OpensW : Prop := ∀ b (x : Slice U8) (a : party.Approval) t view bodies kept, s.run r = .idle →
  s.batch (dig b.id) = some (.ready t view bodies kept) → C.Ready b (s.batch (dig b.id)) →
  a.formatted.length + 64 ≤ Usize.max →
  let Fits (S : Finset Party) (I : Finset Attempt) := bytes x.val = requestBytes (dig b.id) I ∧
    dig a.key = C.p.handle ∧ bytes a.signers.val = numbers S ∧
    ((bytes a.formatted.val).head? = some 255 → bytes a.formatted.val = C.file)
  (∀ S I, Fits S I → let y := C.step s r (.sign S (dig b.id) I (bytes a.formatted.val))
    @party.Batch.open_w C.X _ _ _ C.I b x a ⦃ out => match out with
      | .Ok (st, m) => reply 0 y.1 = some (bytes m.val) ∧ st.batch.id = b.id ∧
          C.Requested st (y.2.run r) (y.2.batch (dig b.id))
      | .Err e => y.1 = .refused ∧ e.batch = b ∧ e.abort = if S ≠ t.signers then .NotApproved
          else if I.Nonempty ∧ ∀ a ∈ I, t.Has a then .AttemptUsed else .Malformed ⦄) ∧
  ((∀ S I, ¬ Fits S I) → @party.Batch.open_w C.X _ _ _ C.I b x a ⦃ out =>
    out = .Err ⟨b, if x.val.take 64 ≠ b.id.val then .WrongBatch
      else if dig a.key ≠ C.p.handle ∨ bytes a.signers.val ≠ numbers t.signers then .NotApproved
      else if (bytes a.formatted.val).head? = some 255 ∧ C.file = [] then .NotMarked
      else if (bytes a.formatted.val).head? = some 255 ∧ bytes a.formatted.val ≠ C.file then .NotApproved else .Malformed⟩ ⦄)

/-- **W2.** -/
def SharesStatistic : Prop := ∀ st (x : Slice U8) t rid view μ bodies taken, s.run r = .opened t rid view μ bodies taken →
  C.Requested st (s.run r) (s.batch rid) →
  (∀ o, (∀ a, On (fun j => j ∈ t.signers ∧ (taken a).isSome) (o a)) → bytes x.val = byParty o →
    let y := C.step s r (.openers o)
    @party.WOpened.share_statistic C.X _ _ _ C.I st C.table x ⦃ out => match out with
      | .Ok (st', m) => reply 0 y.1 = some (bytes m.val) ∧ C.Told st' (y.2.run r) (y.2.batch rid)
      | .Err k => y.1 = .dropped ∧
          k = if ∀ a, ∀ v ∈ taken a, o a C.p.id = some v.opener then .BadOpening else .OwnEntryChanged ⦄) ∧
  (x.length ≠ 48 * #(support taken) * #t.signers →
    @party.WOpened.share_statistic C.X _ _ _ C.I st C.table x ⦃ out => out = .Err .Malformed ⦄)

/-- **W3.** The batch comes back with the session's attempts cleared, and erased if no attempt is left. -/
def Responds : Prop := ∀ st (x : Slice U8) t rid view live, s.run r = .told t rid view live →
  C.Told st (s.run r) (s.batch rid) →
  (∀ v, On (fun a => (live a).isSome) v → bytes x.val = valuesBytes v → let y := C.step s r (.values v)
    @party.StatisticShared.respond C.X _ _ _ C.I st C.table x ⦃ out => ∃ b m, out = .Ok (b, m) ∧
      reply #t.signers y.1 = some (bytes m.val) ∧ dig b.id = rid ∧ C.Ready b (y.2.batch rid) ⦄) ∧
  ((∀ v, On (fun a => (live a).isSome) v → bytes x.val ≠ valuesBytes v) →
    @party.StatisticShared.respond C.X _ _ _ C.I st C.table x ⦃ out => out = .Err .Malformed ⦄)

/-- **Giving up a session** returns the batch with the session's attempts used and cleared, and erased if no attempt is left. -/
def Abandons : Prop :=
  (∀ st rid, C.Requested st (s.run r) (s.batch rid) →
    party.WOpened.abandon C.I st ⦃ b => b.id = st.batch.id ∧ C.Ready b (s.batch rid) ⦄) ∧
  ∀ st rid, C.Told st (s.run r) (s.batch rid) →
    party.StatisticShared.abandon C.I st ⦃ b => b.id = st.batch.id ∧ C.Ready b (s.batch rid) ⦄

/-- **Another table** than the key's is refused before anything else is read. -/
def RefusesTable : Prop := ∀ (tb : table.Table C.Eng) (x : Slice U8),
  (∀ st : party.CoinOpened, tb.hash ≠ st.signer.table →
    @party.CoinOpened.commit_nonces C.X _ _ _ C.I st tb x ⦃ out => out = .Err .WrongTable ⦄) ∧
  (∀ st, tb.hash ≠ st.batch.signer.table →
    @party.WOpened.share_statistic C.X _ _ _ C.I st tb x ⦃ out => out = .Err .WrongTable ⦄) ∧
  ∀ st, tb.hash ≠ st.batch.signer.table →
    @party.StatisticShared.respond C.X _ _ _ C.I st tb x ⦃ out => out = .Err .WrongTable ⦄

/-- **What a batch shows to its caller.** -/
def Shows : Prop := ∀ b : party.Batch C.Eng C.Blk C.Att, party.Batch.impl.id C.I b ⦃ d => d = b.id ⦄ ∧
  party.Batch.key C.I b ⦃ d => d = b.signer.key_id ⦄ ∧ party.Batch.signers C.I b ⦃ l => l.val = b.signer.task.signers.val ⦄ ∧
  ∀ t view bodies kept, C.Ready b (some (.ready t view bodies kept)) → party.Batch.spent C.I b ⦃ y => (y ↔ ∀ a, kept a = none) ⦄

/-- **Approvals** name a message under a context, or the report of a marked share. R is the hash of reports. -/
def Approves : Prop :=
  (∀ k (s context message : Slice U8), message.length + 321 ≤ Usize.max → party.Approval.message k s context message ⦃ out =>
    if context.length ≤ 255 then ∃ a, out = .Ok a ∧ a.key = k ∧ a.signers.val = s.val ∧
      bytes a.formatted.val = formatted (bytes context.val) (bytes message.val) else out = .Err .Malformed ⦄) ∧
  (∀ R k (s : Slice U8), Reports C.X R → C.HoldsGroup k.group → @party.Approval.key_file C.X k s ⦃ out =>
    if k.mark then ∃ a, out = .Ok a ∧ dig a.key = C.p.handle ∧ a.signers.val = s.val ∧
      bytes a.formatted.val = 255 :: List.ofFn (R (reportBytes k)) else out = .Err .NotMarked ⦄) ∧
  (∀ a, party.Approval.impl.formatted a ⦃ x => x.val = a.formatted.val ⦄) ∧
  (∀ a, party.Approval.is_key_file a ⦃ b => (b ↔ (bytes a.formatted.val).head? = some 255) ⦄) ∧
  ∀ a k (s : Slice U8), party.Approval.names a k s ⦃ b => (b ↔ a.key = k ∧ a.signers.val = s.val) ⦄
end Setting

/-- Each call of a party refines the model's step. -/
def Parties : Prop := ∀ (C : Setting) (s : State C.E) (r : ℕ), s.secrets = C.p →
  C.Starts s r ∧ C.OpensCoin s r ∧ C.CommitsNonces s r ∧ C.Finishes s r ∧ C.OpensW s r ∧ C.SharesStatistic s r ∧
  C.Responds s r ∧ C.Abandons s r ∧ C.RefusesTable ∧ C.Shows ∧ C.Approves
end Refine.Graupel
