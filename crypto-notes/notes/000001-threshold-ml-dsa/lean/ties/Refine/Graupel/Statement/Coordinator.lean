import Refine.Graupel.Statement.Party
/-! # The coordinator of the crate, and the reading of stored keys

The security game leaves the coordinator to the adversary, so this file says what an honest one computes: it lists,
sums and rounds what the signers send. Each claim takes any replies. It reads the public part of a Setting alone. -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset

abbrev Replies := Slice (alloc.vec.Vec U8)
/-- One reply has come from each signer, in rising order, and signer j sent f j. -/
def Sent (x : Replies) (S : Finset Party) (f : Party → Option Bytes) : Prop :=
  x.val.map (fun y => some (bytes y.val)) = S.sort.map f
/-- One reply of this length has come from each signer. -/
def Sized (x : Replies) (S : Finset Party) (length : ℕ) : Prop := x.length = #S ∧ ∀ y ∈ x.val, y.length = length
/-- The call into the stock verifier returns, and V names its result: from the key, μ, c~, z and w₁. -/
def Stock (X : Ext) (V : Bytes → Bytes → Seed → Vec 5 ℤ → Vec 6 (ZMod 16) → Option Bytes) : Prop :=
  ∀ key μ c z w (z' : Vec 5 Fq) w₁, IntsAre z.val (centred z') → IntsAre w.val (fun i => ((w₁ i).val : ℤ)) →
    X.ext_signature key μ c z w ⦃ y => y.map (bytes ·.val) = V (bytes key.val) (bytes μ.val) (fixed 48 c.val) (centred z') w₁ ⦄

/-! ## What an honest coordinator computes -/
section
variable (O : (z : Oracle) → z.Ans) (t : Task)
/-- The commitments to w, and the sums of the hidden shares. -/
def collected (y : Party → ByAttempt (Digest × Rounded)) : Bodies := fun a =>
  (∑ j ∈ t.signers, (y j a).elim 0 (·.2), fun j => if j ∈ t.signers then (y j a).map (·.1) else none)
/-- The openers, each under the key that the gate values of all other signers give. -/
def unmasked (view : Digest) (y : Party → ByAttempt Opener × ByParty Key) : Attempt → ByParty Opener := fun a j =>
  let κ := (entries fun i => if i ∈ t.signers then (y i).2 j else none).foldl _root_.Graupel.xor 0
  if j ∈ t.signers then ((y j).1 a).map fun m => _root_.Graupel.xor m (O (.gate view j κ a)) else none
/-- The rounded w of attempt a. -/
def openedW (rid : Digest) (bodies : Bodies) (o : Attempt → ByParty Opener) (a : Attempt) : Rounded :=
  (bodies a).1 - ∑ j ∈ t.signers, (O (.wCommit rid a j ((o a j).getD 0))).2
/-- The place, among the 16 best offsets, of the first good challenge. -/
def chosen (A : Mat) (μ : Bytes) (w : Rounded) : Option (Fin 16) :=
  firstGood fun j => sampleInBall (O (.H (take 48 (O (.H (rankedPoints A μ w j))))))
/-- The sum of the shares of v, without the guard bits. -/
def returned (y : Party → ByAttempt ValueShare) (a : Attempt) : Fin P4 :=
  .ofNat _ (((∑ j ∈ t.signers, (y j a).getD 0).val + 128) / 256)
/-- The string of party j, as the sum of the shares of the lock shows it. -/
def readString (j : Party) (lock : LockShare) : Key :=
  let bits := if #t.signers ≤ 8 then 4 else if #t.signers ≤ 32 then 3 else 2
  let own := (255 + bits) / bits
  fix 32 (pack (2 ^ bits) ((List.range own).map fun n =>
    ((lock (.ofNat _ (own * #{i ∈ t.signers | i < j} + n))).val + 2 ^ (10 - bits)) % 2 ^ 11 / 2 ^ (11 - bits)))
/-- Offset k of the nonce. -/
def shift (k : Fin 8192) : Vec 5 ℤ := fun i =>
  if i.val = k.val % 256 then (if k.val % 512 < 256 then 1 else -1) else if i.val = 256 + k.val / 512 then 1 else 0
/-- z: the sum of the shares less the masks that the lock opens, without the guard bits, plus the offset. -/
def response (rid : Digest) (a : Attempt) (k : Fin 8192) (y : Party → LockShare × ResponseShare) : Vec 5 Fq := fun i =>
  let z := ∑ j ∈ t.signers, ((y j).2 - O (.zMask rid a j (readString t j (∑ i ∈ t.signers, (y i).1))))
  (((z i).val + 128) / 256 : ℕ) + shift k i
end

namespace Setting
variable (C : Setting)
/-- The pick at place j for the rounded w. -/
def HoldsPick (x : pick.Pick) (μ : Bytes) (w : Rounded) (j : Fin 16) : Prop :=
  let k := bestOffset C.p.table.A w j
  x.offset.val = k.val ∧ IntsAre x.w1.val (fun i => ((roundedHigh (offsetPoint C.p.table.A w k) i).val : ℤ)) ∧
  bytes x.c_tilde.val = take 48 (C.O (.H (rankedPoints C.p.table.A μ w j))) ∧
  IntsAre x.c.val (sampleInBall (C.O (.H (bytes x.c_tilde.val))))
def Started (x : coordinator.Started) (t : Task) : Prop :=
  C.HoldsTask x.task t ∧ dig x.task.id = C.F.hash (.task C.p.handle t) ∧ C.HoldsKey x.key
/-- A batch at the coordinator, with the attempts that no session has taken. -/
def Collected (x : coordinator.Batch) (t : Task) (bodies : Bodies) (unused : Finset Attempt) : Prop :=
  C.HoldsTask x.task t ∧ C.HoldsKey x.key ∧ C.HoldsOffsets x.offsets ∧ Shaped t bodies ∧
  bytes x.reply.val = bodiesBytes t bodies ∧ (∀ a ∈ unused, t.Has a) ∧
  x.unused.val = (List.range (7 * (t.extra + 1))).map fun a => decide (.ofNat 56 a ∈ unused)
/-- The attempts of a session that have a pick, each with its rounded w and the place of its pick. -/
abbrev Picks := ByAttempt (Rounded × Fin 16)
def Picked (x : coordinator.Picked) (t : Task) (bodies : Bodies) (unused : Finset Attempt) (live : Picks) : Prop :=
  C.Collected x.batch t bodies unused ∧ x.id = x.batch.id ∧
  List.Forall₂ (fun y (v : Attempt × Rounded × Fin 16) => y.number.val = v.1.val ∧
    C.HoldsPick y.pick (bytes x.mu.val) v.2.1 v.2.2) x.live.val (entries fun a => (live a).map (a, ·))

/-- **Preprocessing.** -/
def Prepares : Prop :=
  (∀ g blocks (signers : Slice U8), C.HoldsGroup g → signers.length + 65 ≤ Usize.max →
    @coordinator.start C.X g blocks signers ⦃ out => match out with
      | .Ok (st, m) => ∃ t, C.Started st t ∧ (∀ j ∈ t.signers, j.val < C.p.N) ∧ blocks.val = t.extra + 1 ∧
          bytes signers.val = numbers t.signers ∧ bytes m.val = taskBytes C.p.handle t
      | .Err k => k = .BadTask ∧ ∀ t : Task, blocks.val = t.extra + 1 → bytes signers.val = numbers t.signers →
          ¬ (C.p.T ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < C.p.N) ⦄) ∧
  (∀ st t x, C.Started st t → coordinator.Started.list_commitments st x ⦃ out =>
    (¬ Sized x t.signers 64 → out = .Err .Malformed) ∧ ∀ L : ByParty Digest, On (· ∈ t.signers) L →
      Sent x t.signers (fun j => (L j).map List.ofFn) → ∃ st' m, out = .Ok (st', m) ∧ st'.started = st ∧
        bytes m.val = row (entries L) ∧ st'.commitments = m ⦄) ∧
  (∀ (st : coordinator.CommitmentsListed) t L x, C.Started st.started t → On (· ∈ t.signers) L →
    bytes st.commitments.val = row (entries L) → @coordinator.CommitmentsListed.list_openers C.X st x ⦃ out =>
    (¬ Sized x t.signers 48 → out = .Err .Malformed) ∧ ∀ o, On (· ∈ t.signers) o →
      Sent x t.signers (fun j => (o j).map List.ofFn) →
      if ∀ j, ∀ v ∈ o j, L j = some (C.O (.coinCommit (dig st.started.task.id) j v)).1 then
        ∃ m, out = .Ok (⟨st.started⟩, m) ∧ bytes m.val = row (entries o) else out = .Err .BadOpening ⦄) ∧
  ∀ (st : coordinator.OpenersListed) t x, C.Started st.started t → coordinator.OpenersListed.collect st x ⦃ out =>
    (¬ Sized x t.signers (64 + 7 * (t.extra + 1) * (64 + 2688)) → out = .Err .Malformed) ∧
    ∀ (rid : Party → Digest) y, (∀ j, On t.Has (y j)) → Sent x t.signers (fun j => reply 0 (.commitments (rid j) (y j))) →
      if ∀ i ∈ t.signers, ∀ j ∈ t.signers, rid i = rid j then
        ∃ b m, out = .Ok (b, m) ∧ (∀ j ∈ t.signers, dig b.id = rid j) ∧ b.reply = m ∧
          C.Collected b t (collected t y) {a | t.Has a}
      else out = .Err .Disagreement ⦄

/-- A request for the attempts l and the message M' takes unused attempts, or names why it cannot. -/
def Asks (b : coordinator.Batch) (t : Task) (bodies : Bodies) (unused : Finset Attempt) (l : Slice U8) (msg : Bytes) :
    core.result.Result (coordinator.Requested × alloc.vec.Vec U8) Abort → Prop
  | .Ok (st, m) => ∃ I, bytes l.val = attemptBytes I ∧ I.Nonempty ∧ I ⊆ unused ∧
      C.Collected st.batch t bodies (unused \ I) ∧ st.batch.id = b.id ∧ st.attempts.val = l.val ∧
      bytes m.val = requestBytes (dig b.id) I ∧
      bytes st.mu.val = take 64 (C.O (.H (take 64 (C.O (.H C.p.table.pk.encode)) ++ msg)))
  | .Err k => if ∃ I, bytes l.val = attemptBytes I ∧ I.Nonempty ∧ (∀ a ∈ I, t.Has a) ∧ ¬ I ⊆ unused then k = .AttemptUsed
      else k = .Malformed ∧ ∀ I, bytes l.val = attemptBytes I → I.Nonempty → ¬ I ⊆ unused
/-- **Signing.** -/
def Signs (V : Bytes → Bytes → Seed → Vec 5 ℤ → Vec 6 (ZMod 16) → Option Bytes) : Prop :=
  (∀ b t bodies unused, C.Collected b t bodies unused →
    coordinator.Batch.impl.unused b ⦃ l => bytes l.val = attemptBytes unused ⦄) ∧
  (∀ b t bodies unused (l x : Slice U8), C.Collected b t bodies unused → x.length + 64 ≤ Usize.max →
    @coordinator.Batch.request_formatted C.X b l x ⦃ C.Asks b t bodies unused l (bytes x.val) ⦄) ∧
  (∀ b t bodies unused (l context message : Slice U8), C.Collected b t bodies unused → message.length + 321 ≤ Usize.max →
    @coordinator.Batch.request C.X b l context message ⦃ out => if context.length ≤ 255 then
      C.Asks b t bodies unused l (formatted (bytes context.val) (bytes message.val)) out else out = .Err .Malformed ⦄) ∧
  (∀ R b t bodies unused (l report : Slice U8), Reports C.X R → C.Collected b t bodies unused → report.length ≤ 2 ^ 24 →
    @coordinator.Batch.request_key_file C.X b l report ⦃ C.Asks b t bodies unused l (255 :: List.ofFn (R (bytes report.val))) ⦄) ∧
  (∀ b t bodies unused (l context : Slice U8), C.Collected b t bodies unused → coordinator.Batch.refusal b l context ⦃ out =>
    out = if 255 < context.length ∨ ¬ ∃ I, bytes l.val = attemptBytes I ∧ I.Nonempty ∧ ∀ a ∈ I, t.Has a then some .Malformed
      else if ∃ I, bytes l.val = attemptBytes I ∧ I ⊆ unused then none else some .AttemptUsed ⦄) ∧
  ((∀ st, coordinator.Requested.abandon st ⦃ b => b = st.batch ⦄) ∧ (∀ st, coordinator.Picked.abandon st ⦃ b => b = st.batch ⦄) ∧
    ∀ st, coordinator.Returned.abandon st ⦃ b => b = st.picked.batch ⦄) ∧
  (∀ (st : coordinator.Requested) t bodies unused I x, C.Collected st.batch t bodies unused → I.Nonempty →
    (∀ a ∈ I, t.Has a) → bytes st.attempts.val = attemptBytes I →
    let rid := dig st.batch.id; let view := C.F.hash (.request (C.F.hash (.bodies rid bodies)) I (bytes st.mu.val))
    @coordinator.Requested.list_openers C.X st x ⦃ out =>
    (¬ Sized x t.signers (48 * #I + 32 * (#t.signers - 1)) → out = .Err .Malformed) ∧
    ∀ y : Party → ByAttempt Opener × ByParty Key, (∀ j, On (· ∈ I) (y j).1 ∧ On (· ∈ t.signers.erase j) (y j).2) →
      Sent x t.signers (fun j => reply 0 (.openers view (y j).1 (y j).2)) → let o := unmasked C.O t view y
      if ∀ a j, ∀ v ∈ o a j, (bodies a).2 j = some (C.O (.wCommit rid a j v)).1 then
        ∃ st' m, out = .Ok (st', m) ∧ bytes m.val = byParty o ∧ st'.batch = st.batch ∧ st'.mu = st.mu ∧
          C.Picked st' t bodies unused fun a => if a ∈ I then let w := openedW C.O t rid bodies o a
            (chosen C.O C.p.table.A (bytes st.mu.val) w).map (w, ·) else none
      else out = .Err .BadOpening ⦄) ∧
  (∀ st t bodies unused live x, C.Picked st t bodies unused live → coordinator.Picked.return_v st x ⦃ out =>
    let Fits (y : Party → ByAttempt ValueShare) := (∀ j, On (fun a => (live a).isSome) (y j)) ∧
      Sent x t.signers fun j => reply 0 (.valueShares (y j))
    ((∀ y, ¬ Fits y) → out = .Err .Malformed) ∧ ∀ y, Fits y →
      ∃ m, out = .Ok (⟨st⟩, m) ∧ bytes m.val = valuesBytes fun a => (live a).map fun _ => returned t y a ⦄) ∧
  (∀ (st : coordinator.Returned) t bodies unused live x, C.Picked st.picked t bodies unused live →
    @coordinator.Returned.responses C.X st x ⦃ out =>
    let Fits (y : Party → ByAttempt (LockShare × ResponseShare)) := (∀ j, On (fun a => (live a).isSome) (y j)) ∧
      Sent x t.signers fun j => reply #t.signers (.responseShares (y j))
    ((∀ y, ¬ Fits y) → out = .Err .Malformed) ∧ ∀ y, Fits y →
      ∃ l, out = .Ok l ∧ l.val.map (ints ·.val) = entries fun a => (live a).map fun (w, j) => List.ofFn
        (centred (response C.O t (dig st.picked.id) a (bestOffset C.p.table.A w j) fun i => (y i a).getD 0)) ⦄) ∧
  ∀ (st : coordinator.Returned) t bodies unused live x, Stock C.X V → C.Picked st.picked t bodies unused live →
    @coordinator.Returned.finish C.X st x ⦃ out =>
    let Fits (y : Party → ByAttempt (LockShare × ResponseShare)) := (∀ j, On (fun a => (live a).isSome) (y j)) ∧
      Sent x t.signers fun j => reply #t.signers (.responseShares (y j))
    ((∀ y, ¬ Fits y) → out = .Err .Malformed) ∧ ∀ y, Fits y →
      ∃ l, out = .Ok (st.picked.batch, l) ∧ l.val.map (bytes ·.val) = entries fun a => (live a).bind fun (w, j) =>
        let k := bestOffset C.p.table.A w j
        V C.p.table.pk.encode (bytes st.picked.mu.val)
          (fix 48 (take 48 (C.O (.H (rankedPoints C.p.table.A (bytes st.picked.mu.val) w j)))))
          (centred (response C.O t (dig st.picked.id) a k fun i => (y i a).getD 0))
          (roundedHigh (offsetPoint C.p.table.A w k)) ⦄
end Setting

/-- Each call of the coordinator computes what an honest coordinator does. -/
def Coordinators : Prop := ∀ C : Setting, C.Prepares ∧ ∀ V, C.Signs V

/-! ## Stored keys -/
/-- The sizes that a group key may name. -/
def Sizes (g : key.GroupKey) : Prop := 2 ≤ g.threshold.val ∧ g.threshold.val ≤ g.parties.val ∧ g.parties.val ≤ 128
/-- The fields of a share are in range. -/
def ShareOk (k : key.KeyShare) : Prop :=
  Sizes k.group ∧ 1 ≤ k.party.val ∧ k.party.val ≤ k.group.parties.val ∧ (∃ x, Limbs 15360 k.share.val.val x) ∧
  k.pair_keys.val.val.length = 32 * k.group.parties.val
def shareBytes (k : key.KeyShare) : Bytes :=
  groupBytes k.group ++ [byte k.party] ++ pack (2 ^ 28) (nats k.share.val.val) ++ bytes k.pair_keys.val.val ++
    bytes k.coin_key.val.val ++ le 8 k.order.val ++ bytes k.committee.val ++ bytes k.origin.val ++ [if k.mark then 1 else 0]
/-- All bytes are zero. -/
def AllZero (x : List U8) : Prop := ∀ b ∈ x, b.val = 0
/-- Neither the committee's hash, nor the coin key, nor the key of a pair with another party is zero. A value that is zero in part passes. -/
def Unerased (k : key.KeyShare) : Prop := ¬ AllZero k.committee.val ∧ ¬ AllZero k.coin_key.val.val ∧
  ∀ j < k.group.parties.val, j + 1 ≠ k.party.val → ¬ AllZero ((k.pair_keys.val.val.drop (32 * j)).take 32)
/-- Keys are written field by field, and reading accepts exactly the bytes of a key in range, and of a share in range that is Unerased. -/
def Keys : Prop :=
  (∀ g, key.GroupKey.encode g ⦃ y => bytes y.val = groupBytes g ⦄) ∧
  (∀ x : Slice U8, key.GroupKey.decode x ⦃ out => match out with
    | .Ok g => Sizes g ∧ groupBytes g = bytes x.val
    | .Err k => k = .Malformed ∧ ∀ g, Sizes g → groupBytes g ≠ bytes x.val ⦄) ∧
  (∀ k, ShareOk k → key.KeyShare.encode k ⦃ y => bytes y.val.val = shareBytes k ⦄) ∧
  (∀ k, key.KeyShare.report k ⦃ y => bytes y.val = reportBytes k ⦄ ∧ key.KeyShare.set_mark k ⦃ y => y = { k with mark := true } ⦄ ∧
    key.KeyShare.marked k ⦃ y => y = k.mark ⦄) ∧
  (∀ g i s p c o h h', key.KeyShare.new g i s p c o h h' ⦃ k => k = ⟨g, i, s, p, c, o, h, h', false⟩ ⦄) ∧
  (∀ x : Slice U8, key.KeyShare.decode x ⦃ out => match out with
    | .Ok k => ShareOk k ∧ Unerased k ∧ shareBytes k = bytes x.val
    | .Err e => e = .Malformed ∧ ∀ k, ShareOk k → Unerased k → shareBytes k ≠ bytes x.val ⦄) ∧
  ∀ x : Slice U8, key.zero x ⦃ r => r.val = if AllZero x.val then 1 else 0 ⦄
end Refine.Graupel
