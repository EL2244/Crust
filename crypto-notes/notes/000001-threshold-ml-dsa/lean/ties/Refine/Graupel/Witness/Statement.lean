import Refine.Graupel.Statement
import Refine.Graupel.Statement.Game
import Refine.Graupel.Statement.Hash
import Refine.Graupel.Statement.Matches
import Refine.GraupelFhe.Statement.Engine
/-! # The premises of the claims can be met, and the claims can fail

Reaches says that an honest party runs through a whole batch, so each relation on its states holds somewhere, and Spends
that it reaches a batch with no attempt left. Deploys
says that the game on the crate's calls can be played on the crate's own hashes and engine. Controls says that the
claims fail without a premise, and for a party that skips a test. Joins and DeploysCorrect say for which circuits a
deployment exists, Serves that a machine of the game runs, Winnable that the game can be won, and Duty that
the caller's test on a seen identifier is needed. -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Finset

/-- Each answer of H gives a good challenge. -/
def Setting.Lucky (C : Setting) : Prop := ∀ x, GoodChallenge (sampleInBall (C.O (.H x)))
/-- On some messages, the party's calls return a reply in a row, from the start of a batch on the task t to the end of a
session. If each challenge is good, the session goes on with an attempt. -/
def Setting.Reaches (C : Setting) (k : key.KeyShare) (t : Task) (seed : Str 48#usize) : Prop :=
  ∃ x₁ st₁ m₁, bytes x₁.val = taskBytes C.p.handle t ∧ @party.start C.X _ k C.table x₁ seed = .ok (.Ok (st₁, m₁)) ∧
  ∃ x₂ st₂ m₂, party.CoinCommitted.open_coin st₁ x₂ = .ok (.Ok (st₂, m₂)) ∧
  ∃ x₃ st₃ m₃, @party.CoinOpened.commit_nonces C.X _ _ _ C.I st₂ C.table x₃ = .ok (.Ok (st₃, m₃)) ∧
  ∃ x₄ b₄, @party.NoncesCommitted.finish C.X _ _ _ C.I st₃ x₄ = .ok (.Ok b₄) ∧
  ∃ x₅ a st₅ m₅, @party.Batch.open_w C.X _ _ _ C.I b₄ x₅ a = .ok (.Ok (st₅, m₅)) ∧
  ∃ x₆ st₆ m₆, @party.WOpened.share_statistic C.X _ _ _ C.I st₅ C.table x₆ = .ok (.Ok (st₆, m₆)) ∧
    (C.Lucky → st₆.live.val ≠ []) ∧
  ∃ x₇ b₇ m₇, @party.StatisticShared.respond C.X _ _ _ C.I st₆ C.table x₇ = .ok (.Ok (b₇, m₇))
/-- The share and the table are those of the setting, the party accepts the task, and each block passes the test on
noise. -/
def Setting.Fit (C : Setting) (k : key.KeyShare) (t : Task) : Prop :=
  C.HoldsShare k ∧ k.group.table = C.table.hash ∧ C.p.id ∈ t.signers ∧ C.p.T ≤ #t.signers ∧
  (∀ j ∈ t.signers, j.val < C.p.N) ∧ ∀ α, C.E.passes (C.E.eval C.p.table α)

/-- Each such party runs through a batch. Such parties exist, on the crate's own hashes, and on a table of good
challenges. -/
def Reaches : Prop := (∀ (C : Setting) k t seed, C.Fit k t → C.Reaches k t seed) ∧
  (∃ (C : Setting) (k : _) (t : _), C.Fit k t ∧ C.X = Hash.own ∧ Hash.Standard C.σ C.O) ∧ ∃ (C : Setting) (k : _) (t : _), C.Fit k t ∧ C.Lucky

/-- Each such party reaches a batch with no attempt left. On some messages its calls run up to one request for all attempts
of a batch that is neither spent nor erased. Each of the three ends of this session gives a batch that is spent and
erased, holds no nonce share or opener, and refuses the same request. If each challenge is good, the session goes on
with an attempt. -/
def Spends : Prop := ∀ (C : Setting) k t seed, C.Fit k t →
  ∃ x₁ st₁ m₁, bytes x₁.val = taskBytes C.p.handle t ∧ @party.start C.X _ k C.table x₁ seed = .ok (.Ok (st₁, m₁)) ∧
  ∃ x₂ st₂ m₂, party.CoinCommitted.open_coin st₁ x₂ = .ok (.Ok (st₂, m₂)) ∧
  ∃ x₃ st₃ m₃, @party.CoinOpened.commit_nonces C.X _ _ _ C.I st₂ C.table x₃ = .ok (.Ok (st₃, m₃)) ∧
  ∃ x₄ b₄, @party.NoncesCommitted.finish C.X _ _ _ C.I st₃ x₄ = .ok (.Ok b₄) ∧
    party.Batch.spent C.I b₄ = .ok false ∧ C.erased b₄ ≠ b₄ ∧
  ∃ x₅ a st₅ m₅, @party.Batch.open_w C.X _ _ _ C.I b₄ x₅ a = .ok (.Ok (st₅, m₅)) ∧
    let Over (b : party.Batch C.Eng C.Blk C.Att) := party.Batch.spent C.I b = .ok true ∧ C.erased b = b ∧
      (∀ o ∈ b.own.val, o.y.val.val = [] ∧ o.opener.val.val = []) ∧
      @party.Batch.open_w C.X _ _ _ C.I b x₅ a = .ok (.Err ⟨b, .AttemptUsed⟩)
    (∃ b, party.WOpened.abandon C.I st₅ = .ok b ∧ Over b) ∧
    ∃ x₆ st₆ m₆, @party.WOpened.share_statistic C.X _ _ _ C.I st₅ C.table x₆ = .ok (.Ok (st₆, m₆)) ∧
      (C.Lucky → st₆.live.val ≠ []) ∧ (∃ b, party.StatisticShared.abandon C.I st₆ = .ok b ∧ Over b) ∧
      ∃ x₇ b m₇, @party.StatisticShared.respond C.X _ _ _ C.I st₆ C.table x₇ = .ok (.Ok (b, m₇)) ∧ Over b

/-- A deployment at 2 of 3 with the standard hash and PRF, whose hashes on a table of the standard oracles are the
crate's own, and whose engine is assembled from a circuit. -/
def Deploys : Prop := ∃ D : Deployment, D.T = 2 ∧ D.N = 3 ∧ Hash.StandardHash D.F.hash ∧ D.F.prf = Hash.standardPrf ∧
  (∀ O, Oracles Hash.own D.σ O → D.X O = Hash.own) ∧
  ∃ (B A : Type) (J : assembled.Circuit Unit B A), HEq D.I (assembled.Assembled.Insts.GraupelEngineEngine J)

open Refine.GraupelFhe in
/-- Each circuit that returns gives a deployment at each size, on the crate's own hash and PRF. Its engine is assembled
from the circuit and a lock, and its evaluator is the circuit's, so Unforgeable speaks of each such circuit. -/
def Joins : Prop := ∀ {C B A : Type} (J : assembled.Circuit C B A) (c : Table → C) (σ : Reading), Returns J c σ →
  ∀ T N, 2 ≤ T ∧ T ≤ N ∧ N ≤ 128 → ∃ (near : Near) (D : Deployment), D.T = T ∧ D.N = N ∧ D.σ = σ ∧
    D.E = evaluator J c σ near ∧ Hash.StandardHash D.F.hash ∧ D.F.prf = Hash.standardPrf ∧
    (∀ O, Oracles Hash.own D.σ O → D.X O = Hash.own) ∧ HEq D.I (assembled.Assembled.Insts.GraupelEngineEngine J) ∧
    ∀ t, ∃ l e, IsLock l t ∧ assembled.Assembled.new (c t) l = .ok e ∧ HEq (D.load t).engine e
/-- The nonce ciphertexts of a block, written out. -/
def nonceBytes (ct : Fin 8 → Ciphertext) : Bytes := (List.finRange 8).flatMap fun j => ringBytes (ct j).1 ++ ringBytes (ct j).2
/-- A deployment at 2 of 3 whose evaluator meets the hypothesis of Unforgeable at a small error, and passes a block on each
table. Its circuit is written in Lean and returns the ciphertexts of the model's witness. The hash of a block that passes
is SHA3-512 of its nonce ciphertexts. -/
def DeploysCorrect : Prop := ∃ D : Deployment, D.T = 2 ∧ D.N = 3 ∧ Hash.StandardHash D.F.hash ∧
  D.F.prf = Hash.standardPrf ∧ (∀ O, Oracles Hash.own D.σ O → D.X O = Hash.own) ∧
  (∃ (C B A : Type) (J : assembled.Circuit C B A), HEq D.I (assembled.Assembled.Insts.GraupelEngineEngine J)) ∧
  D.E.Correct (2 ^ (-130.91 : ℝ)) ∧ (∀ T, ∃ α, D.E.passes (D.E.eval T α)) ∧
  ∀ β, D.E.passes β → D.F.hash (.block β) = fix 64 (Fips204.Keccak.sha3 64 (nonceBytes (D.E.ctNonce β)))
/-- B2 as the crate takes it, but with no test of the party's own commitment. -/
def openCoinUntested (st : party.CoinCommitted) (x : Slice U8) :
    Result (core.result.Result (party.CoinOpened × alloc.vec.Vec U8) Abort) := do
  let commitments ← alloc.slice.Slice.to_vec core.clone.CloneU8 x
  .ok (.Ok (⟨st.signer, commitments, st.opener⟩, st.opener.val))
/-- The claim on B1 fails where the model's party is not the crate's, and the claim on B2 fails for the changed call. -/
def Controls : Prop := (¬ ∀ (C : Setting) s r, C.Starts s r) ∧
  ¬ ∀ (C : Setting) (s : State C.E) r, s.secrets = C.p → ∀ st (x : Slice U8) t string tid o c,
    s.run r = .coinCommitted t string tid o c → C.Committed st (s.run r) →
    ∀ L, On (· ∈ t.signers) L → bytes x.val = row (entries L) → let y := C.step s r (.coinCommitments L)
    openCoinUntested st x ⦃ out => match out with
      | .Ok (st', m) => reply 0 y.1 = some (bytes m.val) ∧ C.Opened st' (y.2.run r)
      | .Err k => y.1 = .dropped ∧ k = .OwnEntryChanged ⦄
/-- The machine replies to each of these steps in turn. -/
def Deployment.Answers (D : Deployment) (X : Ext) (seed : Seed) :
    List (ℕ × (Threshold.Command types ⊕ Option Bytes)) → D.Machine → Prop
  | [], _ => True
  | x :: l, m => let y := D.step X x.1 x.2 seed m; y.1.1.isSome ∧ D.Answers X seed l y.2
/-- The secrets come from the dealer, the party accepts the task, and each block passes the test on noise. -/
def Deployment.Fit (D : Deployment) (O : Table') (p : Secrets) (t : Task) : Prop :=
  p.T = D.T ∧ p.N = D.N ∧ p.table.A = O (.expandA p.table.ρ) ∧ p.handle = D.F.hash (.sharing p.table.toPublished D.T D.N) ∧
  p.id ∈ t.signers ∧ D.T ≤ #t.signers ∧ (∀ j ∈ t.signers, j.val < D.N) ∧ ∀ α, D.E.passes (D.E.eval p.table α)
/-- Such a machine of the game prepares a batch in run 0, ends a session on attempt 0 in run 1, and opens attempt 1 of
the same batch for another message in run 2. Such machines exist. -/
def Serves : Prop := (∀ (D : Deployment) O p t seed, D.Fit O p t → ∃ rid x₂ x₃ x₄ x₆ x₇,
    let sign (a : Attempt) (msg : Bytes) : Threshold.Command types :=
      .sign ⟨⟨p.table.pk, committee D.T D.N⟩, t.signers, msg, .inr (rid, {a})⟩
    D.Answers (D.X O) seed [(0, .inl (.other (.inl t))), (0, .inr (some x₂)), (0, .inr (some x₃)), (0, .inr (some x₄)),
      (1, .inl (sign 0 (formatted [] []))), (1, .inr (some x₆)), (1, .inr (some x₇)), (2, .inl (sign 1 (formatted [] [0])))]
      (D.machine p)) ∧ ∃ (D : Deployment) (O : _) (p : _) (t : _), D.Fit O p t
/-- The game can be won: with no party corrupt, one adversary with four oracle calls and unbounded time forges for
certain at every table. -/
def Winnable : Prop := ∀ (D : Deployment) (moment : Moment), ∃ A : D.Attacker,
  (∀ v, (A v).Calls (fun _ => true) 4) ∧ ∀ O, D.forgeAt moment ∅ A O = 1
/-- The test on a seen identifier is the caller's duty. On some message the crate's call for B3 and B4 gives the reply of
the model's party. The call reads no record of batches, while the model's party drops the run once it has a record under
the identifier. -/
def Duty : Prop := ∃ (C : Setting) (s : State C.E) (t : Task) (st : party.CoinOpened) (x : Slice U8) (o : ByParty Opener),
  s.secrets = C.p ∧ (∃ string tid own L, s.run 0 = .coinOpened t string tid own L) ∧ C.Opened st (s.run 0) ∧
  On (· ∈ t.signers) o ∧ bytes x.val = row (entries o) ∧
  ∃ y, @party.CoinOpened.commit_nonces C.X _ _ _ C.I st C.table x = .ok (.Ok y) ∧
    reply 0 (C.step s 0 (.coinOpeners o)).1 = some (bytes y.2.val) ∧
    (C.step (s.store (dig y.1.batch) .dropped) 0 (.coinOpeners o)).1 = .dropped
/-- The premises of Coordinates can be met in one run: all signers answer preprocessing and the three online rounds in
the right form, and their openers open the commitments of a requested attempt. -/
def MatchesMet : Prop := ∃ (E : Evaluator) (F : Primitives E) (O : (z : Oracle) → z.Ans) (t : Task) (g : Answers F 2 3)
    (c : Party → Digest) (o : Party → Opener) (rid view : Digest) (y : Party → ByAttempt (Digest × Rounded)) (pk : PK)
    (I : Finset Attempt) (msg : Bytes) (u : Party → ByAttempt Opener × ByParty Key) (v : Party → ByAttempt ValueShare)
    (z : Party → ByAttempt (LockShare × ResponseShare)),
  (∀ z, g (.oracle z) = O z) ∧ t.signers.Nonempty ∧ Says t g 0 (.inl (.other (.inl t))) (fun j => .coinCommitment (c j)) ∧
  Says t g 0 (.inr (.coinCommitments (listed t c))) (fun j => .coinOpener (o j)) ∧
  Says t g 0 (.inr (.coinOpeners (listed t o))) (fun j => .commitments rid (y j)) ∧
  value g 0 (_root_.Graupel.Control.prepare F 2 3 t) = (rid, collected t y) ∧ Shaped t (collected t y) ∧
  I.Nonempty ∧ (∀ a ∈ I, t.Has a) ∧ (∀ j, On (· ∈ I) (u j).1) ∧
  Says t g 1 (.inl (.sign (_root_.Graupel.Control.request 2 3 pk t rid I msg))) (fun j => .openers view (u j).1 (u j).2) ∧
  (∀ a j, ∀ r ∈ unmasked O t view u a j, (collected t y a).2 j = some (O (.wCommit rid a j r)).1) ∧
  Says t g 1 (.inr (.openers (unmasked O t view u))) (fun j => .valueShares (v j)) ∧
  ∀ values, Says t g 1 (.inr (.values values)) fun j => .responseShares (z j)
end Refine.Graupel
