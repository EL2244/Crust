import Refine.Graupel.Statement.Game
import Refine.Graupel.Statement.Matches
import Graupel.Statement.Reductions.Thin
/-! # A lucky run on the crate's calls ends in a signature

An honest coordinator runs the crate's calls, from start to finish, against the machines of Statement/Game: one batch and
its first session, on fresh machines, for an M' that is no key file's. Parties that are corrupt are silent and do not
sign. The claim holds at each table O of the oracles and each key of the dealer: the run ends in the bytes of a signature
that the verifier of the games accepts on O, at least as often as some attempt of the model's honest run is lucky.

This claim gives no rate of signing. Statement/Rate joins it to the model's bounds on luck. The dealer, load, store and the circuit are those of a Deployment and not the crate's, the group
key comes from store, and the machines form tasks, requests and approvals from typed commands. The run compares tasks
and requests with the coordinator's bytes. The last call is read on O by the premise Stocks. The crate's own call meets
it on the standard oracles alone, at keys where ExpandA ends, so the mean over tables speaks of a last call that reads
the table. -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust graupel _root_.Graupel Finset Function MeasureTheory

/-- The verifier of the games accepts s on the table O, with at most 55 hints. -/
def Valid (O : Table') (pk : PK) (msg : Bytes) (s : Sig) : Prop :=
  value O 0 (accepts (fun x => call (Oracle.H x)) 55 pk msg s : Prog Oracle Oracle.Ans Prop)
/-- One of the strings encodes a valid signature. -/
def Accepted (O : Table') (pk : PK) (msg : Bytes) (l : List Bytes) : Prop := ∃ s, Fips204.encodeSig s ∈ l ∧ Valid O pk msg s
/-- The last call returns, and it encodes each valid candidate whose hint leads back to w₁ and whose challenge has its
full weight. -/
def Stocks (X : Ext) (O : Table') (pk : PK) (msg : Bytes) : Prop := ∃ V, Stock X V ∧ ∀ (ct : Seed) w₁ z,
  let c := sampleInBall (O (.H (List.ofFn ct))); let s := candidate pk (ct, c) w₁ z
  Valid O pk msg s → (fun i => useHint (s.h i) ((pk.A.app z - scale c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i)) = w₁ →
  #{k | c k ≠ 0} = 49 → V pk.encode (take 64 (O (.H (take 64 (O (.H pk.encode)) ++ msg)))) ct (centred z) w₁ =
    some (Fips204.encodeSig s)
/-- What the dealer draws: the keys, the higher coefficients of the sharing, and the keys of pairs. -/
structure Deal (T : ℕ) where (κ : _root_.Graupel.Keys) (a : Fin (T - 1) → RQ) (K : Party × Party → Key)

namespace Deployment
variable (D : Deployment) (t : Task)
abbrev Player (α : Type) := Prog D.Moves Move.Reply α
def handle (tb : Table) : Digest := D.F.hash (.sharing tb.toPublished D.T D.N)
/-- The public key of the group, as each share holds it. -/
def group (tb : Table) : key.GroupKey := (D.store ⟨0, D.T, D.N, tb, D.handle tb, 0, 0⟩).group
/-- The value of a call that succeeds. -/
def got {α ε : Type} (call : Result (core.result.Result α ε)) : Option α :=
  if h : ∃ y, call = .ok (.Ok y) then some h.choose else none
/-- Gives the same input to each machine of the list, and collects the replies. -/
def ask (run : ℕ) (x : Command types ⊕ Option Bytes) : List Party → D.Player (ByParty Bytes)
  | [] => pure fun _ => none
  | j :: l => do
    let y ← call (Q := D.Moves) (R := Move.Reply) (.step j run x); let r ← ask run x l
    pure (update r j (y.bind (·.1)))
/-- The replies of the signers in rising order, if all came. -/
def replies (r : ByParty Bytes) : Option Replies := (t.signers.sort.mapM fun j => (r j).bind vector).bind fun l =>
  if h : l.length ≤ Usize.max then some (.from l h) else none
/-- One round: the replies go to the call f, and the run goes on if it succeeds. -/
def exchange {α : Type} (run : ℕ) (x : Command types ⊕ Option Bytes) (f : Replies → Result (core.result.Result α Abort))
    (k : α → D.Player (List Bytes)) : D.Player (List Bytes) := do
  let r ← D.ask run x t.signers.toList
  ((replies t r).bind fun m => got (f m)).elim (pure []) k
/-- The coordinator prepares a batch in run 0, and signs M' on the attempts I in run 1. -/
def coordinate (X : Ext) (tb : Table) (I : Finset Attempt) (msg : Bytes) : D.Player (List Bytes) :=
  let sent (m : alloc.vec.Vec U8) : Command types ⊕ Option Bytes := .inr (some (bytes m.val))
  match vector (numbers t.signers), vector (attemptBytes I), vector msg with
  | some s, some l, some f =>
    (got (@coordinator.start X (D.group tb) ⟨.ofNat _ (t.extra + 1)⟩ s.deref)).elim (pure []) fun started =>
    if bytes started.2.val ≠ taskBytes (D.handle tb) t then pure [] else
    D.exchange t 0 (.inl (.other (.inl t))) (coordinator.Started.list_commitments started.1) fun committed =>
    D.exchange t 0 (sent committed.2) (@coordinator.CommitmentsListed.list_openers X committed.1) fun opened =>
    D.exchange t 0 (sent opened.2) (coordinator.OpenersListed.collect opened.1) fun batch =>
    D.exchange t 0 (sent batch.2) (fun _ => @coordinator.Batch.request_formatted X batch.1 l.deref f.deref) fun asked =>
    let rid := fixed 64 asked.2.val
    if bytes asked.2.val ≠ requestBytes rid I then pure [] else
    D.exchange t 1 (.inl (.sign (Control.request D.T D.N tb.pk t rid I msg)))
      (@coordinator.Requested.list_openers X asked.1) fun picked =>
    D.exchange t 1 (sent picked.2) (coordinator.Picked.return_v picked.1) fun returned =>
    D.exchange t 1 (sent returned.2) (@coordinator.Returned.finish X returned.1) fun done => pure (done.2.val.map (bytes ·.val))
  | _, _, _ => pure []
/-- At least T honest signers, attempts from their batch, and an M' that is no key file's. -/
def Honest (C : Finset Party) (I : Finset Attempt) (msg : Bytes) : Prop :=
  #C < D.T ∧ D.T ≤ #t.signers ∧ (∀ j ∈ t.signers, j.val < D.N ∧ j ∉ C) ∧ I.Nonempty ∧ (∀ a ∈ I, t.Has a) ∧
  msg.length ≤ 2 ^ 30 ∧ msg.head? ≠ some 255

variable (C : Finset Party) (I : Finset Attempt) (msg : Bytes)
/-- The secrets of party i, as deal forms them. -/
def secrets (x : Deal D.T) (i : Party) : Secrets := ⟨i, D.T, D.N, x.κ.table, D.handle x.κ.table,
  ringElement x.κ.ok + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • x.a k, fun j => x.K (min i j, max i j)⟩
/-- The chance of a valid signature from the keys x, on the table O. -/
def signsFrom (O : Table') (x : Deal D.T) : ℝ :=
  let f := D.step (D.X O); let tb := x.κ.table
  (Env.fixed O).Pr ((fun r => Accepted O tb.pk msg r.1) <$> ((D.coordinate t (D.X O) tb I msg).via (D.pass f)).serve
    (D.modelWith f).answer ⟨⟨tb, C.toList.map .corrupt⟩, fun i => D.machine (D.secrets x i), ()⟩)
/-- The same, with the keys drawn by the dealer. -/
def signsAt (O : Table') : ℝ :=
  let f := D.step (D.X O)
  (D.modelWith f).adv (.fixed O) C (fun l g => pure (Accepted O g.log.pub.pk msg l))
    fun v => (D.coordinate t (D.X O) v.1 I msg).via (D.pass f)
/-- The model's honest run up to W2 from the keys x, and the test of Live.luck: some attempt is lucky. -/
def lucky (x : Deal D.T) : Prog Oracle Oracle.Ans Prop := do
  let (r, g) ← (Live.firstRounds D.F D.T D.N x.κ.table.pk t I msg).serve (model D.F D.T D.N).answer
    ⟨⟨x.κ.table, C.toList.map .corrupt⟩, fun i => ⟨D.secrets x i, fun _ => .idle, fun _ => none⟩, ()⟩
  (fun ok => ∃ a, ok a) <$> each 56 (Live.lucky D.F D.T D.N x.κ t r g)
/-- On blocks that pass, the phases hold their plaintexts up to the stated errors: the evaluator is right for these keys
and the dealer's errors are short. -/
def Exact (κ : _root_.Graupel.Keys) : Prop := Proof.Two.Up.Setup.Exact (setup D.E D.T D.N C)
  ⟨κ.table.below, ⟨κ.table.pk, κ.table.t, κ.s, κ.Γ, κ.g⟩, κ.sk, κ.ok⟩
/-- The dealer draws exact keys, and some attempt is lucky. -/
def luckyExact : Prog Oracle Oracle.Ans Prop := do
  let κ ← keyGen; let a ← sample (unif _); let K ← sample (unif _)
  (· ∧ D.Exact C κ) <$> D.lucky t C I msg ⟨κ, a, K⟩
end Deployment

/-- At each table and each exact key, the crate's run signs at least as often as the model's run is lucky. The same
holds with the dealer's draw, and the mean of that chance of luck is at least Live.luck less ε + 2 ^ (-193). The crate's
own last call meets Stocks on the standard oracles, where ExpandA ends. -/
def Delivers : Prop :=
  (∀ (D : Deployment) t C I msg, D.Honest t C I msg →
    (∀ O x, x.κ ∈ ((Env.fixed O).law keyGen).support → D.Exact C x.κ → Stocks (D.X O) O x.κ.table.pk msg →
      (Env.fixed O).Pr (D.lucky t C I msg x) ≤ D.signsFrom t C I msg O x) ∧
    let g (O : Table') := (Env.fixed O).Pr (D.luckyExact t C I msg)
    (∀ O, (∀ pk : PK, pk.A = O (.expandA pk.rho) → Stocks (D.X O) O pk msg) → g O ≤ D.signsAt t C I msg O) ∧
    Integrable g tables ∧ ∀ ε, 0 ≤ ε → D.E.Correct ε →
      Live.luck D.F D.T D.N C t I msg - (ε + 2 ^ (-193 : ℝ)) ≤ ∫ O, g O ∂tables) ∧
  ∀ σ O (pk : PK) msg, Hash.Standard σ O → pk.A = O (.expandA pk.rho) →
    (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn pk.rho)).isSome → Stocks Hash.own O pk msg
open Refine.GraupelFhe in
/-- At each size the premises can be met with luck 1, so the run signs for sure, and no list of fewer than 256 strings
that is fixed before the table does as well. The engine is assembled from a circuit written in Lean, which is right for
the keys, the hash is the standard one, and the last call reads each table. The example is degenerate, as
Live.Delivered is: the key and the matrix are 0, H is constant, so each short z verifies under the right c~, and the PRF
gives no pads and no noise. It shows that the calls fit together to the end, and not that a scheme in use signs. -/
def Reached : Prop := ∀ T N, 2 ≤ T ∧ T ≤ N ∧ N ≤ 128 → ∃ D : Deployment, D.T = T ∧ D.N = N ∧
  (∃ (C B A : Type) (J : assembled.Circuit C B A) (c : Table → C),
    HEq D.I (assembled.Assembled.Insts.GraupelEngineEngine J) ∧
    ∀ tb, ∃ l e, IsLock l tb ∧ assembled.Assembled.new (c tb) l = .ok e ∧ HEq (D.load tb).engine e) ∧
  Hash.StandardHash D.F.hash ∧ (∀ O (pk : PK) msg, pk.A = O (.expandA pk.rho) → Stocks (D.X O) O pk msg) ∧
  (∃ t I msg, D.Honest t ∅ I msg) ∧ ∀ t C I msg, D.Honest t C I msg → ∀ l : List Bytes, l.length < 256 →
    ∃ O x, x.κ ∈ ((Env.fixed O).law keyGen).support ∧ D.E.Right x.κ ∧ D.Exact C x.κ ∧
      (Env.fixed O).Pr (D.lucky t C I msg x) = 1 ∧ D.signsFrom t C I msg O x = 1 ∧ ¬ Accepted O x.κ.table.pk msg l
end Refine.Graupel
