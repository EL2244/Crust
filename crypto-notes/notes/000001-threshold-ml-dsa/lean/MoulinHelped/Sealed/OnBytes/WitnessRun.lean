import MoulinHelped.Sealed.OnBytes.Statement
import MoulinHelped.Model.Correct
import MoulinHelped.Sealed.OnBytes.Witness.Two.Plan
/-! # A batch, the deposit and four rounds on bytes that end in a signature

Three honest parties hold a key at 2 of 3. They take the bytes of a task that names two signers, and nineteen replies of a plain batch. The helper then seals its term, and each signer an empty
message. The signers take a request for four rounds and three replies. Each reply is written by the forms of its round from the values of the parties' messages. Each message after the nonce is the body of these values, so
none of them is cut or padded. The last messages of the two signers differ from the zeros of a failed verdict, since in the proof their pad is not 0. The pad of the helper with one signer is not 0 at one place that round 4 reads, so the sum of
this round opens only with the helper's term. The sums of rounds 1 and 4 give a valid signature within the budget. The values are fixed before the spare table is chosen at tags, nonces, pads,
dithers, streams under seals and the streams under run keys that an input names, so these come from XOF and PRF.

Limits. The witness chooses the oracles, so it bounds no chance from below. It is the degenerate run of `Witness/Correct`: the matrix, the challenge, the MAC keys, the products of the deposit, the nonce and
the opened response are 0 and the hash H is constant, so the signature needs no signer, and the claim rests on its condition that each signer has passed its verdict.
Hash, XOF and PRF answer 0 but for the streams under run keys, the dithers and two pads, so tags, sums, hashes, contexts and the streams under seals are 0. The helper's term is its pad alone, so nothing shows that terms add up to products,
and the network adds nothing in rounds 2 and 3. One table serves all contexts, so the run does not test them. The spare values
at hashes and audits are 0 too, so the claim does not show that these come from Hash and XOF. The nonce of round 1 and the bytes u for the coordinator alone are not read. No party is
corrupt, and no packed batch, six-round phase, handed tag or End occurs. With MAC keys 0 a false w passes, so the control on verdicts is `NeedsVerdict` in `OnBytes/Witness`. The run has 75 inputs, and its setting meets the premises of the bounds with room for 2^59. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold MoulinMajority
open MoulinHelped.Sessions (types holding)
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof

variable (N : Setting Tri Unit)
abbrev Net := Prog (Threshold.Move (onBytes N)) Threshold.Move.Reply
/-- Each machine takes its input. -/
def toAll (run : ℕ) (x : Sit → Command (types Tri Unit) ⊕ Bid) : Net N (Sit → Word Tri) :=
  each Tri.n fun i => .ask (.step i run (x i)) fun y => .ret (y.elim .nothing (·.1.1))
/-- The inner reply to party j for the messages b of a round with the fields F. Nonces, salts and tags are 0. -/
def framed (t : Task Tri) (F : List (Field Tri)) (b : Sit → Message Tri) (j : Sit) : Bytes := let c := commonOf t F b fun _ => zeros 64
  le 4 c.length ++ c ++ privateOf t F b (fun _ _ => []) j
instance : Zero (Word Tri) := ⟨.nothing⟩
/-- Party j in round n + 1 of four, on one attempt that has a challenge. -/
def phaseAt (t : Task Tri) (n : ℕ) (j : Sit) : Link Tri := { linkAt t 0 j with n := n, attempts := 1, live := 1, fast := true }
def Word.bytes : Word Tri → Bytes | .octets m => m | _ => []
/-- The form of a helper's term, and the part of a term u that round 4 reads for the first attempt. -/
def termForm : MoulinHelped.Form := [(false, 11664), (true, 96)]
def shutterOf (u : Vals) : Vals := cut (1280, 0) (skip (2020, 0) u)
/-- The signature of the first attempt, from the sums of the messages of rounds 1 and 4 and the terms in the deposit d, where the public part of the nonce is 0. -/
def finish (t : Task Tri) (key : KeyInfo) (msg : Bytes) (d w₁ w₄ : Sit → Word Tri) : X (Option Sig) := do
  let y := ∑ i ∈ t.signers, unpack [(true, 1536)] (w₁ i).bytes
  let z := ∑ i ∈ t.signers, unpack [(false, 1280)] (w₄ i).bytes + ∑ i ∈ t.holders \ t.signers, shutterOf (unpack termForm ((d i).bytes.drop 272))
  let A ← call (Ora.a key.rho); let mu ← digest hash (key.pk A) msg
  let wt := enc' 14 fun k : Fin (6 * 256) => (y k).2
  pure ((← pickOffset t.row hash A mu wt).map fun p =>
    Correct.assemble (key.pk A) wt p ((fun k : Fin (5 * 256) => ((z k).1.val : Fq)) + Correct.offset p.k))
/-- The run: the task, the replies of the batch with their sums and lists of hashes, the approval of r, the request for four rounds on attempt 0 and the replies of the phase.
It gives the words of the batch, those of the phase and the signature. -/
def network (key : KeyInfo) (task : Bytes) (B W : ℕ → Sit → Message Tri) (r : Request (types Tri Unit)) :
    Net N (List (Sit → Word Tri) × List (Sit → Word Tri) × Option Sig) := do
  let t := tb key
  let _ ← toAll N 0 fun _ => .inr (.open 0 task 0 0)
  let a ← (List.range 19).mapM fun n => toAll N 0 fun j =>
    .inr (.feed 0 (.reply (framed t (t.rounds.getD n []) (B n) j ++ zeros (if n ≤ 1 then 0 else 48) ++ zeros 192)))
  let _ ← toAll N 1 fun _ => .inl (.sign r)
  let s ← toAll N 0 fun _ => .inr (.feed 0 (.sign 0 (encode [zeros 64, counted [0], r.msg, [1]])))
  let b ← (List.range 3).mapM fun n => toAll N 0 fun j => .inr (.feed 0 (.online 0 (framed t ((fastRounds t 1 1).getD n []) (W n) j)))
  (a, s :: b, ·) <$> (finish t key r.msg (a.getD 18 0) s (b.getD 2 0)).via fun z => .ask (.oracle (.inl z)) .ret
/-- The tables agree on H, ExpandA, the tie weights, Hash, XOF and PRF. Their spare values agree at hashes, at audits and at the halves of streams that no input names. -/
def Alike (o o' : (z : Octet Tri) → Octet.Ans Tri z) : Prop := (∀ z, o' (.inl z) = o (.inl z)) ∧ (∀ f, o' (.inr (.inl f)) = o (.inr (.inl f))) ∧
  (∀ x, o' (.inr (.inr (.hash x))) = o (.inr (.inr (.hash x)))) ∧ (∀ r w, o' (.inr (.inr (.audit r w))) = o (.inr (.inr (.audit r w)))) ∧
  ∀ k a b u n, let z : Octet Tri := .inr (.inr (.streams k a b))
    (streamIn k a b u false = none → (o' z u n).1 = (o z u n).1) ∧ (streamIn k a b u true = none → (o' z u n).2 = (o z u n).2)
/-- The words of the run. Each message of the batch after the first is the body of the values that the next reply carries, with some bytes u for the coordinator alone. From round 3 on
it follows two view tags and 48 zero bytes. The deposit also has two hashes of tags, and holds nothing at a signer and a term u at the helper, whose part for round 4 is not 0 and cancels the sum of the signers' last messages. Each message of a signer in the phase is such a body too,
the last one is not all zeros, and the helper says nothing. -/
def Worded (key : KeyInfo) (B W : ℕ → Sit → Message Tri) (a b : List (Sit → Word Tri)) : Prop := let t := tb key
  (∀ n < 18, ∀ j, ∃ u, a.getD n 0 j = .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt t (n + 1) j) (B (n + 1) j) u 0)) ∧
  (∃ u, (∀ j, a.getD 18 0 j = .octets (zeros 272 ++ if j ∈ t.signers then [] else pack termForm u)) ∧ shutterOf u ≠ 0 ∧
    ∑ i ∈ t.signers, cut (1280, 0) (W 3 i).sum + shutterOf u = 0) ∧
  (∀ n < 4, ∀ j, b.getD n 0 j = if j ∈ t.signers then .octets (body (phaseAt t n j) (W n j) [] 0) else .nothing) ∧
  ∀ j ∈ t.signers, b.getD 3 0 j ≠ .octets (zeros 7040)
/-- The streams under seals are 0, so the term in the deposit is the one that the helper sealed. The run ends so, and the signature on the approved message is valid under a kept and protected key, within the budget. -/
def Signs : Prop := ∃ (N : Setting Tri Unit) (o : _) (key : KeyInfo) (task : Bytes) (B W : _) (r : Request (types Tri Unit)), N.Apart ∧
  Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ ((tb key).holders \ (tb key).signers).Nonempty ∧
  (∀ l s v i, fixed o (N.value (.cover l s v i)) = .pure (0 : Stream)) ∧ ∀ o', Alike o o' →
  ∃ y ∈ (fixed o' ((Model.static fun c => c.T - 1 : Model (onBytes N)).play Tri.corrupt fun _ => network N key task B W r)).support,
    let w := (asRead y.2).log
    Worded key B W y.1.1 y.1.2.1 ∧ Budget w ∧ key ∈ w.pub.1 ∧ r.share = holding Tri Unit N.level w.pub.1 key ∧
    ∃ σ ∈ y.1.2.2, fixed o' (((model N.form).valid w 4 ⟨r.share, r.msg, σ⟩).via N.oracle) = .pure True
end MoulinHelped.Sealed.OnBytes
