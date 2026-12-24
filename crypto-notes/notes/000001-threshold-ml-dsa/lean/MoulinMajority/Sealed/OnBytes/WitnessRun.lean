import MoulinMajority.Sealed.OnBytes.Statement
import MoulinMajority.Model.Correct
import MoulinMajority.Witness.OnBytes.RunPlan
/-! # A batch and an online phase on bytes that end in a signature

Three honest parties take the bytes of a task, nineteen replies of a plain batch, a request and five replies of an online phase. Each reply is written by
the forms of its round from the values of the parties' messages, as in the witnesses for the game without the layer. Each message after the nonce is the body of these values, so
none of them is cut or padded, and the responses give a valid signature within the budget. The values are fixed before the spare table is chosen at tags, nonces,
dithers, streams under seals and the streams under run keys that an input names, so these come from XOF and PRF.

Limits. The witness chooses the oracles, so it bounds no chance from below. It is the degenerate run of `Witness/Correct`: the matrix, the key, the nonce modulo q and
the opened response are 0 and the hash H is constant, so the signature needs no signer, and the claim rests on its condition that each party has sent its
responses. Hash, XOF and PRF answer 0 but for the streams under run keys and the dithers, so tags, sums, hashes and the streams under seals are 0. The spare values
at hashes and audits are 0 too, so the claim does not show that these come from Hash and XOF. The nonce of round 1 and the bytes u for the coordinator alone are not read. No party is
corrupt, and no packed batch, handed tag or End occurs. The run has 81 steps where its setup has room for one, so it lies outside the premises of the bounds. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types holding)
open MoulinMajority.ByteMove.Run (Tri Sit commonOf privateOf zeros)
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
/-- Party j in round n + 1 of a phase on one attempt, which has a challenge and is accepted. -/
def phaseAt (t : Task Tri) (n : ℕ) (j : Sit) : Link Tri := { linkAt t 0 j with n := n, attempts := 1, live := 1, taken := 1 }
def Word.bytes : Word Tri → Bytes | .octets m => m | _ => []
/-- The signature of the first attempt, from the messages of rounds 2 and 6, where the public part of the nonce is 0. There is none unless each message
of round 6 has 1,280 values and both lists fit. -/
def finish (t : Task Tri) (key : KeyInfo) (msg : Bytes) (w₂ w₆ : Sit → Word Tri) : X (Option Sig) :=
  let line (n : ℕ) (w : Sit → Word Tri) := fit Tri.point t.parties t.f fun i => unpack [(true, n)] (w i).bytes
  if (∀ i, (w₆ i).bytes.length = 3680) ∧ (line 1536 w₂).isSome ∧ (line 1280 w₆).isSome then do
    let A ← call (Ora.a key.rho); let mu ← digest hash (key.pk A) msg
    let wt := enc' 14 fun k : Fin (6 * 256) => ((line 1536 w₂).getD 0 0 k).2
    pure ((← pickOffset t.row hash A mu wt).map fun p =>
      Correct.assemble (key.pk A) wt p ((fun k : Fin (5 * 256) => ((line 1280 w₆).getD 0 0 k).2) + Correct.offset p.k))
  else pure none
/-- The run: the task, the replies of the batch with their sums and lists of hashes, the approval of r, the request for attempt 0 and the replies of the phase.
It gives the words of the batch, those of the phase and the signature. -/
def network (key : KeyInfo) (task : Bytes) (B W : ℕ → Sit → Message Tri) (r : Request (types Tri Unit)) :
    Net N (List (Sit → Word Tri) × List (Sit → Word Tri) × Option Sig) := do
  let t : Task Tri := .batch univ key 4
  let _ ← toAll N 0 fun _ => .inr (.open 0 task 0 0)
  let a ← (List.range 19).mapM fun n => toAll N 0 fun j =>
    .inr (.feed 0 (.reply (framed t (t.rounds.getD n []) (B n) j ++ zeros (if n ≤ 1 then 0 else 48) ++ zeros 192)))
  let _ ← toAll N 1 fun _ => .inl (.sign r)
  let s ← toAll N 0 fun _ => .inr (.feed 0 (.sign 0 (encode [zeros 64, counted [0], r.msg])))
  let b ← (List.range 5).mapM fun n => toAll N 0 fun j => .inr (.feed 0 (.online 0 (framed t ((onlineRounds t 1 1 1).getD n []) (W n) j)))
  (a, s :: b, ·) <$> (finish t key r.msg (b.getD 0 0) (b.getD 4 0)).via fun z => .ask (.oracle (.inl z)) .ret
/-- The tables agree on H, ExpandA, the tie weights, Hash, XOF and PRF. Their spare values agree at hashes, at audits and at the halves of streams that no input names. -/
def Alike (o o' : (z : Octet Tri) → Octet.Ans Tri z) : Prop := (∀ z, o' (.inl z) = o (.inl z)) ∧ (∀ f, o' (.inr (.inl f)) = o (.inr (.inl f))) ∧
  (∀ x, o' (.inr (.inr (.hash x))) = o (.inr (.inr (.hash x)))) ∧ (∀ r w, o' (.inr (.inr (.audit r w))) = o (.inr (.inr (.audit r w)))) ∧
  ∀ k a b u n, let z : Octet Tri := .inr (.inr (.streams k a b))
    (streamIn k a b u false = none → (o' z u n).1 = (o z u n).1) ∧ (streamIn k a b u true = none → (o' z u n).2 = (o z u n).2)
/-- The run ends so. Each message of the batch after the first is the body of the values that the next reply carries, with some bytes u for the coordinator alone. From round 3 on
it follows two view tags and 48 zero bytes. Each message of the phase is such a body too. The signature on the approved message is valid under a kept and
protected key, within the budget. -/
def Signs : Prop := ∃ (N : Setting Tri Unit) (o : _) (key : KeyInfo) (task : Bytes) (B W : _) (r : Request (types Tri Unit)), N.Apart ∧
  Law.Calls Sessions.startsBatch N.form.driver 0 ∧ ∀ o', Alike o o' →
  ∃ y ∈ (fixed o' ((Model.static fun c => c.T - 1 : Model (onBytes N)).play Tri.corrupt fun _ => network N key task B W r)).support,
    let w := (asRead y.2).log; let t : Task Tri := .batch univ key 4
    (∀ n < 18, ∀ j, ∃ u, y.1.1.getD n 0 j = .octets (zeros (if n = 0 then 0 else 144) ++ body (linkAt t (n + 1) j) (B (n + 1) j) u 0)) ∧
    (∀ n < 6, ∀ j, y.1.2.1.getD n 0 j = .octets (body (phaseAt t n j) (W n j) [] 0)) ∧ Budget w ∧ key ∈ w.pub.1 ∧ r.share = holding Tri Unit N.level w.pub.1 key ∧
    ∃ σ ∈ y.1.2.2, fixed o' (((model N.form).valid w 4 ⟨r.share, r.msg, σ⟩).via N.oracle) = .pure True
end MoulinMajority.Sealed.OnBytes
