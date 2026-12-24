import Refine.AllLive.Statement.Reads
import Refine.AllLive.Statement.Quantum
import Refine.AllLive.Statement.Honest
import Refine.AllLive.Statement.Link
/-! # The all-live signer's Rust refines its model

The crate all-live is translated to Lean by Charon and Aeneas (Rust.AllLive). Claim says that its calls compute Deal,
Load, Commit, Reveal, Flag and Respond of AllLive, the steps of which the security theorem speaks, whatever
functions answer the calls of hash.rs and ext.rs, as long as these return. Each call of the dealer, a party or the
coordinator returns on all incoming bytes, at states that the crate made, and the claim binds its whole result. The calls
of the module parts have premises on their arguments (Reads). The coordinator, whose part the game gives to the adversary,
is tied to the coordinator of the specification. Bodies says that hash.rs computes the functions of the standards. In Main, refines shows Claim and hashes shows Bodies.
Carried, Secure and SecureQuantum play the forgery game with the translated calls, and carry the model's bounds to it.
Asked prices classical calls of the hash from which the code takes the bytes of its deal.
Ends gives the bound a number at one row, and joins the coordinator's signatures to Verify of FIPS 204. Honest says what
an honest run computes, and when it gives a signature.

Enrol, rows, groups and parts are public as they stand. The deal, the steps of a party and the session in these claims are inner calls,
which no caller reaches. The public calls of link.rs wrap them with heads and with a seal on each parcel (the tag on the
record). Link ties each public call to its inner one, LinkRun carries the honest run and the coordinator's signatures to the public calls,
and Headed carries the game to the public steps of a session.

To read: World and Bytes evaluate the model's programs and encode its values, Outside says what the outside calls must
compute, Calls, Coordinator and Reads hold the claims on calls, and Game and Asked hold the game. Link, LinkRun and Headed come last.

What the claims leave open:
* **Small bounds.** The bound is shown to be under 1 at the stock row for 3 of 5 alone, for classical calls. At the other
  eight rows the figures that Lean has make it void, and the quantum bound has no number.
* **Rates.** An honest run signs if three bounds hold at an attempt that all parties accept and the coordinator asks for.
  No claim says how often.
* **The step to SHAKE.** The bounds are for independent random tables and do not read hash.rs. ExpandS, H and ML-KEM share
  SHAKE256, and ExpandA and ML-KEM share SHAKE128. The proof in proofs/all-live.md has one oracle for SHAKE256, and there the term for
  calls at the seeds of honest pieces covers calls of H at them. Lean has no step from that model to this one.
* **The hash of a dealing.** The model has no such hash. The adversaries of Secure, SecureQuantum and Ends do not call it, Asked
  adds a term for classical calls in the classical game, and the quantum game has no term for any call of it. The game deals once, so no bound covers
  a second deal on the same bytes.
* **The seal.** It is a public value under a lasting key. The model has no such value, its hash is fixed here and no count covers
  calls of it, and no game here deals or loads by the public calls. So that the seal costs no term is shown in proofs/all-live.md alone.
* **ML-KEM-1024.** It is any four functions that ext.rs computes without a panic, and its terms name no instance.
* **The host.** It deals one key, hands out the dealer's record, loads a party once, so that a restart is not covered,
  keeps the caps, and serves a state once, a rule that Rust's types keep and the translation does not show.
* **Tools and machine.** The compiler, the translators, the models of Rust's library and of num-bigint, which the crate
  gauss calls, allocation, the depth of the stack, timing and wiping (a drop is no step). -/
noncomputable section
namespace AllLive.Tie
open AllLive (Row Record)

/-- Relations exist under which all calls of a party, the dealer and the coordinator compute the model's steps. -/
def Refines : Prop := ∀ (φ : Fns) (O : Oracles) [all_live.Ext], Computes φ O →
  ∃ (R : (r : Row) → Links r) (desk : (r : Row) → all_live.coordinator.Session → Record r → Desk r → Prop),
    Claims φ O R ∧ CoordinatorClaims φ O R desk ∧ Reads O R
def Claim : Prop := Refines ∧ Steers ∧ Combines

/-! ## Witnesses -/
/-- All functions are computed by some outside calls. -/
def Computable : Prop := ∀ (φ : Fns) (O : Oracles), ∃ X : all_live.Ext, Computes (X := X) φ O
/-- At each row there are outside calls that read any tables at the points that Encodable admits, so the byte forms of these points are one to one under each
label. This holds for Oracles, whose four functions are free. The standards' functions give one table alone. -/
def Playable : Prop := ∀ Y : Setup, Y.r ∈ AllLive.rows → Nonempty (Calls Y)
/-- At the one table of the standards' functions, some such calls are the translated bodies of hash.rs, beside any calls X
of ML-KEM, but for the hash of a dealing, which reads each table d and is the crate's own at one. So the first part of Carried
speaks of the crate's other hashes, and no chance is stated with its own hash of a dealing. The bounds are means over tables in
which H and ExpandS are independent, where here they read one stream (Shared), and they do not read the calls (Blind). -/
def OwnHashes : Prop := ∀ Y : Setup, Y.r ∈ AllLive.rows → ∀ (X : all_live.Ext) O, Computes (X := X) Y.φ O →
  ∃ K : Calls Y, K.X (oracle standard) (seedFor standard Y.r) = bodies X ∧
    ∀ d, ∃ f, K.X (oracle standard) d = { bodies X with hash_dealing := f }
/-- Some adversary with one call in superposition, one classical call and one move meets the counts of SecureQuantum. -/
def QuantumCounts : Prop := ∀ Y : Setup, ∃ A : QuantumPlayer Y, A.Caps Sum.isLeft 1 1 1 1 ∧
  A.Meets (!·.isLeft) (fun _ => True) 1 1 1 ∧ ¬ A.Caps Sum.isLeft 1 0 1 1 ∧ ¬ A.Meets (!·.isLeft) (fun _ => True) 1 1 0
/-- Under some outside calls an honest run goes from the seeds to a signature. In the proof the matrix, the pieces and the
nonces are zero. -/
def WholeRun : Prop := ∃ (φ : Fns) (O : Oracles) (X : all_live.Ext), Computes (X := X) φ O ∧ ∃ r ∈ AllLive.rows,
  ∃ seeds coins fresh ctx msg record σ, (honest r seeds coins fresh ctx msg).run = .ok (some (record, some σ))
/-- Control: some values meet the premises of Signs, and Combine gives no signature once their responses are dropped. In the
proof the matrix and one nonce are not zero, and the pieces are, so no control drops the term c Σ x. -/
def Deaf : Prop := ∃ O, ∃ r ∈ AllLive.rows, ∃ (v : Drawn r) (k : Fin r.K) (p : Picked), v.Keyed O ∧ k ∈ v.asked O ∧
  p ∈ v.pick O k ∧ v.Small O k p ∧ signatureOf O v.record p 0 = none
/-- The premises of Accepted are met: under some outside calls a session gives a signature under a record of the model. The
values that it takes need not come from parties. -/
def SessionRun : Prop := ∃ (φ : Fns) (O : Oracles) (X : all_live.Ext), Computes (X := X) φ O ∧ ∃ r ∈ AllLive.rows,
  ∃ rec : Record r, Fits rec.toHead ∧ ∃ record m σ, Rust.bytes record.val = recordBytes r rec ∧ Outputs record m σ
/-- The premises of Standard are met both ways: Verify accepts a signature under the key of a record, and refuses it on
another message. In the proof it is a signature of NIST's test vectors. -/
def BothWays : Prop := ∃ (rec : Record AllLive.stock3of5) (ctx msg msg' σ : Common.Bytes), ctx.length < 256 ∧
  verify (pkBytes rec) ctx msg σ = some (some true) ∧ verify (pkBytes rec) ctx msg' σ = some (some false)
/-- The premises of WithNumbers on counts and on failures of the KEM are met together, with 2^95 calls and the four moves of
five parties in each of 2^64 sessions. -/
def CountsMet : Prop := ∃ (φ : Fns) (M : ℕ), 20 * 2 ^ 64 ≤ M ∧ 2 ^ 68 ≤ M ∧ 2 ^ 95 + 5 * M + 1740 * (M + 2) ≤ 2 ^ 96 ∧
  φ.kem.fails ≤ 1 / 2 ^ 128
/-- Control: the game on the inner calls can be won, with fewer than T corrupt parties. -/
def Winnable : Prop := ∃ (Y : Setup) (K : Calls Y) (A : Player Y),
  Y.r ∈ AllLive.rows ∧ Y.C.card < Y.r.T ∧ 0 < chance K A

/-! ## Three limits, as controls -/
/-- At the standards' functions, H at a seed and two zero bytes gives the first digit of the key that ExpandS makes of the
seed, if the low half of its first byte is under 9. -/
def Shared : Prop := ∀ s : Common.Dig, let b := (standard.fips (bs s ++ [0, 0]) 0).val % 16
  b < 9 → ((standard.key s).1 0).val = 8 - b
/-- The chance does not read the outside calls. -/
def Blind : Prop := ∀ (Y : Setup) (K K' : Calls Y) (A : Player Y), Y.r ∈ AllLive.rows → chance K A = chance K' A
/-- One panic of ML-KEM's decapsulation, on a ciphertext of its length, makes Computes false. -/
def Silent : Prop := ∀ (X : all_live.Ext) d ct e, ct.length = 1568 → X.ext_decaps d ct = .fail e →
  ∀ φ O, ¬ Computes (X := X) φ O
def Limits : Prop := Shared ∧ Blind ∧ Silent
end AllLive.Tie
