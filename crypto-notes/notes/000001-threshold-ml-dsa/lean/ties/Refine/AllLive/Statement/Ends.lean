import Refine.AllLive.Statement.Coordinator
import Refine.AllLive.Statement.Bodies
import Refine.AllLive.Statement.Game
import AllLive.Statement.Numbers
/-! # Where the claims end: one number, and the verifier of FIPS 204

The bound of Secure has a number at one row, for classical calls. The verifier of the games keeps a lighter challenge or
a matrix filled with zeros if the bytes of SampleInBall or ExpandA run out, where FIPS 204 gives an error or reads on.
Apart from that case the two verifiers agree. -/
noncomputable section
namespace AllLive.Tie
open Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record rows stock3of5 format advCpa advKey advTarget)

/-- **A number at one row.** Take the stock row for 3 of 5, at most two corrupt parties, 2^64 sessions a party, 2^68
Commits, and q classical calls of oracles and M moves that cost 2^96 calls at most, with those of the front and of honest
code. If the failure rate of the KEM and the advantages of the reductions are at most 2^-128 each, then the chance of a win
against the code is under 2^-123. The advantages are those of solvers that do the honest parties' work beside the
adversary's, which no claim counts. No witness meets the premises on them.
The adversary does not call the hash of a dealing. AskedNumbers adds such calls. -/
def WithNumbers : Prop := ∀ φ C qc qs, let Y : Setup := ⟨φ, stock3of5, C, qc, qs⟩
  ∀ (K : Calls Y) (A : Player Y) (S : Finset stock3of5.Party) (q M : ℕ), C.card < 3 → Disjoint S C → S.card = 3 →
    1 ≤ qs → qs ≤ 2 ^ 64 → qc ≤ 2 ^ 68 → Counted A q M → qc ≤ M → q + 5 * M + 1740 * (M + 2) ≤ 2 ^ 96 →
    (∀ j ∉ C, advCpa (toModel A) j ≤ 1 / 2 ^ 128) → φ.kem.fails ≤ 1 / 2 ^ 128 →
    advKey S (toModel A) ≤ 1 / 2 ^ 128 → advTarget S (toModel A) ≤ 1 / 2 ^ 128 → chance K A ≤ 21 / 2 ^ 128

/-- The sessions that calls under the group g reach, on any values and with refused calls among them, each with the context
and the message of the call of reveal that passed. -/
inductive Reached [all_live.Ext] (g : group.Group) : coordinator.Session → Bytes × Bytes → Prop
  | committed {vs s} : coordinator.Session.committed g vs = ok (.Ok s) → Reached g s ([], [])
  | reveal {s m ctx msg out s'} : Reached g s m → s.reveal g ctx msg = ok (.Ok out, s') →
      Reached g s' (bytes ctx.val, bytes msg.val)
  | refused {s m ctx msg e s'} : Reached g s m → s.reveal g ctx msg = ok (.Err e, s') → Reached g s' m
  | revealed {s m vs y s'} : Reached g s m → s.revealed g vs = ok (y, s') → Reached g s' m
  | flagged {s m vs y s'} : Reached g s m → s.flagged g vs = ok (y, s') → Reached g s' m
  | responded {s m vs y s'} : Reached g s m → s.responded g vs = ok (y, s') → Reached g s' m
/-- A session under the group of the bytes record gives σ for the context and the message m. -/
def Outputs [all_live.Ext] (record : Slice U8) (m : Bytes × Bytes) (σ : Bytes) : Prop := ∃ g s vs out s',
  group.Group.read record = ok (.Ok g) ∧ Reached g s m ∧ s.responded g vs = ok (.Ok (some out), s') ∧ bytes out.val = σ
/-- **The game's verifier accepts each signature that an inner session of the code gives**, whatever the parties sent. -/
def Accepted : Prop := ∀ (φ : Fns) (O : Oracles) [all_live.Ext], Computes φ O → ∀ r ∈ rows, ∀ rec : Record r,
  Fits rec.toHead → ∀ record m σ, bytes record.val = recordBytes r rec → Outputs record m σ → m.1.length < 256 ∧
    run (κ := φ) (r := r) O (accepts AllLive.fips 55 (pkOf O rec) (format m.1 m.2) (Fips204.decodeSig σ))

/-- ML-DSA.Verify of FIPS 204 on bytes, with SHAKE. It is none if ExpandA or SampleInBall passes the code's bound on its loop. -/
abbrev verify (pk ctx msg σ : Bytes) : Option (Option Bool) :=
  Fips204.verify Fips204.ml65 Fips204.real Refine.Mldsa.used pk msg σ ctx
/-- **At the standards' functions, where Verify ends, it accepts just what the game's verifier accepts.** -/
def Standard : Prop := ∀ (φ : Fns) (r : Row) (rec : Record r) (ctx msg σ : Bytes), ctx.length < 256 →
  ∀ v ∈ verify (pkBytes rec) ctx msg σ, v = some true ↔
    run (κ := φ) (r := r) standard (accepts AllLive.fips 55 (pkOf standard rec) (format ctx msg) (Fips204.decodeSig σ))
/-- **With its own hash.rs, an inner session gives no signature that Verify rejects**, under the public key in the record. No run
in Lean meets the premise, a session that signs at SHAKE. -/
def Verifies : Prop := ∀ (X : all_live.Ext) φ O, Computes (X := X) φ O → ∀ record m σ, @Outputs (bodies X) record m σ →
  ∀ v ∈ verify (((bytes record.val).drop 3).take 1952) m.1 m.2 σ, v = some true
end AllLive.Tie
