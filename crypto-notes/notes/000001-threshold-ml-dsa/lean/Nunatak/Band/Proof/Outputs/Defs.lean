import Nunatak.Band.Statement.Runs
import Nunatak.Band.Proof.Protocol.Core
import Nunatak.Band.Proof.Completes
/-! # What an honest first signer outputs: the invariant

For the run of the ideal parties, each attempt keeps a few facts about what the first signer has taken, seen, heard and
judged. From them, whatever the first signer outputs at step 5 is the logged signature of its attempt, which the stock
verifier accepts. -/
noncomputable section
namespace Nunatak.Band.Protocol.Outs
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)

variable {M : Mac}

section Pure
variable (H : Bytes → Out) (E : Rho → Mat)
theorem digest_pw (pk : PK) (msg : Bytes) :
    (digest (PW H E).hash pk msg : (PW H E).Prog Bytes) = pure (fixedMu H pk msg) := rfl
theorem challenge_pw (mu : Bytes) (w1 : Vec 6 (ZMod 16)) :
    (challengeOf (PW H E).hash mu w1 : (PW H E).Prog (Bytes × (Fin 256 → ℤ))) = pure (ctOf H mu w1, cOf H mu w1) := rfl
theorem settle_pw (A : Mat) (s : Pair) (n : Named) (x : NoncePiece) (u : Dither) (ζ : Offsets) (mu : Bytes) :
    (settle (PW H E).hash A s n x u ζ mu : (PW H E).Prog (Shown × Option Sig)) = pure (settleOut H A s n x u ζ mu) := rfl
end Pure

section Defs
variable (H : Bytes → Out) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The true challenge of an attempt on a message. -/
def chOf (t : AttemptRec M) (msg : Bytes) : Challenge :=
  (highOf a.2 t.X t.u, ctOf H (fixedMu H (.of a (image a.2 s)) msg) (highOf a.2 t.X t.u),
    cOf H (fixedMu H (.of a (image a.2 s)) msg) (highOf a.2 t.X t.u))

/-- What an attempt logs for a message, at its true offsets. -/
def outOf (t : AttemptRec M) (msg : Bytes) : Option Sig :=
  (settleOut H a.2 s (namedOf piece t (t.hidden c) t.trueOffsets) (t.X (t.hidden c)) (t.u (t.hidden c)) t.trueOffsets
    (fixedMu H (.of a (image a.2 s)) msg)).2

/-- What each attempt keeps about the first signer, against the log. -/
structure AttInv (log : Log) (t : AttemptRec M) : Prop where
  g : t.g = gOf t.X
  w : t.maskedW1 = highOf a.2 t.X t.u + (t.own 0).1 + (t.own 1).1
  set : ¬ c.At t.roles (roleOf 0) → Settled c t →
    ∃ msg, t.message 0 = some msg ∧ (msg, outOf H c a s piece t msg) ∈ log
  seen : ∀ ch ζ, t.seen 0 = some (ch, ζ) → Settled c t ∧ ¬ c.At t.roles (roleOf 0) ∧ ζ = t.trueOffsets ∧
    ∃ msg, t.message 0 = some msg ∧ ch = chOf H a s t msg ∧ (msg, outOf H c a s piece t msg) ∈ log
  band : ∀ π, t.band 0 = some π → ∃ ch ζ h, t.seen 0 = some (ch, ζ) ∧ t.topHeard 0 = some h ∧
    π = bandOf (sharedAt a.2 (image a.2 s) piece t ch ζ) (both 0 (topOf (sentAt a.2 piece t ch.2.2 ζ 0)) h)
  verdict : t.verdict 0 = some true → ∃ ch ζ h π f, t.seen 0 = some (ch, ζ) ∧ t.topHeard 0 = some h ∧
    t.band 0 = some π ∧ t.fineHeard 0 = some f ∧ h = topOf (sentAt a.2 piece t ch.2.2 t.trueOffsets 1) ∧
    Accepts (sharedAt a.2 (image a.2 s) piece t ch ζ) (both 0 (topOf (sentAt a.2 piece t ch.2.2 ζ 0)) h)
      (both 0 (fineOf π (sentAt a.2 piece t ch.2.2 ζ 0)) f)

/-- Every attempt of the state keeps the invariant. -/
def InvS (st : State M) : Prop := ∀ (j : ℕ) (t : AttemptRec M), st.attempts[j]? = some t → AttInv H c a s piece st.log t

/-- The signature that an answer to a step holds, with the number of its attempt: only step 5 gives one. -/
def outA : (x : Ask M) → Ask.Reply x → List (ℕ × Sig)
  | .step5 j _, some σ => [(j, σ)]
  | _, _ => []

/-- An output is logged as a signature on the message that the first signer took for its attempt, and it verifies. -/
def Good (st : State M) (o : ℕ × Sig) : Prop :=
  ∃ t ∈ st.attempts[o.1]?, ∃ msg ∈ t.message 0, (msg, some o.2) ∈ st.log ∧
    accepts (fixedHash H) 55 (.of a (image a.2 s)) msg o.2 = pure True
end Defs

/-- The log only grows, and each attempt stays with the message that the first signer took. -/
def Grows (st st' : State M) : Prop :=
  (∀ e ∈ st.log, e ∈ st'.log) ∧ ∀ (j : ℕ) (t : AttemptRec M), st.attempts[j]? = some t →
    ∃ t', st'.attempts[j]? = some t' ∧ ∀ m, t.message 0 = some m → t'.message 0 = some m

theorem Grows.refl (st : State M) : Grows st st := ⟨fun _ h => h, fun _ t h => ⟨t, h, fun _ h => h⟩⟩

theorem Grows.trans {st st' st'' : State M} (h : Grows st st') (h' : Grows st' st'') : Grows st st'' := by
  refine ⟨fun e he => h'.1 e (h.1 e he), fun j t e => ?_⟩
  obtain ⟨t', e', m'⟩ := h.2 j t e
  obtain ⟨t'', e'', m''⟩ := h'.2 j t' e'
  exact ⟨t'', e'', fun m hm => m'' m (m' m hm)⟩

theorem good_of_grows {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {st st' : State M} (hg : Grows st st')
    {o : ℕ × Sig} (h : Good H a s st o) : Good H a s st' o := by
  obtain ⟨t, ht, msg, hm, hl, hv⟩ := h
  obtain ⟨t', ht', e⟩ := hg.2 _ t ht
  exact ⟨t', ht', msg, e msg hm, hg.1 _ hl, hv⟩

theorem AttInv.mono {H : Bytes → Out} {c : Corruption} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}
    {log log' : Log} (hl : ∀ e ∈ log, e ∈ log') {t : AttemptRec M} (h : AttInv H c a s piece log t) :
    AttInv H c a s piece log' t := by
  refine ⟨h.g, h.w, fun h0 hs => ?_, fun ch ζ e => ?_, h.band, h.verdict⟩
  · obtain ⟨msg, hm, hl'⟩ := h.set h0 hs
    exact ⟨msg, hm, hl _ hl'⟩
  · obtain ⟨a1, a2, a3, msg, hm, hc, hl'⟩ := h.seen ch ζ e
    exact ⟨a1, a2, a3, msg, hm, hc, hl _ hl'⟩
end Nunatak.Band.Protocol.Outs
