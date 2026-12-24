import Nunatak.Witness.Signs
/-! # The rules of use, at single steps

These facts on single steps of the protocol show what the header of `Statement.Protocol` says of the log, of a close and of the
simulator's step 5, and that the rates and `EndsOrderly` of `Statement.Completes` need their premises. -/
noncomputable section
namespace Nunatak.Protocol.Witness
open Classical Function Common
open Finset hiding image

/-- Between two honest signers, step 2 before step 1 lets both take the message, and the log stays empty. -/
theorem both_take_unsigned [EarlyRule] (W : World) (M : EtaMac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (bs : List BatchRec) (roles : Roles) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8))
    (t : AttemptRec M) (h0 : t.nonce = 0) (hm : t.message = fun _ => none) (h1 : t.sent1 = none) (msg : Bytes) (m₁ : Msg1 M) :
    ∃ st1, parties W ⟨p, false⟩ a s piece (.inr (.step2 0 msg m₁))
        ⟨bs, [⟨roles, X, g, fun _ => none, fun _ => false⟩], [t], []⟩ = pure (none, st1) ∧
      ∃ out st2, parties W ⟨p, false⟩ a s piece (.inr (.step1 0 msg)) st1 = pure (some out, st2) ∧ st2.log = [] ∧
        ∃ t', st2.attempts = [t'] ∧ t'.message 0 = some msg ∧ t'.message 1 = some msg := by
  refine ⟨_, by simp [parties, State.find, received, Corruption.At, h0, hm, h1]; rfl, ?_⟩
  refine ⟨_, _, by
    simp [parties, State.find, State.abort, State.put, State.endSession, NonceRec.endBy, NonceRec.spend, Corruption.At, h0, hm]
    rfl, ?_, ?_⟩
  · simp [State.put]
  · simp [State.put, hm]

/-- Beside a corrupt first signer, step 2 logs the message also when the tag on `η` fails. -/
theorem logged_on_bad_tag [EarlyRule] (W : World) (M : EtaMac) (p : Party) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (bs : List BatchRec) (roles : Roles) (hp : roles.symm p = 1) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8))
    (t : AttemptRec M) (h0 : t.nonce = 0) (hm : t.message = fun _ => none) (msg : Bytes) (m₁ : Msg1 M)
    (hbad : m₁.2 ≠ M.tag (t.key 0).2.2 m₁.1) :
    ∃ st1, parties W ⟨p, true⟩ a s piece (.inr (.step2 0 msg m₁))
        ⟨bs, [⟨roles, X, g, fun _ => none, fun _ => false⟩], [t], []⟩ = pure (none, st1) ∧ st1.log = [(msg, none)] := by
  refine ⟨_, by simp [parties, State.find, received, Corruption.At, Corruption.role, hp, h0, hm, hbad]; rfl, ?_⟩
  simp [State.abort, State.put, State.endSession, Corruption.At, Corruption.role, hp]

/-- If the nonce is free at `E₂`, as after it takes a close, a step 4 is refused and the nonce stays free there. -/
theorem step4_closed_stays_free [EarlyRule] (W : World) (M : EtaMac) (c : Corruption) (a : Rho × Mat) (s : Pair)
    (piece : Party → ModPair) (bs : List BatchRec) (n : NonceRec) (hl : n.live 1 = none) (hs : n.spent 1 = false)
    (t : AttemptRec M) (h0 : t.nonce = 0) (m₃ : Msg3) :
    ∃ st1, parties W c a s piece (.inr (.step4 0 m₃)) ⟨bs, [n], [t], []⟩ = pure (none, st1) ∧
      ∃ n', st1.nonces = [n'] ∧ n'.live 1 = none ∧ n'.spent 1 = false := by
  refine ⟨State.abort ⟨bs, [n], [t], []⟩ c n.roles 1, ?_, ?_⟩
  · simp only [parties, State.find, h0, List.getElem?_cons_zero, Option.bind_some, Option.map_some]
    split
    · simp [hl]
    · rfl
  · unfold State.abort
    split
    · exact ⟨n, rfl, hl, hs⟩
    · exact ⟨_, rfl, by simp [NonceRec.endBy], by simp [NonceRec.endBy, hl, hs]⟩

/-- At step 5 the simulator takes any dither and mask that pass the checks, and outputs the shifted signature. No test compares
them with the true values. The parties' step 5 is not compared here, and no false pair is shown to pass. -/
theorem sim_takes_any_mask [EarlyRule] (W : World) (M : EtaMac) (p : Party) (a : Rho × Mat) (tv : Vec 6 Fq)
    (named : Party → ModPair) (bs : List BatchRec) (n : NonceRec) (hp : n.roles.symm p = 2) (t : AttemptRec M) (h0 : t.nonce = 0)
    (msg : Bytes) (ch : Challenge) (hi : Vec 6 (Fin (2 ^ 16))) (hm : t.message 0 = some msg) (hc : t.challenge 0 = some ch)
    (hh : t.topHeard = some hi) (hl : n.live 0 = some 0) (hs : n.spent 0 = true)
    (started) (k w1 psi') (hst : started 0 = some (k, w1, psi')) (opening) (psi u pc) (ho : opening 0 = some (psi, some (u, pc)))
    (lo psiB uB mB) (hr : InRange hi lo) (hmr : MaskRange mB)
    (htrue : (psiB, joinBits hi lo) = responseAt a.2 named n t ch.2.2 1)
    (h8 : Exact8 n.g psi (ditherSum (update (update (fun K => dither (n.X K)) (lackedBy 2) u) 1 uB)))
    (σ : Sig) (hσ : σ = assemble a.2 tv n.g ch (psi, psi') (update (fun K => dither (n.X K)) (lackedBy 2) u)
      (update t.P (lackedBy 2) pc) uB mB)
    (hlb : LeadsBack a.2 tv ch σ) (hw : Whole ch.2.2) (hacc : lift W (accepts W.hash 55 (.of a tv) msg σ) = pure True) :
    ∃ z, simulator W ⟨p, true⟩ a tv named
      (.inr (.step5 0 (some (lo, psiB, expectedTag t ch.2.2 1 (psiB, joinBits hi lo), uB, mB))))
      ⟨⟨bs, [n], [t], []⟩, started, opening, 0⟩ = pure (some (some σ), z) := by
  subst hσ
  exact ⟨_, by
    simp only [simulator, State.find, h0, List.getElem?_cons_zero, Option.bind_some, Option.map_some, received, Corruption.At,
      Corruption.role, hp, hm, hc, hh, hst, hl, hs, ho, hr, hmr, h8, hacc, hlb, hw, ← htrue]
    simp
    rw [if_pos ⟨hr, hmr, htrue⟩, if_pos h8, hacc]
    exact if_pos ⟨hlb, hw, trivial⟩⟩

/-- Control: under a rule at step 3 that never goes on, no attempt passes both tests. -/
theorem never_opens (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (roles : Roles) (J : Piece)
    (X : Piece → NoncePiece) (P : Piece → AttemptPiece) (msg : Bytes) (σ : Sig) :
    ¬ PassesBoth ⟨fun _ _ _ _ _ => False, fun _ => False⟩ H a s piece roles J X P msg σ := fun h => h.1

/-- Control: a run after which one signer has spent the nonce and the other has not does not end in order. -/
theorem half_spent_not_orderly {M : EtaMac} (st : State M) (out : Option Sig) (b : BatchRec) (n : NonceRec) (t : AttemptRec M)
    (more : Log) (h0 : n.spent 0 = false) (h1 : n.spent 1 = true) :
    ¬ Orderly st out ⟨st.batches ++ [b], st.nonces ++ [n], st.attempts ++ [t], more ++ st.log⟩ := by
  rintro ⟨b', n', t', more', e, -, h⟩
  have en : n = n' := by
    have := congrArg State.nonces e
    simpa using this
  subst en
  rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
  · simp [h 1] at h1
  · simp [h 0] at h0
  · simp [h 0] at h0

/-- Control: a run in which `E₂` sent its release and `E₁` output nothing does not end in order. -/
theorem step5_abort_not_orderly {M : EtaMac} (st : State M) (b : BatchRec) (n : NonceRec) (t : AttemptRec M)
    (more : Log) (m : Msg4) (h1 : n.spent 1 = true) (h4 : t.sent4 = some (some m)) :
    ¬ Orderly st none ⟨st.batches ++ [b], st.nonces ++ [n], st.attempts ++ [t], more ++ st.log⟩ := by
  rintro ⟨b', n', t', more', e, -, h⟩
  have en : n = n' := by simpa using congrArg State.nonces e
  have et : t = t' := by simpa using congrArg State.attempts e
  subst en; subst et
  rcases h with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · simp [h 1] at h1
  · simp [h4] at h
  · exact h rfl

/-- Control: both ends of an abort fail `Orderly`. -/
theorem aborts_not_orderly {M : EtaMac} (st : State M) (b : BatchRec) (n : NonceRec) (t : AttemptRec M) (more : Log)
    (h1 : n.spent 1 = true) :
    (n.spent 0 = false → ∀ out, ¬ Orderly st out ⟨st.batches ++ [b], st.nonces ++ [n], st.attempts ++ [t], more ++ st.log⟩) ∧
      ∀ m, t.sent4 = some (some m) → ¬ Orderly st none ⟨st.batches ++ [b], st.nonces ++ [n], st.attempts ++ [t], more ++ st.log⟩ :=
  ⟨fun h0 out => half_spent_not_orderly st out b n t more h0 h1, fun m h4 => step5_abort_not_orderly st b n t more m h1 h4⟩
end Nunatak.Protocol.Witness
