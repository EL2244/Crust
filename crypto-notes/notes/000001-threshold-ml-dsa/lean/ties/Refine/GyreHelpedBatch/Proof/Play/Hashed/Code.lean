import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeJoin
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeBegin
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeBeginRound
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeRound
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeHand
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeTake
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeTakeNonce
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeSignRounds
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeQuery
/-! # The code against the game between -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene}

theorem code_steps [Wide] (c : Scene) (D : Lot c) : (q : Query c) → (∀ mv h, q ≠ .inl ⟨.model mv, h⟩) → Step D q
  | .inr z, _ => query_step D z
  | .inl ⟨.model mv, h⟩, no => absurd rfl (no mv h)
  | .inl ⟨.start j r t, h⟩, _ => begin_start D j r t h
  | .inl ⟨.round n b, h⟩, _ => fun _ _ k _ _ _ _ _ _ m go nb =>
    if hs : ∃ e, k.procs n = some e ∧ Small b ∧ e.y.stage = .running then
      let ⟨_, h1, h2, h3⟩ := hs; round_running m h1 h3 h2 go nb
    else begin_round D n b h m go nb fun e h1 h2 h3 => hs ⟨e, h1, h2, h3⟩
  | .inl ⟨.handOff n b, h⟩, _ => hand_step D n b h
  | .inl ⟨.enrol i r, h⟩, _ => take_enrol D i r h
  | .inl ⟨.nonce i r, h⟩, _ => take_nonce D i r h
  | .inl ⟨.take i r b, h⟩, _ => take_step D i r b h
  | .inl ⟨.round1 i r msg b, h⟩, _ => sign_one' D i r msg b h
  | .inl ⟨.round2 i r b, h⟩, _ => sign_two' D i r b h
  | .inl ⟨.round3 i r b, h⟩, _ => sign_three' D i r b h
/-- Each request keeps the book tied to the record, with no bad event. -/
theorem mirror_step [Wide] {D : Lot c} {τ ω k B t q v k' B' t'} (m : Mirror D ω k t B)
    (go : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') (nb : ¬ t'.bad) : Mirror D ω k' t' B' := by
  by_cases h : ∃ mv h, q = .inl ⟨.model mv, h⟩
  · obtain ⟨mv, hq, rfl⟩ := h; exact (key_step m go nb).1
  · exact (code_steps c D q (fun mv hq e => h ⟨mv, hq, e⟩) _ _ _ _ _ _ _ _ _ m go nb).1
theorem codeMid : CodeMid := codeMid_of code_steps
end Refine.GyreHelpedBatch.Play.Hashed
