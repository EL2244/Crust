import Refine.Chain.Witness.Vectors.Check
import Refine.ChainLinks.Witness
/-! # The signatures of one handshake in each form, run in the kernel -/
namespace Refine.ChainLinks.Witness
open Fips204 Fips204.Witness Fips204.Twin Refine.Chain.Witness.Vectors Refine.Mldsa
open _root_.Consensus (ascii)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The seed gives pk, and one of the first three attempts of Sign on M passes. -/
noncomputable def answers (seed pk M : Bytes) : Bool := under seed pk M fun f => loop 5 f (fun _ => true) 3 0
theorem answers_spec {seed pk ns m : Bytes} (h : answers seed pk (framed ns m) = true) :
    ∃ sk, keyGen ml65 real .least seed = some (pk, sk) ∧ (signature .MlDsa65 sk ns m).isSome := by
  obtain ⟨sk, A, f, e, hA, t, hf⟩ := under_spec h
  obtain ⟨x, hx, -⟩ := loop_spec (p := ml65) hf 3 _ t
  obtain ⟨sk', e', s⟩ := Gives.cons (n := 3) ⟨sk, A, x, e, hA, hx, rfl⟩ (.nil h)
  have s := (Fips204.monotone _ _ _ _ _ _ []).2.1 _ _ more _ (s _ (List.mem_singleton.2 rfl))
  beta_reduce at s
  exact ⟨sk', e', by rw [signature, show par .MlDsa65 = ml65 from rfl, s]; rfl⟩

theorem fillA0 : Filled ml65 keyA0 := by rw [filled_iff]; decide +kernel
theorem fillA1 : Filled ml65 keyA1 := by rw [filled_iff]; decide +kernel

/-- The body under stand-ins for the KEM that give zeros. -/
def body (l d : Bytes) : Bytes := l ++ d ++ List.replicate 3402 0
theorem framed_label (b : Fin 256) (label m : Bytes) (n : Fin 256) (h : n.val = label.length + 1) (hn : n.val < 128) :
    framed ([b] ++ label) m = n :: b :: label ++ m := by
  rw [framed, Channels.varint, if_pos (by simpa [← h] using hn)]
  simp [← h]

theorem whole_listener : answers seedA1 keyA1 (18 :: 24 :: ascii "pq-links/listener" ++ body keyA1 keyA0) = true := by
  decide +kernel
theorem whole_dialer : answers seedA0 keyA0 (16 :: 24 :: ascii "pq-links/dialer" ++ body keyA1 keyA0) = true := by
  decide +kernel
theorem named_listener : (labelledT "pq-links/name" keyA1 fun l => labelledT "pq-links/name" keyA0 fun d =>
    answers seedA1 keyA1 (18 :: 23 :: ascii "pq-links/listener" ++ body l d)) = true := by decide +kernel
theorem named_dialer : (labelledT "pq-links/name" keyA1 fun l => labelledT "pq-links/name" keyA0 fun d =>
    answers seedA0 keyA0 (16 :: 23 :: ascii "pq-links/dialer" ++ body l d)) = true := by decide +kernel

end Refine.ChainLinks.Witness
