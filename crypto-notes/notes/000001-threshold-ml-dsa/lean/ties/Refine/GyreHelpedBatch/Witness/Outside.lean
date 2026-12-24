import Refine.GyreHelpedBatch.Statement.Links
import Refine.GyreHelpedBatch.Proof.Hash
/-! # The premise on outside calls can be met -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

/-- A vector of 1,568 bytes. -/
def long (x : Bytes) : alloc.vec.Vec U8 := ⟨(arr 1568#usize (fix _ x)).to_slice⟩
/-- Calls that compute the KEM `K`. -/
def calls (K : Kem) : KemCalls where
  key s := ok (long (K.key (bytes s.val)))
  encapsulate e c := ok ((K.enc (bytes e.val) (bytes c.val)).map fun x => (long x.1, arr 32#usize (fix _ x.2)))
  decapsulate s c := ok ((K.dec (bytes s.val) (bytes c.val)).map fun x => arr 32#usize (fix _ x))
theorem outside_of [Wide] {X : Streams} {O K raw} (h : Draws X O) (hp : PoursOut X raw) (hk : kemOf X = calls K) : Outside X O K raw := by
  have v (x : Bytes) (h : x.length = 1568) : bytes (long x).val = x := by
    rw [long, vec_mk_val, to_slice_val, bytes_arr]; exact ofFn_fix _ _ h
  have a (x : Bytes) (h : x.length = 32) : bytes (arr 32#usize (fix _ x)).val = x := by
    rw [bytes_arr]; exact ofFn_fix _ _ h
  refine ⟨h, fun l p hi => ?_, fun s => ?_, fun e c => ?_, fun s c => ?_⟩
  · obtain ⟨At, h0, hs⟩ := hp l p hi
    exact spec_mono h0 fun s g => ⟨fun n s => At s n, g, fun n s out g => spec_mono (hs s n out g) fun ⟨_, _⟩ r => ⟨r.2, r.1.trans
      (List.ext_getElem (by simp [Mldsa.read]) fun i _ _ => by simp [Mldsa.read])⟩⟩
  · rw [show X.kem_key = (calls K).key from congrArg (·.key) hk]
    exact (spec_ok _).2 (v _ (K.key_length _))
  · rw [show X.encapsulate = (calls K).encapsulate from congrArg (·.encapsulate) hk]
    refine (spec_ok _).2 ?_
    cases e' : K.enc (bytes e.val) (bytes c.val) with
    | none => rfl
    | some x => simp only [Option.map_some, v _ (K.enc_length _ _ x e'), a _ (K.enc_secret _ _ x e')]
  · rw [show X.decapsulate = (calls K).decapsulate from congrArg (·.decapsulate) hk]
    refine (spec_ok _).2 ?_
    cases e' : K.dec (bytes s.val) (bytes c.val) with
    | none => rfl
    | some x => simp only [Option.map_some, a _ (K.dec_secret _ _ x e')]

namespace Witness
/-- Any oracles, KEM and bytes of streams are computed by some outside calls. -/
theorem any_outside (w : Wide) (O : Oracles) (K : Kem) (raw : Bytes → List Bytes → ℕ → Fin 256) : ∃ X, Outside X O K raw := by
  obtain ⟨X, h, hp, hk⟩ := anyDraws O raw (calls K)
  exact ⟨X, outside_of h hp hk⟩
/-- The calls of `hash.rs` meet the premise with any KEM, if no stream of cSHAKE256 runs out of values below `q`. -/
theorem real_outside (w : Wide) (more : ∀ l p n, ∃ t, n ≤ (Mldsa.accepted (stream l p) t).length) :
    ∃ O, ∀ K : Kem, ∃ C, Outside (real C) O K stream := by
  obtain ⟨O, h, _⟩ := realDraws.2 more
  exact ⟨O, fun K => ⟨calls K, outside_of (h _) (realDraws.1 _) rfl⟩⟩
/-- Some KEM has the stated lengths, and it encapsulates and opens. -/
theorem some_kem : ∃ K : Kem, ∀ e c, ∃ x ∈ K.enc e c, ∀ s, K.dec s x.1 = some x.2 :=
  ⟨⟨fun _ => List.replicate 1568 0, fun _ _ => some (List.replicate 1568 0, List.replicate 32 0), fun _ _ => some (List.replicate 32 0),
    fun _ => List.length_replicate, fun _ _ _ h => by cases h; exact List.length_replicate,
    fun _ _ _ h => by cases h; exact List.length_replicate, fun _ _ _ h => by cases h; exact List.length_replicate⟩,
    fun _ _ => ⟨_, rfl, fun _ => rfl⟩⟩
end Witness
end Refine.GyreHelpedBatch
