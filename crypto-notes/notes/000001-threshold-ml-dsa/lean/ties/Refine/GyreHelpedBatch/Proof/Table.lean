import Refine.GyreHelpedBatch.Statement.Deal
import Refine.GyreHelped.Proof.Digits
/-! # One table of streams -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

variable (O : Oracles) {g : Geometry} (K : Fin g.M → Fin g.M → Bytes) (rid : Bytes) (ph : ℕ)
theorem table_out (me j x) : streams O me (K me) rid ph me j x = table O K rid ph me j x := by simp [streams, table, streamInput]
theorem table_in (sym : ∀ i j, K i j = K j i) (me i x) : streams O me (K me) rid ph i me x = table O K rid ph i me x := by
  unfold streams table streamInput; split
  · next h => subst h; rfl
  · rw [sym]
theorem table_one (sym : ∀ i j, K i j = K j i) (c : Deal.Count) (me : Fin g.M) (got : Fin g.M → List Fq) :
    Deal.sent g c (streams O me (K me) rid ph) me = Deal.sent g c (table O K rid ph) me ∧
    Deal.tape g (streams O me (K me) rid ph) got me = Deal.tape g (table O K rid ph) got me ∧
    Deal.covers g c (streams O me (K me) rid ph) got me = Deal.covers g c (table O K rid ph) got me := by
  have r (u) : Deal.randomPoly g (streams O me (K me) rid ph) me u = Deal.randomPoly g (table O K rid ph) me u := by
    simp only [Deal.randomPoly, table_out]
  have v (u) : Deal.coverPoly g (streams O me (K me) rid ph) me u = Deal.coverPoly g (table O K rid ph) me u := by
    simp only [Deal.coverPoly, table_out]
  refine ⟨funext fun j => by simp only [Deal.sent, r, v, table_out], ?_, ?_⟩
  · unfold Deal.tape; congr 1; funext i u
    unfold Deal.takenRandom
    by_cases h : i = me
    · subst h; simp only [if_true, r]
    · simp only [if_neg h, table_in O K rid ph sym]
  · unfold Deal.covers; congr 1; funext i u
    unfold Deal.takenCover
    by_cases h : i = me
    · subst h; simp only [if_true, v]
    · simp only [if_neg h, table_in O K rid ph sym]
theorem oneTable_holds : OneTable := by
  refine ⟨fun O g K rid ph sym c me got => table_one O K rid ph sym c me got, fun k k' r r' p p' u u' i i' j j' h8 h32 e => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h8 h32
  simp only [streamInput, List.cons.injEq, and_true] at e ⊢
  obtain ⟨e1, e2, ⟨e3, e4⟩, e5, e6⟩ := e
  have b {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : Fin.ofNat 256 a = .ofNat 256 b) : a = b := by
    have := congrArg Fin.val h
    simp only [Fin.val_ofNat] at this; omega
  exact ⟨e1, e2, b h8.1 h8.2.1 e3, b h8.2.2.1 h8.2.2.2 e4, le_inj (by omega) (by omega) e5, le_inj (by omega) (by omega) e6⟩
end Refine.GyreHelpedBatch
