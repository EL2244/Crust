import Refine.MoulinHelped.Core.Proof.Encode.Decode
import Refine.MoulinHelped.Proof.Short.State
import Refine.MoulinHelped.Proof.Sign.Round2
import Refine.MoulinHelped.Proof.Sign.Signature
open Common MoulinHelped
/-! # The signatures of a four-round phase, and the own share -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
open Refine.Helped.Sign
variable {G : Setup} {X : Tables} {role : Role} {b : moulin_helped.deposit.Ready} {H : Here G} {keep o : OutputShares} {p : ReadyBatch} {pub : ℕ → ℕ → Fq}
  {ts l : List ℕ} {w : MoulinMajority.Vals} {pick : ℕ → Option Pick}

theorem own_added {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {L : Laws I m} {u v : Slice F} {n : ℕ} {x y : ℕ → ZMod m} (hu : Tags.Holds L u.val n x)
    (hv : Tags.Holds L v.val n y) : moulin_helped.coordinator.add I u v ⦃ r => Tags.Holds L r.val n fun k => x k + y k ⦄ := by
  unfold moulin_helped.coordinator.add moulin_helped.coordinator.add_loop
  refine index_loop _ (fun i (r : Slice F) => Tags.Holds L r.val n fun k => if k < i then x k + y k else x k) _ _ _ _ (by simp)
    (hu.congr fun _ _ => by simp) ?_ ?_
  · intro i it it' r hi e J
    have hi : i.val < n := by simpa [hu.1] using hi
    simp only [moulin_helped.coordinator.add_loop.body, e, bind_tc_ok]
    refine spec_bind (Short.slice_at J i hi) fun a ⟨ga, ea⟩ => spec_bind (Short.slice_at hv i hi) fun c ⟨gc, ec⟩ =>
      spec_bind (L.add a c ga gc) fun d ⟨gd, ed⟩ => ?_
    have := J.1
    step as ⟨r', er⟩
    refine ⟨_, rfl, ?_⟩
    rw [er, Slice.set_val_eq]
    refine Short.holds_set J ⟨gd, by rw [ed, ea, ec]; simp⟩ fun j _ c => ?_
    simp only [show j < i.val + 1 ↔ j < i.val by omega]
  · intro it it' r e J
    simp only [moulin_helped.coordinator.add_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J.congr fun k hk => if_pos (by simpa [hu.1] using hk)⟩
/-- The signatures on the sums of the last round, read as integers below P and taken mod q. -/
theorem brief_signatures (hb : Loaded role b.batch H keep p) {s : moulin_helped.short.Short}
    (hl : List.Forall₂ (Short.LiveOne role H.l.task keep o pub p ts w pick) s.live.val l) (h32 : l.length ≤ 32) {sums : Slice U64} {z : ℕ → Moulin.Fp}
    (hz : Tags.Holds fpLaws sums.val (1280 * l.length) z) : moulin_helped.short.Short.signatures (X := X.ext) s b sums ⦃ r =>
      owned r.val = l.zipIdx.filterMap fun (τ, i) => (Short.digits p ts w τ).bind fun P => (pick τ).bind fun y =>
        sigOf X.core.H p (bytes s.mu.val) P y fun k => ((z (1280 * i + k)).val : Fq) + pub τ k ⦄ := by
  generalize hF : (fun ((τ, i) : ℕ × ℕ) => (Short.digits p ts w τ).bind fun P => (pick τ).bind fun y =>
    sigOf X.core.H p (bytes s.mu.val) P y fun k => ((z (1280 * i + k)).val : Fq) + pub τ k) = F
  have ll := hl.length_eq
  unfold moulin_helped.short.Short.signatures moulin_helped.short.Short.signatures_loop0
  refine index_loop _ (fun i (v : alloc.vec.Vec (alloc.vec.Vec U8)) => v.val.length ≤ i ∧ owned v.val = (l.zipIdx.take i).filterMap F) _ _ _ _
    (by simp) ⟨le_rfl, rfl⟩ ?_ ?_
  · rintro i it it' v hi e ⟨J0, J⟩
    have hi : i.val < l.length := by simpa [ll] using hi
    simp only [moulin_helped.short.Short.signatures_loop0.body, e, bind_tc_ok, Steer.LEN_L_eq]
    obtain ⟨_, hx⟩ := rel_get hl hi
    step as ⟨x, ex⟩
    rw [← ex] at hx
    obtain ⟨y, P, eP, ey, hp, -⟩ := hx.pick
    refine spec_bind (Pₘ := fun u : alloc.vec.Vec U32 => Tags.Holds fqLaws u.val 1280 fun k => ((z (1280 * i.val + k)).val : Fq)) ?_ fun u hu => ?_
    · unfold moulin_helped.short.Short.signatures_loop0_loop0
      refine index_loop _ (fun k (u : alloc.vec.Vec U32) => Tags.Holds fqLaws u.val k fun k => ((z (1280 * i.val + k)).val : Fq)) _ _ _ _ (by simp)
        (Tags.holds_nil _) ?_ ?_
      · intro k it it' u hk e J
        have hk : k.val < 1280 := by simpa using hk
        simp only [moulin_helped.short.Short.signatures_loop0_loop0.body, e, bind_tc_ok, Steer.LEN_L_eq]
        step as ⟨a, ea⟩
        step as ⟨c, ec⟩
        refine spec_bind (Short.slice_at hz c (by nlinarith)) fun f ⟨gf, ef⟩ => ?_
        simp only [field.Fp.value, bind_tc_ok]
        refine spec_bind (fq_reduce_spec' f) fun d ⟨gd, ed⟩ => ?_
        have := J.1
        step as ⟨u', eu⟩
        refine ⟨_, rfl, eu ▸ J.push ⟨gd, ed.trans ?_⟩⟩
        rw [show 1280 * i.val + k.val = c.val by omega, ← ef]
        exact congrArg _ (ZMod.val_natCast_of_lt gf).symm
      · intro it it' u e J
        simp only [moulin_helped.short.Short.signatures_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa using J⟩
    refine spec_bind (signature_spec (X := X.ext) hb s.mu hp hx.attempt (Short.holds_q.1 (Short.deref hu))) fun r er => ?_
    have eF : F (l[i.val], i.val) = r.map (bytes ·.val) := by rw [← hF, er]; dsimp only; rw [eP, ey, Option.bind_some, Option.bind_some, show X.ext.H = X.core.H from rfl]
    have st : l.zipIdx.take (i.val + 1) = l.zipIdx.take i.val ++ [(l[i.val], i.val)] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
    cases r with
    | none => exact (spec_ok _).2 ⟨_, rfl, by omega, by rw [st, List.filterMap_append, ← J]; simp [eF]⟩
    | some g =>
      refine spec_bind (alloc.vec.Vec.push_spec v g (by have := usize_big; omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, by rw [ev, List.length_append]; exact Nat.succ_le_succ J0, ?_⟩
      rw [st, List.filterMap_append, ← J, ev]; simp [eF, owned]
  · rintro it it' v e ⟨-, J⟩
    simp only [moulin_helped.short.Short.signatures_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at J⟩
end Refine.Helped.Coordinator
