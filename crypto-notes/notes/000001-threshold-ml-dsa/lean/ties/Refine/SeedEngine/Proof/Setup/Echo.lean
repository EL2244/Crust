import Refine.SeedEngine.Proof.Setup.Echo.Take
import Refine.SeedEngine.Proof.Setup.Echo.Macs
/-! # The set-up: the keys that a holder gets, and the echo -/
noncomputable section
namespace Refine.SeedEngine.Proof.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Common (Bytes)
open Refine.Mldsa (Gives Took read)
open Echo

theorem echo_spec (W : Words64) {s h} (H : Is s h) (b : Slice U8) :
    setup.Setup.echo s b ⦃ r s' => Gave r s' (h.echo (bytes b.val)) ⦄ := by
  have hn := H.keys.n
  have hm := H.keys.me
  have hb := H.keys.n_le
  have := usize_big
  have cl : (core.clone.CloneallocvecVec core.clone.CloneUsize).clone (alloc.vec.Vec.new Usize) = ok (alloc.vec.Vec.new Usize) := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := (alloc.vec.Vec.new Usize).slice)
      fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← h]
  unfold setup.Setup.echo
  step with count_spec W H as ⟨c, hc⟩
  step as ⟨fr, hf, _⟩
  step with sort_spec W H c hc fr (hn ▸ hf) as ⟨fr', tot, S⟩
  rw [hc] at S
  have ht : tot.val = total h.n h.me (due h) := by rw [S.2.2.1]; simp only [got_all]; rfl
  split
  · rename_i d
    have d : (bytes b.val).length ≠ total h.n h.me (due h) := by rw [← ht]; simpa [UScalar.eq_equiv] using d
    rw [show h.echo (bytes b.val) = .error .Malformed from if_pos d]
    exact (spec_ok _).2 rfl
  · rename_i d
    have d : b.val.length = total h.n h.me (due h) := by rw [← ht]; simpa [UScalar.eq_equiv] using d
    step with open_spec H b d fr' S _ _ hn hm as ⟨s1, H1⟩
    step as ⟨z, hz⟩
    step with hashes_spec W H1 c hc z (by rw [hz]; rfl) as ⟨s2, z', e2, Z⟩
    subst e2
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨o, ho, _⟩
    step with macs_spec H1 _ _ c hn hm hc z' Z o (by rw [ho, List.length_replicate, hi2, hi1, hn]) as ⟨s3, o', H3, eo⟩
    rw [Holder.echo, if_neg (by rw [bytes_length]; exact not_not.2 d)]
    exact ⟨o', rfl, H3, eo⟩

end Refine.SeedEngine.Proof.Setup
