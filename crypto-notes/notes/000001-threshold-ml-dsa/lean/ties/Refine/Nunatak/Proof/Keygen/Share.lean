import Refine.Nunatak.Proof.Keygen.Run
import Rust.Std.Spec
/-! # From a share to a party of signing -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

theorem clone_words (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem clone_parts (a : Std.Array (alloc.vec.Vec U32) 3#usize) :
    core.array.CloneArray.clone (core.clone.CloneallocvecVec core.clone.CloneU32) a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists 
    (core.array.CloneArray.clone_spec (core.clone.CloneallocvecVec core.clone.CloneU32) a fun v _ => clone_words v)
  exact e
theorem shares [nunatak.Ext] (B : ∀ O K p, Begins O K p) (H : Hashes) : Shares H := by
  intro O K y st sh N hy hK hN hM
  unfold nunatak.party.Party.from_share
  simp only [clone_parts, clone_words, vec_clone, bind_tc_ok]
  obtain ⟨ka, kt, kp⟩ := hK
  refine spec_bind ((B O K st.me).new y.party y.keys y.s1 y.s2 y.pk y.t0 N _ hy.party
    (fun J hJ => ⟨(kp J hJ).1 ▸ (hy.pieces J hJ).1, (kp J hJ).2 ▸ hy.keys J⟩) (by rw [kt, ka]; exact hy.key.2.1)
    (kt ▸ hy.key.2.2) (by rw [ka]; exact hy.key.1) hN hM rfl) ?_
  rintro (_ | x) ⟨h1, h2⟩
  · simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    exact ⟨h1.trans (by rw [hy.missing.1, hy.missing.2.1]; simp), fun _ h => nomatch h⟩
  · simp only [branch_some, bind_tc_ok, spec_ok]
    obtain ⟨t, a, b, c⟩ := h2 x rfl
    refine ⟨h1.trans (by rw [hy.missing.1, hy.missing.2.1]; simp), ?_⟩
    rintro _ ⟨⟩
    refine ⟨⟨{ t.1 with session := ?_ }, t.2⟩, a, rfl, rfl, b, c⟩
    have := t.1.session
    revert this
    rw [hN]
    dsimp only
    cases x.signing <;> exact id

end Refine.Nunatak.Keygen
