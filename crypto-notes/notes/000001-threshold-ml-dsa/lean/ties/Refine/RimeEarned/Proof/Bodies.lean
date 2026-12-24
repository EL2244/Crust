import Refine.RimeEarned.Proof.Bodies.Wide
import Refine.RimeEarned.Proof.Bodies.Verifies
import Refine.RimeCappedLevers.Proof.Math.Rime
/-! # The bodies meet their laws, and an assembled signature verifies -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Fips204 Refine.Mldsa Rust Wide RimeCappedLevers.Body

theorem Wide.labelled_body (l y out : Slice U8) (h : l.val ≠ []) (hl : l.length < 64) : rime_earned_hash.capped.hash.labelled l y out
    ⦃ r => bytes r.val = RimeCapped.first (Keccak.cshake256 (bytes l.val) (bytes y.val)) out.length ⦄ := by
  unfold rime_earned_hash.capped.hash.labelled
  step with labelled_spec l h (by have : l.val.length < 64 := hl; omega) as ⟨x, hx⟩
  step with with_spec x y hx as ⟨x1, h1⟩
  step with finish_spec x1 h1 as ⟨s, hs⟩
  step with squeeze_spec s out hs as ⟨t, o, _, ho, _⟩
  rw [ho, first_eq, labelled_eq _ _ (by simpa [← bytes_nil] using h)]
theorem bodies_all : Bodies := by
  intro X φ h
  have : rime_hash.Ext := { X.toExt with }
  refine @Computes.mk (bodies X) _ (fun y o => ?_) labelled_body (fun k p s l o hh _ => ?_)
    (fun k => ?_) (fun k c m r _ => ?_) (fun vk c m s => ?_) h.ek h.valid h.enc h.dec
    group_body piece_body group_key_body noise_body sub_seed_body sub_seed64_body run_body draw_body coin_commitment_body
    contribution_body keygen_mask_body seal_body description_body entry_body key_identifier_body pair_body seed_digest_body
    opening_body salt_body view_body
  · exact shake256_body y o
  · show (do
      let w ← rime_hash.hash.f k p s (Slice.len o) l
      core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 136#usize core.marker.CopyU8) o (alloc.vec.Vec.deref w)) ⦃ _ ⦄
    refine spec_bind (f_body k p s (Slice.len o) l (by simpa using hh)) fun w hw => ?_
    have lw : w.val.length = o.val.length := by simpa using congrArg List.length hw
    step as ⟨r, hr⟩
    · simpa using lw.symm
    have := congrArg (List.map List.ofFn) hw
    rw [List.map_map, List.map_map] at this
    rw [hr, deref_val]
    have e : w.val.map (fun b => bytes b.val) = w.val.map (List.ofFn ∘ fun b => fixed 136 b.val) :=
      List.map_congr_left fun b _ => by rw [Function.comp_apply, ofFn_fixed 136 b.val (by simp)]
    rw [e, this]
    refine List.map_congr_left fun m _ => ?_
    rw [RimeCapped.Fns.block, first_eq, Refine.Mldsa.read]
    simp only [standard, le_one, zero_add, Function.comp, List.cons_append, List.nil_append]
  · refine spec_mono (identity_body k) fun r hr => ⟨?_, hr⟩
    show r.val.length ≤ 2592
    rw [← bytes_length, hr]
    cases e : keyGen ml87 real used (bytes k.val) with
    | none => simp
    | some y => exact ((Fips204.Main.correct ml87 (by simp [Stock]) real used y.1 y.2).1 _ e).1.le
  · refine spec_mono (sign_body k c m r) fun x hx => ⟨fun s hs => ?_, hx⟩
    rw [Option.mem_def.1 hs, Option.map_some] at hx
    obtain ⟨y, ek, e⟩ := Option.bind_eq_some_iff.1 hx.symm
    replace e := (Option.ite_none_right_eq_some.1 e).2
    have c1 := Fips204.Main.correct ml87 (by simp [Stock]) real used y.1 y.2
    have c2 := c1.1 _ ek
    simpa using (accepted_lengths ((c1.2 c2.2.1 c2.2.2 _ _ _ [] _).2.2.1 (Option.join_eq_some_iff.1 e))).2
  · refine spec_mono (verify_body vk c m s) fun r hr => ?_
    exact Bool.eq_iff_iff.2 (hr.trans decide_eq_true_iff.symm)
theorem verified_all : Verified := Verifies.verified
theorem assembles_all : Assembles := by
  intro φ g ⟨hρ, lk, hA, htr⟩ ψ ctx msg U a I y z sig hc hy hs
  have hP : Stock g.ρ.P := by rcases (rows_sizes _ hρ).format with e | e <;> simp [e, Stock]
  exact Verifies.assembled (φ := ψ) rfl hP lk (by simpa [pkDecode, part] using hA) htr hc hy hs
end Refine.RimeEarned
