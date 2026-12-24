import Refine.GlazeLasting.Statement.Bodies
import Refine.GlazeJoined.Proof.Sign.Base
/-! # The five strings of the tossed form -/
noncomputable section
namespace Refine.GlazeLasting.Tossed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined_tossed
open Glaze (cshake digest Named)
open GlazeJoined (zeros)
open GlazeJoined.Sign (array_to)

theorem SHORT_val : tossed.SHORT.val = 48 := by simp [tossed.SHORT, form.TOSSED_BLOCK, form.NARROW_BLOCK]
theorem named (l : String) (h : l ∈ ["glaze-tossed/early-commit", "glaze-tossed/early"]) : Named (Rust.toStr l) l := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
theorem digest_spec {s l} (h : Named s l) (x : Slice (Slice U8)) (hx : ∀ b ∈ x.val, b.length < 2 ^ 61) :
    wire.digest s x ⦃ r => bytes r.val = digest cshake l (parts x.val) ⦄ := GlazeJoined.Sign.digest_spec h x hx
theorem short_spec (s : Slice U8) (l : String) (hs : bytes s.val = Glaze.label l) (h0 : Glaze.label l ≠ []) (hl : s.length < 2 ^ 30) (c a b : Slice U8)
    (hc : c.length < 2 ^ 32) : tossed.short s c (Array.make 2#usize [a, b]) ⦃ r => bytes r.val = on cshake l (bytes c.val) (bytes a.val ++ bytes b.val) ++ zeros 16 ⦄ := by
  have hS := SHORT_val
  unfold tossed.short
  step with Glaze.Argument.labelled_after s l hs h0 hl as ⟨x, hx⟩
  step with Glaze.Argument.after_string x c hx hc as ⟨x1, h1⟩
  step as ⟨u, eu⟩
  step
  step with Glaze.Argument.after_absorb x1 u h1 as ⟨x2, h2⟩
  step as ⟨v, ev⟩
  step
  step with Glaze.Argument.after_absorb x2 v h2 as ⟨x3, h3⟩
  step with Glaze.Argument.after_finish x3 h3 as ⟨t, ht⟩
  step as ⟨o, back, o1, o2, o3⟩
  step with Mldsa.squeeze_spec t o ht as ⟨t', y, g1, g2, g3⟩
  have ly : y.val.length = 48 := by scalar_tac
  rw [o3, Glaze.Argument.setSlice_zero _ _ (by simp; omega), bytes_append, g2, ly, Glaze.Argument.zeros_drop, on, GlazeJoined.short, show u = a by simpa using eu,
    show v = b by simpa using ev, List.nil_append, List.append_assoc]
  congr 2; scalar_tac

theorem claim : Claim := fun ⟨e1, e2, e3, e4, e5⟩ => by
  have hS := SHORT_val
  refine ⟨fun sid i x hx => ?_, fun g n d x hn hx => ?_, fun c s hc => ?_, fun c b l hc => ?_, fun c h s hc _ _ => ?_⟩
  · rw [e1]; unfold tossed.early_commit
    simp only [lift, bind_tc_ok]
    refine spec_mono (digest_spec (named _ (by simp)) _ (by simp at hx ⊢; omega)) fun r hr => ?_
    simpa [parts, Glaze.two_bytes, earlyCommit] using hr
  · rw [e2]; unfold tossed.early
    simp only [lift, bind_tc_ok]
    refine spec_mono (digest_spec (named _ (by simp)) _ (by simp at hn hx ⊢; omega)) fun r hr => ?_
    simpa [parts, early] using hr
  · rw [e3]; unfold tossed.call_secret
    simp only [lift, bind_tc_ok]
    refine spec_bind (Glaze.Argument.labelled_after _ "glaze-tossed/call-secret" (by rw [to_slice_val]; decide) (by decide) (by simp)) fun x hx => ?_
    step with Glaze.Argument.after_string x c hx hc as ⟨x1, h1⟩
    step with Glaze.Argument.after_string x1 s.to_slice h1 (by simp) as ⟨x2, h2⟩
    step with Mldsa.digest32_spec x2 h2.2 as ⟨y, ey⟩
    rw [GlazeJoined.Sign.zn, spec_ok, ey, Mldsa.labelled_eq _ _ h2.1, callSecret, digest, to_slice_val]
    simp [Mldsa.read, Glaze.stream, Glaze.strings, cshake, List.ofFn_succ]
  · rw [e4]; unfold tossed.half
    simp only [lift, bind_tc_ok]
    refine spec_bind (array_to b _ (by simp [hS])) fun u eu => spec_bind (array_to l _ (by simp [hS])) fun v ev =>
      spec_mono (short_spec _ "glaze-tossed/half" (by rw [to_slice_val]; decide) (by decide) (by simp) c u v hc) fun r hr => ?_
    rw [hr, eu, ev, bytes_take, bytes_take, hS, half]
  · rw [e5]; unfold tossed.node
    simp only [lift, bind_tc_ok]
    refine spec_bind (short_spec _ "glaze-tossed/call-commit" (by rw [to_slice_val]; decide) (by decide) (by simp) c s _ hc) fun m em =>
      spec_bind (array_to m _ (by simp [hS])) fun u eu =>
      spec_mono (short_spec _ "glaze-tossed/node" (by rw [to_slice_val]; decide) (by decide) (by simp) c h u hc) fun r hr => ?_
    rw [hr, eu, bytes_take, em, hS, List.take_left' (by exact Glaze.Argument.read_length ..), node, to_slice_val,
      show bytes (Std.Array.empty U8).val = [] from rfl, List.append_nil]
theorem met : Met := fun X => ⟨{ X with
    tossed_early_commit := tossed.early_commit, tossed_early := tossed.early, tossed_call_secret := tossed.call_secret
    tossed_half := tossed.half, tossed_node := tossed.node }, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

end Refine.GlazeLasting.Tossed
