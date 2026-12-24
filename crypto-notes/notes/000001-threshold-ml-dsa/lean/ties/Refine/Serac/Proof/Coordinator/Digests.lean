import Refine.Serac.Proof.Coordinator.Lists
import Refine.SeedEngine.Proof.Keys.Pair
import Refine.Serac.Proof.View
/-! # The digests that the coordinator forms -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Refine.SeedEngine.Proof

theorem shl_rule (k : I32) (h : 0 ≤ k.val) (h' : k.val < 64) : (1#u64 <<< k : Result U64) ⦃ _ => True ⦄ := by step
theorem view_spec (L : view.Limits) (g : Array U8 64#usize) (k : Usize) (h : Array U8 64#usize) :
    sign.first L g k h ⦃ r => bytes r.val = first (bytes g.val) k.val (bytes h.val) ⦄ := by
  unfold sign.first rule.MESSAGE view.Limits.holds
  simp only [lift, bind_tc_ok]
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [bind_tc_ok, if_true]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, first, le_cast k]
  simp [joined, Rust.parts, bytes]
theorem reply_spec (L : view.Limits) (d : Array U8 64#usize) (reply : Slice U8) :
    sign.next L d reply ⦃ r => bytes r.val = next (bytes d.val) (bytes reply.val) ⦄ := by
  unfold sign.next rule.VIEW view.Limits.holds
  simp only [lift, bind_tc_ok]
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [bind_tc_ok, if_true]
  step as ⟨i, hi⟩
  step as ⟨s, hs, _⟩
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, next]
  simp [joined, Rust.parts, hs, hi]
theorem kit_spec (L : view.Limits) (d : Array U8 64#usize) (κ : order.Name) :
    sign.named L d κ ⦃ r => bytes r.val = withKit (bytes d.val) (nameId κ) ⦄ := by
  unfold sign.named rule.KIT_NAME view.Limits.holds
  simp only [lift, bind_tc_ok]
  refine spec_bind (shl_rule _ (by decide) (by decide)) fun _ _ => ?_
  simp only [if_true]
  refine spec_mono (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  rw [hr, withKit]
  simp [joined, Rust.parts, u16_to_le, le_mod2, nameId]
theorem message_spec (g : key.Group) (ctx M : Slice U8) : party.digests g ctx M ⦃ r => (r.isSome ↔ ctx.val.length ≤ 255) ∧ ∀ x ∈ r,
    bytes x.1.val = digest "serac/message" (le 1 0 ++ le 1 (bytes ctx.val).length ++ bytes ctx.val ++ bytes M.val) ∧
    mldsa.hash.mu g.tr ctx M = ok (some x.2) ⦄ := by
  unfold party.digests
  obtain ⟨o, eo, h1, -⟩ := spec_imp_exists (Mldsa.mu_spec g.tr ctx M)
  rw [eo, bind_tc_ok]
  rcases o with _ | mu
  · simpa using h1
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, lift, bind_tc_ok]
  refine spec_bind (digest_spec _ _ (by constructor <;> decide +kernel)) fun r hr => (spec_ok _).2 ⟨by simpa using h1, ?_⟩
  rintro _ ⟨⟩
  refine ⟨?_, rfl⟩
  rw [hr, bytes_length, show ctx.val.length = (Slice.len ctx).val by simp, le_cast]
  simp [joined, Rust.parts, bytes]
  rfl

end Refine.Serac.Proof.Coord
