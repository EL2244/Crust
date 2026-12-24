import Refine.MoulinBlock.Proof.Engine.Loops
import Refine.MoulinBlock.Proof.Engine.Codes
import Refine.MoulinUnaided.Proof.Engine.Crs
import Refine.MoulinUnaided.Proof.Engine.Expand
import Refine.MoulinUnaided.Proof.Engine.HoldsOps
import Refine.MoulinBlock.Proof.Engine.Params
/-! # The reference string that a block reads -/
noncomputable section
namespace Refine.MoulinBlock.Engine
export Refine.MoulinUnaided.Engine (HasKey find_spec holds_iff in_elem)
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
variable [X : Ext]

theorem strings : Strings := by
  intro H hH c h G P D hP hs
  have s16 : Stride 16 := .inr (.inl rfl)
  obtain ⟨n, hn, en⟩ := spec_imp_exists hP.laid.sizes.1
  refine spec_mono (holds_iff c _ _ hn) fun b hb yes => ?_
  obtain ⟨many, keys⟩ := hb.1 yes
  refine ⟨fun k hk => ?_, by simp only [hs, strOf]; exact h.ka, by simp only [hs, strOf]; exact h.ca, by simp only [hs, strOf]; exact h.cb, by simp only [hs, strOf]; exact h.cm,
    Residues.eq h.ae fun i hi => coefs_eq s16 (n := 36) (fun k hk => ?_) hi,
    by simp only [hs, strOf, crsElem]; exact ⟨fun _ _ => in_elem s16 _ _, fun _ _ _ => in_elem s16 _ _⟩, fun i hi x ex => ?_⟩
  · have lt : k.val < c.a.val.length := by have : k.val < D.L.cts := by simpa [Scene.cts] using hk
                                           omega
    exact ⟨_, List.getElem?_eq_getElem lt, by simp only [hs, strOf]; exact h.a k _ (List.getElem?_eq_getElem lt)⟩
  · rw [hs, nth, nth, dif_pos (show k / 6 < 6 by omega), dif_pos (show k % 6 < 6 by omega)]; simp only [strOf]
  · have : x.val ∈ nats P.s.parties.val := by
      rw [hP.parties.1, ex]; exact List.mem_map_of_mem (((signers_facts D).2.2 i).2 hi)
    obtain ⟨y, hy, ey⟩ := List.mem_map.1 this
    have has : HasKey c P.s.seed x.val := ey ▸ keys y (by simpa using hy)
    have cast : (UScalar.cast .U16 x).val = x.val := by scalar_tac
    unfold crs.Crs.escrow
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (find_spec c _ _) fun r ⟨_, h2, h3⟩ => ?_
    have lt := h3 (cast ▸ has)
    obtain ⟨e1, e2⟩ := h2 _ (List.getElem?_eq_getElem lt)
    step as ⟨k, ek⟩
    have := h.keys k (ek ▸ List.getElem_mem lt)
    rw [ek, e1, e2, cast, ex, ← ek] at this
    refine Residues.eq this fun j hj => coefs_eq s16 (n := 192) (fun k hk => ?_) hj
    rw [hs, nth, nth, dif_pos (show k / 6 < 32 by omega), dif_pos (show k % 6 < 6 by omega)]; simp only [strOf]
end Refine.MoulinBlock.Engine
