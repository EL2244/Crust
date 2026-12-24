import Refine.GlazeLasting.Proof.Argue.Tossed.Setup
import Refine.GlazeJoined.Proof.Ntt
import Refine.GlazeLasting.Proof.Argue.Tossed.Cap.Room
/-! # The cap of a tree, and the least counter -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

theorem work_spec (w64 : Words64) (lab : Slice U8) (step : String) (hl : bytes lab.val = Glaze.label step ∧ 0 < lab.length ∧ lab.length < 32) (d : Digest)
    (bits : U32) (hb : bits.val < 32) (n : U32) (hn : n.val = 2 ^ 24) : tree.work lab d bits n ⦃ o => o.map (·.val) =
      leastOf fun i => Works (cshake step (bytes d.val ++ eight i)) bits.val ⦄ := Tree.work_run lab step hl d bits hb n hn
theorem cap_spec (w64 : Words64) {p S} (f : Fine S) (h : SizesAre p S) (c : Slice U8) (hc : c.length ≤ 130) (polys : Slice Fps) (Q : List (List F))
    (hq : Rows polys.val Q) (hs : Glaze.Argument.Sized Q (S.lines + S.tests) S.span) : tree.cap p c polys ⦃ r => List.Forall₂ Padded r.val
      ((List.range 256).map (grown cshake S (fun i => treeLeaf cshake S (bytes c.val) i (Q.map (eval · (point 13 i)))) 5)) ⦄ := by
  refine spec_mono (Tree.cap_run w64 f h c hc polys Q hq hs) fun r ⟨h1, h2⟩ => List.forall₂_iff_get.2 ⟨by simpa using h1, fun i l1 l2 => ?_⟩
  simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_range, getElem!_pos r.val i l1] using h2 i (h1 ▸ l1)

end Refine.GlazeLasting.Argue.Tossed
