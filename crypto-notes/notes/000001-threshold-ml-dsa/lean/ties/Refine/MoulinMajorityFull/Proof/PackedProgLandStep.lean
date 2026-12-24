import Refine.MoulinMajorityFull.Proof.PackedProgLandClear
import Refine.MoulinMajorityFull.Proof.PackedProgLandKept
import Refine.MoulinMajorityFull.Proof.PackedProgLandLands
import Refine.MoulinMajorityFull.Proof.PackedProgLandMixed
import Refine.MoulinMajorityFull.Proof.PackedProgLandRoots
open MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem later_step (ht : Ok t) (seat keeps : Bool) (V : Dealt) (to_s to_w clear : Slice field.Fp)
    (flying : alloc.vec.Vec (Usize × Reveal × packed.program.Ends))
    (later : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)) (first : Usize)
    (cc : packed.program.Packed) (mw ms : Prog) (hL : LayoutIs cc.layout t)
    (hw : Prog.Is cc.wide mw ∧ mw.Fine (ptsW t V) ∧ mw.follows = !seat)
    (hs : Prog.Is cc.summed ms ∧ ms.Fine (ptsS t V) ∧ ms.follows = !keeps ∧ ms.dealt false = 0 ∧
      ms.dealt true = (count t true).1)
    (hok : (∀ x ∈ to_s.val, FpOk x) ∧ (∀ x ∈ to_w.val, FpOk x) ∧ ∀ x ∈ clear.val, FpOk x)
    (hseat : seat = false → to_s.val = [])
    (hent : LaterOk t seat to_s.val to_w.val clear.val flying (laterOf later) first.val cc mw ms)
    (it it' : core.ops.range.Range Usize) (j : Usize) (hj : j.val < later.val.length)
    (hnext : Loop.next it = ok (some j, it')) (p : program.Program) (p1 : program.Program) (l : packed.program.Layout) (s : secret.Secret (alloc.vec.Vec field.Fp)) (s1 : secret.Secret (alloc.vec.Vec field.Fq)) (s2 : secret.Secret (alloc.vec.Vec field.Fp)) (i : Usize) (i1 : Usize) (v : alloc.vec.Vec U64) (v1 : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)) (i2 : Usize) (v2 : alloc.vec.Vec (Usize × Reveal × packed.program.Ends)) (i3 : Usize) (v3 : alloc.vec.Vec Reveal) (s3 : secret.Secret (alloc.vec.Vec field.Fp)) (s4 : secret.Secret (alloc.vec.Vec field.Fp)) (w : program.Wires) (v4 : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)) (v5 : alloc.vec.Vec program.Wires) (v6 : alloc.vec.Vec (Usize × alloc.vec.Vec field.Fp)) (v7 : alloc.vec.Vec (secret.Secret (alloc.vec.Vec field.Fp))) (b : Bool)
    (hI : LInv t seat to_s.val to_w.val clear.val flying (laterOf later) first.val cc mw ms j.val (pkOf (p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3, s4, w, v4, v5, v6, v7, b))) :
    packed.program.Packed.receive_loop2.body to_s to_w clear flying later first it p p1 l s s1 s2 i i1 v v1 i2 v2 i3 v3 s3 s4 w v4 v5 v6 v7 b seat ⦃ r =>
      ∃ x : LaSt, r = .cont (it', x) ∧ holdsOf x = seat ∧
        LInv t seat to_s.val to_w.val clear.val flying (laterOf later) first.val cc mw ms (j.val + 1) (pkOfSt x) ⦄ := by
  rcases hk : (later.val[j.val]'hj).1 with _ | _ | m | _ | q | q
  · exact later_roots ht seat keeps V to_s to_w clear flying later first cc mw ms hL hw hs hok hseat hent it it' j hj hnext
      p p1 l s s1 s2 i i1 v v1 i2 v2 i3 v3 s3 s4 w v4 v5 v6 v7 b hI hk
  · exact later_lands ht seat keeps V to_s to_w clear flying later first cc mw ms hL hw hs hok hseat hent it it' j hj hnext
      p p1 l s s1 s2 i i1 v v1 i2 v2 i3 v3 s3 s4 w v4 v5 v6 v7 b hI (.inl hk)
  · exact later_mixed ht seat keeps V to_s to_w clear flying later first cc mw ms hL hw hs hok hseat hent it it' j hj hnext
      p p1 l s s1 s2 i i1 v v1 i2 v2 i3 v3 s3 s4 w v4 v5 v6 v7 b hI ⟨m, hk⟩
  · exact later_lands ht seat keeps V to_s to_w clear flying later first cc mw ms hL hw hs hok hseat hent it it' j hj hnext
      p p1 l s s1 s2 i i1 v v1 i2 v2 i3 v3 s3 s4 w v4 v5 v6 v7 b hI (.inr hk)
  · exact later_kept ht seat keeps V to_s to_w clear flying later first cc mw ms hL hw hs hok hseat hent it it' j hj hnext
      p p1 l s s1 s2 i i1 v v1 i2 v2 i3 v3 s3 s4 w v4 v5 v6 v7 b hI ⟨q, hk⟩
  · exact later_clear ht seat keeps V to_s to_w clear flying later first cc mw ms hL hw hs hok hseat hent it it' j hj hnext
      p p1 l s s1 s2 i i1 v v1 i2 v2 i3 v3 s3 s4 w v4 v5 v6 v7 b hI ⟨q, hk⟩
end Refine.MoulinMajorityFull.Packed
