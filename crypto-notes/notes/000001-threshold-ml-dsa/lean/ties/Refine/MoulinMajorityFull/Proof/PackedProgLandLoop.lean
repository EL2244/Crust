import Refine.MoulinMajorityFull.Proof.PackedProgLandStep
open MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.program
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

theorem later_spec (ht : Ok t) (seat keeps : Bool) (V : Dealt) (to_s to_w clear : Slice field.Fp)
    (flying : alloc.vec.Vec (Usize × packed.reveal.Reveal × packed.program.Ends))
    (later : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)) (first : Usize)
    (cc : packed.program.Packed) (mw ms : Prog) (hL : LayoutIs cc.layout t)
    (hw : Prog.Is cc.wide mw ∧ mw.Fine (ptsW t V) ∧ mw.follows = !seat)
    (hs : Prog.Is cc.summed ms ∧ ms.Fine (ptsS t V) ∧ ms.follows = !keeps ∧ ms.dealt false = 0 ∧
      ms.dealt true = (count t true).1)
    (hok : (∀ x ∈ to_s.val, FpOk x) ∧ (∀ x ∈ to_w.val, FpOk x) ∧ ∀ x ∈ clear.val, FpOk x)
    (hseat : seat = false → to_s.val = [])
    (hent : LaterOk t seat to_s.val to_w.val clear.val flying (laterOf later) first.val cc mw ms) :
    Packed.receive_loop2 { start := 0#usize, «end» := alloc.vec.Vec.len later } cc.wide cc.summed cc.layout
      cc.covers cc.kept_q cc.kept cc.zeros cc.ties cc.served cc.named cc.next cc.in_transit cc.places cc.reveals cc.given
      cc.given_kept cc.delta cc.clear cc.outs cc.reads cc.outputs cc.closed to_s to_w clear flying later seat first ⦃ r =>
      LaterPost t seat to_s.val to_w.val clear.val flying (laterOf later) first.val cc mw ms (pkOf r) ⦄ := by
  unfold Packed.receive_loop2
  refine Loop.range_loop _ (laterOf later).length (fun j (x : LaSt) => holdsOf x = seat ∧
      LInv t seat to_s.val to_w.val clear.val flying (laterOf later) first.val cc mw ms j (pkOfSt x)) _ _ _
    (by simp [laterOf]) (Nat.zero_le _) ⟨rfl, LInv.zero seat _ _ _ _ _ _ cc mw ms hw.1 hs.1⟩ ?_ ?_
  · rintro j it it' ⟨p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3, s4, w, v4, v5, v6, v7, b, holds⟩ hj e ⟨hh, hI⟩
    dsimp only [holdsOf] at hh
    subst hh
    exact later_step ht holds keeps V to_s to_w clear flying later first cc mw ms hL hw hs hok hseat hent it it' j
      (by simpa [laterOf] using hj) e p p1 l s s1 s2 i i1 v v1 i2 v2 i3 v3 s3 s4 w v4 v5 v6 v7 b hI
  · rintro it ⟨p, p1, l, s, s1, s2, i, i1, v, v1, i2, v2, i3, v3, s3, s4, w, v4, v5, v6, v7, b, holds⟩ e ⟨hh, hI⟩
    dsimp only [holdsOf] at hh
    simp only [Packed.receive_loop2.body, e, bind_tc_ok]
    exact ⟨_, rfl, hI.post⟩
end Refine.MoulinMajorityFull.Packed
