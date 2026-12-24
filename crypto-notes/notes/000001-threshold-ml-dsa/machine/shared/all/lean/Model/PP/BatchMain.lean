import Model.PP.BatchInj
namespace E2E.PP
open Lean.Grind MM Fields Classical E2E.PP.B

theorem move {R : Par} (h : R.Ok) (hk : R.pk) : StMove R := fun C V t c0 hS => by
  obtain ⟨G⟩ := C t c0 hS
  obtain ⟨W⟩ := V t c0 hS
  have far : ∀ ω φ (i : Ix), i.2.1 = .late → (mvB ω φ G W).1 i = ω.1 i := fun ω φ i hi => by
    simp only [mvB, mkB, PE.tr, PE.trF, roundAmt_off _ (show i.2.1 ≠ .round by rw [hi]; decide), ((G.core_far _ _ _ ω).1 i (.inr hi)).1]
    grind
  refine ⟨PE.withLate fun x => (mvB x.1 x.2 G W, free R t c0 x.1 x.2), fun x y g g' e => ?_,
    fun x g j hj r hr => (PE.setL_send _ _ t j _).2.trans (mvB_send h hk G W g hS j hj r hr),
    fun x g => ?_, fun x g i hi => ⟨?_, rfl, PE.priv_swap R x.1 (PE.setL (mvB x.1 x.2.1 G W) x.2.2) x.2.2 t i⟩,
    fun x g j hj J => (PE.setL_deal _ _ J j).2.trans (G.core_peek _ _ _ _ _ g (t_target h hk G W g) (mkB_near G) j hj J)⟩
  · obtain ⟨e, e'⟩ := PE.withLate_inj (far _ _) (far _ _) e
    have := mvB_inj h hk G W g g' (congrArg (·.1) e) (congrArg (·.2) e)
    exact Prod.ext this.1 (Prod.ext this.2 e')
  · have := G.out_fit _ (mvB_good h hk G W g (φ := x.2.1)).1
    simp only [PE.withLate, PE.setL_out]
    rw [this.2]; exact this.1
  · obtain ⟨a, _, b, c⟩ := mvB_good h hk G W g (φ := x.2.1)
    simp only [PE.withLate, nwB, PE.setL_out, setL_secB, (G.out_fit _ a).2, b, c, free_new h hk G W g]
    exact (G.out_move _ _ _ x.1 (mvB x.1 x.2.1 G W) g (t_target h hk G W g) (mkB_near G) i hi).symm

end E2E.PP
