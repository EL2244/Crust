import KeyMoves.Proof.SignerMovedProbe

/-! # With no read of points and pieces the moves show nothing of the keys -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
open scoped ENNReal
variable {T : Sorts} {α σ σ' : Type}

/-- Two hosts that agree on all acts but the reads give one law. -/
theorem play_unread {h : Act T → σ → Tab T (Reply T × σ)} {h' : Act T → σ' → Tab T (Reply T × σ')} (f : σ → σ')
    (e : ∀ x, x.reads = false → ∀ s, h' x (f s) = (fun r => (r.1, f r.2)) <$> h x s) {A : Environment T α} (c : Law.Calls Act.reads A 0) (s : σ) :
    (play h s A).map (·.1) = (play h' (f s) A).map (·.1) := ext_mean fun φ => by
  simp only [play, lazy_eq_lawWith, mean_map]
  suffices ∀ {τ : Type} (H : (z : Pos T) → τ → PMF (Val T × τ)) (Tb : τ),
    mean (lawWith H (A.serve h s) Tb) (fun r => φ r.1.1) = mean (lawWith H (A.serve h' (f s)) Tb) fun r => φ r.1.1 from this _ _
  intro τ H Tb
  induction A generalizing s Tb with
  | ret a => simp only [Prog.serve, lawWith, mean_pure]
  | draw p k ih => simp only [Prog.serve, lawWith, mean_bind]; exact mean_congr _ fun b hb => ih b (c b hb) s Tb
  | ask x k ih =>
    have hx : x.reads = false := by simpa using c.1
    rw [Prog.serve, Prog.serve, lawWith_bind, lawWith_bind, mean_bind, mean_bind, e x hx, mean_lawWith_map]
    exact mean_congr _ fun r _ => ih _ (by simpa [hx] using c.2 r.1.1) _ _
theorem movesHide : MovesHide := fun T D C e₁ e₂ e₃ α A hD hC c => by
  refine (play_unread (h' := probeBy D C 0 fun _ u => u) id (fun x hx s => ?_) c _).trans ((probe_eq hD hC A _ fun _ _ => 0).trans
    (play_unread Prod.fst (fun x hx s => ?_) c _))
  · simp only [probeBy, keyed_eq, probe_other hx, id, Functor.map_map]
  · simp only [probeBy, keyed_eq, probe_other hx, Functor.map_map]
    exact (id_map _).symm

end KeyMoves
