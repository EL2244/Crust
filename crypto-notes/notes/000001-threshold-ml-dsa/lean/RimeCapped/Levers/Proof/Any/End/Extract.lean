import RimeCapped.Levers.Proof.Any.End.Swap
import RimeCapped.Levers.Proof.End.Extract
/-! # Any T of N: a forgery at an input that was not written solves SelfTargetMSIS -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function Common Levers.Row
open scoped ENNReal
variable {G : Sharing}

/-- A state of the simulator for one signer set with the same written values. -/
def Sim.plain (s : Sim.State G) : Levers.Sim.State G.ρ := ⟨none, fun _ => none, s.written, [], false, [], []⟩
theorem beside_read {α σ : Type} (h : (x : Box.Call G) → σ → PMF (x.Reply × σ)) (s : Sim.State G) (p : P α) (b : σ) :
    beside h (p.via (Sim.read s)) b = p.via (Levers.Sim.look (Sim.plain s)) := by
  have e : (fun x b => (Sim.read s x).serve (besideHost h) b) = fun x (b : σ) => (·, b) <$> Levers.Sim.look (Sim.plain s) x := by
    funext x b
    unfold Sim.read Levers.Sim.look
    rw [show (Sim.plain s).written x = s.written x from rfl]
    cases s.written x
    · exact serve_call _ _ _
    · rfl
  rw [beside_eq, serve_via, e, serve_still, Functor.map_map]
  exact id_map _

/-- The solver's part beside the box. -/
def Sim.solver (a : Rho × Mat) (shown : Key G) (t : Vec 6 Fq) (B : Core.Player G) : Box.Player G World.Target := do
  let (o, s) ← Sim.serve shown (t - ·) B
  let r ← recompute (Sim.read s) (.of a t) o.1 o.2
  pure (r.1, r.2.1, o.2.z)
/-- On any box, a win at an input that was not written gives a solution. -/
theorem extract (early : Bool) (S : Source G) (a : Rho × Mat) (shown : Key G) (t : Vec 6 Fq) (B : Core.Player G) (T) :
    law (Box.run early S a.2 (Sim.ends a shown (t - ·) Sim.Unwritten B)) T True ≤
      law (Box.run early S a.2 (Sim.solver a shown t B) >>= solved a.2 t) T True := by
  simp only [law_true, Box.run, Sim.ends, Sim.solver]
  rw [beside_seq, beside_seq, bind_assoc, mean_lawWith_seq, mean_lawWith_seq]
  refine mean_mono _ fun r hr => ?_
  have hl : (∀ key ∈ r.1.1.2.key, key.2 = t) ∧ ∀ y, y.length ≠ 832 → r.1.1.2.written y = none := by
    rw [lawWith_serve, PMF.mem_support_map_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact lawWith_leaves (Sim.serve_leaves shown t B) _ x hx
  obtain ⟨⟨⟨o, s⟩, b⟩, T'⟩ := r
  dsimp only at hl ⊢
  cases hk : s.key with
  | none =>
    show mean (lawWith roH (pure False) T') _ ≤ _
    rw [mean_lawWith_pure, ind_false]; exact zero_le
  | some key =>
    have e1 : ((¬ s.lost ∧ ·) <$> forged (Sim.read s) (.of a t) o (Sim.Unwritten s)) =
        ((¬ s.lost ∧ ·) <$> forged call (.of a t) o (Sim.Unwritten s) : P Prop).via (Sim.read s) := by
      rw [via_map, via_forged]
    have e2 : (recompute (Sim.read s) (.of a t) o.1 o.2 >>= fun r => pure (r.1, r.2.1, o.2.z)) =
        (recompute call (.of a t) o.1 o.2 >>= fun r => pure (r.1, r.2.1, o.2.z) : P World.Target).via (Sim.read s) := by
      simp only [via_bind, via_recompute', via_call, via_pure]
    rw [Option.elim_some, hl.1 key hk, e1, e2, beside_read, beside_read, via_map, via_forged, mean_lawWith_map]
    simp only [via_bind, via_recompute', via_call, via_pure, bind_assoc, pure_bind]
    exact (mean_mono _ fun x _ => ind_mono fun h => h.2).trans (forged_solved a t (s := Sim.plain s) hl.2 o T')
end RimeCapped.Levers.Any
