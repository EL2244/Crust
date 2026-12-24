import RimeCapped.Levers.Proof.End.Swap
import RimeCapped.Proof.End.Extract
/-! # A forgery at an input that was not written solves SelfTargetMSIS -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Common Levers.Row
open scoped ENNReal

variable {ρ : Row}
/-- H as the caller sees it, over H alone. -/
def Sim.look (s : Sim.State ρ) (y : Bytes) : P Out := (s.written y).elim (call y) pure
theorem Sim.look_none {s : Sim.State ρ} {y : Bytes} (h : s.written y = none) : Sim.look s y = call y := by rw [Sim.look, h]; rfl
theorem Sim.look_noDraw (s : Sim.State ρ) (y : Bytes) : NoDraw (Sim.look s y) := by
  unfold Sim.look; cases s.written y
  · exact fun _ => trivial
  · trivial
theorem mem_recompute {s : Sim.State ρ} {k : PK} {m : Bytes} {sg : Sig} {T r}
    (hr : r ∈ (lawWith roH (recompute (Sim.look s) k m sg) T).support) :
    r.1.1.length = 64 ∧ ∃ v, r.1.2.1 = w1At k sg v ∧ (s.written sg.ct = none → r.2 sg.ct = some v) := by
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨v, hv, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  refine ⟨?_, v.1, rfl, fun h => ?_⟩
  · obtain ⟨x1, -, hx⟩ := mem_lawWith_seq.1 hx
    obtain ⟨x2, -, hx⟩ := mem_lawWith_seq.1 hx
    obtain rfl := mem_lawWith_pure.1 hx
    exact length_take64 _
  · rw [Sim.look_none h, lawWith_call] at hv
    exact (Holds.step hv).2

theorem forged_solved (a : Rho × Mat) (t : Vec 6 Fq) {s : Sim.State ρ} (hs : ∀ y, y.length ≠ 832 → s.written y = none)
    (o : Forgery) (T) :
    mean (lawWith roH (forged (Sim.look s) (.of a t) o (Sim.Unwritten s)) T) (fun r => ind r.1) ≤
      mean (lawWith roH (recompute (Sim.look s) (.of a t) o.1 o.2 >>= fun r => solved a.2 t (r.1, r.2.1, o.2.z)) T)
        fun r => ind r.1 := by
  simp only [forged, verify, solved, challengeOf, bind_assoc, pure_bind]
  rw [mean_lawWith_seq, mean_lawWith_seq]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨h64, v, hw, hv⟩ := mem_recompute hr
  rw [mean_lawWith_seq, again (recompute_noDraw (Sim.look_noDraw s) _ _ _) hr fun _ _ h => h, mean_pure]
  by_cases hi : s.written (r.1.1 ++ w1Encode r.1.2.1) = none
  · rw [Sim.look_none hi, mean_lawWith_call_seq, mean_lawWith_call_seq]
    refine mean_mono _ fun x hx => ?_
    rw [mean_lawWith_pure]
    by_cases hc : (size (centred o.2.z) < 524288 - 196 ∧ o.2.ct = take 48 x.1)
    · have e : x.2 (take 48 x.1) = some v := by
        rw [← hc.2]
        exact (Holds.step hx).1 _ _ (hv (hs _ (by rw [hc.2, length_take48]; norm_num)))
      rw [mean_lawWith_call_seq, roH_some e, mean_pure, mean_lawWith_pure]
      refine ind_mono fun _ => ⟨h64, by have := hc.1; omega, ?_⟩
      rw [hw]
      exact solves a.2 t o.2.z o.2.h v
    · rw [ind_neg fun h => hc h.1]; exact zero_le
  · rw [mean_lawWith_seq]
    refine (mean_le _ fun x _ => ?_).trans (zero_le)
    rw [mean_lawWith_pure, ind_neg fun h => hi h.2]

theorem beside_read {α σ : Type} (h : (x : Box.Call ρ) → σ → PMF (x.Reply × σ)) (s : Sim.State ρ) (p : P α) (b : σ) :
    beside h (p.via (Sim.read s)) b = p.via (Sim.look s) := by
  have e : (fun x b => (Sim.read s x).serve (besideHost h) b) = fun x (b : σ) => (·, b) <$> Sim.look s x := by
    funext x b
    unfold Sim.read Sim.look
    cases s.written x
    · exact serve_call _ _ _
    · rfl
  rw [beside_eq, serve_via, e, serve_still, Functor.map_map]
  exact id_map _
/-- The solver's part beside the box. -/
def Sim.solver (a : Rho × Mat) (t : Vec 6 Fq) (B : Core.Player ρ) : Box.Player ρ World.Target := do
  let (o, s) ← Sim.serve (t - ·) B
  let r ← recompute (Sim.read s) (.of a t) o.1 o.2
  pure (r.1, r.2.1, o.2.z)
/-- On any box, a win at an input that was not written gives a solution. -/
theorem extract (early : Bool) (S : Source ρ) (a : Rho × Mat) (t : Vec 6 Fq) (B : Core.Player ρ) (T) :
    law (Box.run early S a.2 (Sim.ends a (t - ·) Sim.Unwritten B)) T True ≤
      law (Box.run early S a.2 (Sim.solver a t B) >>= solved a.2 t) T True := by
  simp only [law_true, Box.run, Sim.ends, Sim.solver]
  rw [beside_seq, beside_seq, bind_assoc, mean_lawWith_seq, mean_lawWith_seq]
  refine mean_mono _ fun r hr => ?_
  have hl : (∀ key ∈ r.1.1.2.key, key.2 = t) ∧ ∀ y, y.length ≠ 832 → r.1.1.2.written y = none := by
    rw [lawWith_serve, PMF.mem_support_map_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact lawWith_leaves (Sim.serve_leaves t B) _ x hx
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
    exact (mean_mono _ fun x _ => ind_mono fun h => h.2).trans (forged_solved a t hl.2 o T')
end RimeCapped.Levers
