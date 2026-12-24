import RobustTables.Proof.Ends.Noise.Steps

/-! # The sampler costs its factor in the low game -/
noncomputable section
namespace RobustTables
namespace Noise
open Common Common.KeyOnly Function Classical MoulinTables MoulinTables.Wire Firm
open MoulinTables.SampledWire (Run Cells place Still Ends passed merge fresh move_hold Tidy Steady left turn with_commit move_commit Sends counted
  sharesOf)
open MoulinCores (Costs costs_iff)
open MoulinCores.Joined (Below)
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α : Type} (C C' : Finset p.Party) (Q : ℕ) (key : Key) {ν : Shares → PMF Pair} {μ : PMF Shift} {F : ℝ}

theorem run_le (under : Under 17 p.dev ν μ F) {τ : Type} (h : (x : Bytes ⊕ Table X.R) → τ → PMF (Two (fun _ => Out) Table.Val x × τ))
    (φ : (α × Book p) × τ → ℝ≥0∞) (A : X.LowPlayer α) : ∀ (U : Spare) (W : X.Core) (V : Vault p) (t : τ) (M : PMF (Cells p)),
    Tidy Q W.desk → Steady μ W.desk M →
    mean (lawWith h (A.serve (lowHost C' key (moveWith ν C C' Q key)) (U, W, V)) t) (fun r => φ ((r.1.1, r.1.2.2.1.desk.book), r.2)) ≤
      .ofReal F ^ left Q W.desk * mean M fun u => mean (lawWith h (A.serve
        (fun x s => (naming μ x).serve (lowHost C' key (Wire.move C C' Q key)) s) (U, put u W, V)) t) fun r => φ ((r.1.1, r.1.2.2.1.desk.book), r.2) := by
  have one : 1 ≤ ENNReal.ofReal F := (under default).one_le
  induction A with
  | ret a =>
    intro U W V t M _ _
    have e (s : All X) (g) : mean (lawWith h ((Prog.ret a : X.LowPlayer α).serve g s) t) (fun r => φ ((r.1.1, r.1.2.2.1.desk.book), r.2)) =
        φ ((a, s.2.1.desk.book), t) := mean_pure _ _
    simp only [e]
    exact le_trans (mean_const M _).ge (le_mul_of_one_le_left' (one_le_pow₀ one))
  | draw d k ih =>
    intro U W V t M tw sw
    have e (s : All X) (g) : mean (lawWith h ((Prog.draw d k : X.LowPlayer α).serve g s) t) (fun r => φ ((r.1.1, r.1.2.2.1.desk.book), r.2)) =
        mean d fun b => mean (lawWith h ((k b).serve g s) t) fun r => φ ((r.1.1, r.1.2.2.1.desk.book), r.2) := mean_bind _ _ _
    simp only [e]
    rw [mean_comm, ← mean_mul]
    exact mean_mono _ fun b _ => ih b U W V t M tw sw
  | ask x k ih =>
    intro U W V t M tw sw
    have e (s : All X) (g) : mean (lawWith h ((Prog.ask x k : X.LowPlayer α).serve g s) t) (fun r => φ ((r.1.1, r.1.2.2.1.desk.book), r.2)) =
        mean (lawWith h (g x s) t) fun o => mean (lawWith h ((k o.1.1).serve g o.1.2) o.2) fun r => φ ((r.1.1, r.1.2.2.1.desk.book), r.2) :=
      mean_lawWith_seq _ _ (g x s) (fun o => (k o.1).serve g o.2) t
    simp only [e]
    by_cases px : Level x
    · obtain ⟨a, b⟩ := level C C' Q key ν μ px U W V
      simp only [a, mean_lawWith_map]
      rw [mean_comm, ← mean_mul]
      refine mean_mono _ fun o ho => ?_
      have s := b.mem h t o ho
      have := ih o.1.1 o.1.2.1 o.1.2.2.1 o.1.2.2.2 o.2 M (tw.still s) fun a j x y => sw a j (s.2.1 ▸ x) (s.2.2 ▸ y)
      rwa [show left Q o.1.2.2.1.desk = left Q W.desk by simp only [left, s.2.2]] at this
    rcases x with z | (z | ⟨j, a⟩ | _ | ⟨x, named⟩) | _ | _ | _ | _ <;> try exact (px trivial).elim
    · have desk (u) : (put u W).desk = place u W.desk := rfl
      simp only [naming, serve_call, lowHost, lowMove, desk, with_commit,
        move_commit C C' Q key _ W.desk V j a fun g => tw.named j a (by simp [g.1])]
      by_cases g : Sends C C' Q W.desk j a
      · simp only [if_pos g, mean_lawWith_map, lawWith_sample_seq, mean_bind]
        obtain ⟨t', lt⟩ := tw.after g
        obtain ⟨n, hn⟩ : ∃ n, left Q W.desk = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [sw a j (tw.named j a (by simp [g.1.1])) g.1.2, mean_comm, hn, pow_succ', mul_assoc]
        refine ((under _).mean_le _).trans (mul_le_mul_right ?_ _)
        rw [mean_bind, ← mean_mul]
        refine mean_mono _ fun δ _ => ?_
        simp only [turn, update_self]
        rw [mean_comm, ← mean_mul]
        refine mean_mono _ fun y _ => ?_
        rw [mean_comm, ← mean_mul]
        refine mean_mono _ fun o ho => ?_
        have l : Ends (fun r : Option (Message X.R) × Desk X.R × Vault p =>
            r.2.1 = { W.desk with book := counted C C' Q W.desk a, committed := insert (j, a) W.desk.committed })
            (SampledWire.after C C' Q key W.desk V j a y) := .after _ fun _ => rfl
        have s := l.mem h t o ho
        have := ih o.1.1 U ⟨o.1.2.1, W.seen⟩ o.1.2.2 o.2 _ (s ▸ t') (sw.turned (j := j) (a := a) (by rw [s]) (by rw [s]) δ)
        rw [mean_map] at this
        exact this.trans (mul_le_mul_left (pow_le_pow_right₀ one (by simp only [s]; omega)) _)
      · simp only [if_neg g, mean_lawWith_map, lawWith_pure, mean_pure]
        exact ih none U W V t M tw sw
    · cases x with
      | hold j y =>
        refine le_trans ?_ (mul_le_mul_right (le_of_eq (mean_congr _ fun u _ => (naming_hold C C' Q key μ u U W V j y named h t _).symm)) _)
        rw [low_hold C C' key (moveWith ν C C' Q key) U W V j y named (move_hold C C' Q key _ V j y named)]
        split_ifs
        · have := ih ((), none) (U.after (p := p) (.hold j y)) ⟨passed C W.desk named j y, W.seen⟩ V t _ (tw.passed named j y) (sw.passed named j y)
          simp only [mean_bind, mean_map] at this
          simp only [lawWith_pure, mean_pure]
          exact this
        · simpa only [lawWith_pure, mean_pure] using ih ((), none) U W V t M tw sw
      | _ => exact (px trivial).elim
theorem below (under : Under 17 p.dev ν μ F) (A : X.LowPlayer α) : Below (.ofReal F ^ (Q * p.N))
    ((fun r => (r.1, r.2.2.1.desk.book)) <$> A.serve (lowHost C' key (moveWith ν C C' Q key)) ({}, {}, {}))
    ((fun r => (r.1, r.2.2.1.desk.book)) <$> (Firm.moving μ A).serve (lowHost C' key (Wire.move C C' Q key)) ({}, {}, {})) := fun τ h t φ => by
  have := run_le C C' Q key under h φ A {} {} {} t (.pure 0) ⟨fun _ _ e => absurd rfl e, ⟨Set.finite_empty, by simp, Nat.zero_le _⟩, nofun⟩
    fun _ _ e => absurd rfl e
  rw [mean_pure, show left Q ({} : X.Core).desk = Q * p.N by simp [left]] at this
  rw [moving_eq, serve_via, mean_lawWith_map, mean_lawWith_map]
  exact this
theorem run_eq (mv : X.Host) (A : X.LowPlayer (Bytes × Sig)) : (do let r ← lowRun C' mv key A; forged key r.2.2.1.desk.book r.1) =
    aside Table.law ((fun r => (r.1, r.2.2.1.desk.book)) <$> A.serve (lowHost C' key mv) ({}, {}, {})) >>= fun r => forged key r.2 r.1 := by
  simp only [aside, serve_map, bind_map_left, lowRun]
  refine congrArg₂ _ (congrArg (fun g => Prog.serve _ (Prog.serve g A _) _) (funext₂ ?_)) rfl
  rintro (x | x) s <;> rfl
theorem calls_moving (μ) {A : X.LowPlayer α} {o : Bytes ⊕ X.Low → Bool}
    (ho : ∀ x a b, o (.inr (.wire (.call x a))) = o (.inr (.wire (.call x b)))) {n} (h : Law.Calls o A n) : Law.Calls o (Firm.moving μ A) n := by
  rw [moving_eq]
  refine costs_iff.1 (Costs.via (fun x => ?_) (costs_iff.2 h))
  rcases x with x | (_ | _ | _ | ⟨x, _⟩) | _ | _ | _ | _ <;> try exact Costs.call le_rfl
  cases x with
  | hold j y =>
    cases y with
    | attempt a => exact fun _ _ => Costs.call (by rw [ho])
    | _ => exact Costs.call le_rfl
  | _ => exact Costs.call le_rfl
end Noise

open MoulinCores.Joined (Below) in
theorem noiseStep : NoiseStep := fun p X C C' Q ν μ F key A under => by
  have F0 : 0 ≤ F := zero_le_one.trans (ENNReal.one_le_ofReal.1 (under default).one_le)
  refine ⟨Below.pr (by positivity) ?_, fun h h' m calls => ⟨Noise.calls_moving _ (fun _ _ _ => rfl) calls.1,
    Noise.calls_moving _ (fun _ _ _ => rfl) calls.2.1, Noise.calls_moving _ (fun _ _ _ => rfl) calls.2.2⟩⟩
  rw [Noise.run_eq, Noise.run_eq, ENNReal.ofReal_pow F0]
  exact (((Noise.below C C' Q key under A).serve _ _).map _).left _

end RobustTables
