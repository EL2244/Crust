import RangeKeys.Witness.SteadyStatement
import Common.Tools.Coupled
/-! # A signer with a fall-back is forged as the signer without it, until that one gives up -/
noncomputable section
namespace RangeKeys.Witness
open Common Classical
open scoped ENNReal
variable {Q σ α : Type} {R : Q → Type} (Γ : SigScheme Q R) (f : Γ.SK → Bytes → Prog Q R Γ.Sig)

/-- The scheme whose signer answers by `f` where the given one gives up. -/
abbrev patched : SigScheme Q R :=
  ⟨Γ.PK, Γ.SK, Γ.Sig, Γ.keygen, fun k m => do (← Γ.sign k m).elim (some <$> f k m) fun s => pure (some s), Γ.verify⟩
abbrev Log := List (Bytes × Option Γ.Sig)
def GaveUp (log : Log Γ) : Prop := ∃ m, (m, none) ∈ log
variable {Γ f} (h : (x : Q) → σ → PMF (R x × σ)) (sk : Γ.SK)
theorem gaveUp_stays (p : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α) {log : Log Γ} (b : GaveUp Γ log) :
    Leaves (fun r => GaveUp Γ r.2) (p.serve (Γ.oracle sk) log) := by
  induction p generalizing log with
  | ret a => exact b
  | draw l k ih => exact fun x => ih x b
  | ask x k ih =>
    refine RangeKeys.leaves_bind (P := fun r => GaveUp Γ r.2) ?_ fun r e => ih r.1 e
    cases x with
    | inl y => exact RangeKeys.leaves_map _ fun _ => b
    | inr m => exact RangeKeys.leaves_map _ fun _ => let ⟨m', e⟩ := b; ⟨m', List.mem_cons_of_mem _ e⟩
theorem serve_le (p : Prog (Q ⊕ Bytes) (Two R fun _ => Option Γ.Sig) α) (log : Log Γ) (s : σ) {F : (α × Log Γ) × σ → ℝ≥0∞}
    (h1 : ∀ r, F r ≤ 1) : mean (lawWith h (p.serve ((patched Γ f).oracle sk) log) s) F ≤
      mean (lawWith h (p.serve (Γ.oracle sk) log) s) fun r => F r + ind (GaveUp Γ r.1.2) := by
  induction p generalizing log s with
  | ret a =>
    show mean (PMF.pure _) F ≤ mean (PMF.pure _) _
    rw [mean_pure, mean_pure]; exact le_self_add
  | draw l k ih =>
    show mean (l.bind _) F ≤ mean (l.bind _) _
    rw [mean_bind, mean_bind]; exact mean_mono l fun b _ => ih b log s
  | ask x k ih =>
    show mean (lawWith h ((patched Γ f).oracle sk x log >>= fun r => (k r.1).serve _ r.2) s) F ≤
      mean (lawWith h (Γ.oracle sk x log >>= fun r => (k r.1).serve _ r.2) s) _
    cases x with
    | inl y =>
      simp only [SigScheme.oracle, mean_lawWith_seq, mean_lawWith_map]
      exact mean_mono _ fun r _ => ih r.1 log r.2
    | inr m =>
      simp only [SigScheme.oracle, mean_lawWith_seq, mean_lawWith_map]
      refine mean_mono _ fun r _ => ?_
      obtain ⟨o, t⟩ := r
      cases o with
      | some sg => exact (mean_lawWith_pure ..).trans_le (ih _ _ _)
      | none =>
        refine (mean_le_one _ fun _ => mean_le_one _ h1).trans (le_mean _ fun r hr => ?_)
        exact (ind_pos (lawWith_leaves (gaveUp_stays sk (k none) ⟨m, List.mem_cons_self⟩) t r hr)).symm.le.trans le_add_self
theorem euf_le (E : Env Q R) (B : Γ.Forger (Bytes × Γ.Sig)) : (patched Γ f).euf E B ≤ Γ.euf E B + E.Pr (do
    let k ← Γ.keygen; let r ← (B k.1).serve (Γ.oracle k.2) []
    pure (∃ m, (m, none) ∈ r.2)) := by
  unfold SigScheme.euf Env.Pr
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  simp only [Env.law_true, mean_lawWith_seq, mean_lawWith_pure, ← mean_add]
  exact mean_mono _ fun s _ => mean_mono _ fun k _ =>
    serve_le E.answer k.1.2 (B k.1.1) [] k.2 fun r => mean_le_one _ fun _ => ind_le_one _
theorem steadyBinds : SteadyBinds := fun B =>
  euf_le (Γ := World.rom.mldsa false Stock.key 1000 55) (f := fun k m => onZero k.1 k.2 m) World.rom.env B
end RangeKeys.Witness
