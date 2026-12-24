import Refine.MoulinMajorityFull.Proof.ClaimStopsTop
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

def servedQ (p : Prog (Move G) Move.Reply α) : Prog (Frame (Move G) α) (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes)) Bool :=
  (p.serve (fun x _ => .ask (Frame.call x) fun r => .ret (r, ())) ()).bind fun a => .ask (Frame.finish a.1) .ret

theorem flag_run {S : Type} (h : (x : Frame (Move G) α) → S → PMF (Frame.Reply (Move.Reply (G := G)) (Party G → Bytes) x × S))
    (flag : S → Bool) (Good : S → Prop) (c : ℝ≥0∞)
    (hora : ∀ y s, y.isOra = true → Good s → ∀ r ∈ (h (.call y) s).support, Good r.2 ∧ flag r.2 = flag s)
    (hmsg : ∀ y s, y.isOra = false → Good s → flag s = false →
      (h (.call y) s).toOuterMeasure {r | flag r.2 = true} ≤ c ∧ ∀ r ∈ (h (.call y) s).support, Good r.2)
    (hfin : ∀ a s, ∀ r ∈ (h (.finish a) s).support, r.1 = flag s) :
    ∀ (p : Prog (Move G) Move.Reply α) (M' : ℕ), Law.Calls (fun x => !x.isOra) p M' → ∀ s, Good s → flag s = false →
      (lawWith h (servedQ p) s).toOuterMeasure {r | r.1 = true} ≤ M' * c := by
  intro p
  induction p with
  | ret a =>
    intro M' _ s _ hf
    show ((h (.finish a) s).bind fun r => PMF.pure (r.1, r.2)).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_bind_apply]
    refine (tsum_pmf_le _ 0 _ fun r hr => ?_).trans bot_le
    rw [PMF.toOuterMeasure_pure_apply, if_neg]
    simp only [Set.mem_ofPred_eq, hfin a s r hr, hf, Bool.false_eq_true, not_false_eq_true]
  | draw q f ih =>
    intro M' hM s hs hf
    show ((q.bind fun b => lawWith h (servedQ (f b)) s)).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_bind_apply]
    exact tsum_pmf_le _ _ _ fun b hb => ih b M' (hM b hb) s hs hf
  | ask y f ih =>
    intro M' hM s hs hf
    obtain ⟨h0, hk⟩ := hM
    show ((h (.call y) s).bind fun r => lawWith h (servedQ (f r.1)) r.2).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_bind_apply]
    cases hy : y.isOra with
    | true =>
      have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) M' := fun r => by simpa [hy] using hk r
      refine tsum_pmf_le _ _ _ fun r hr => ?_
      obtain ⟨g1, g2⟩ := hora y s hy hs r hr
      exact ih r.1 M' (hk' r.1) r.2 g1 (g2.trans hf)
    | false =>
      have hk' : ∀ r, Law.Calls (fun x => !x.isOra) (f r) (M' - 1) := fun r => by simpa [hy] using hk r
      have h1 : 1 ≤ M' := by simpa [hy] using h0
      obtain ⟨hc, hg⟩ := hmsg y s hy hs hf
      have hF : ∀ r ∈ (h (.call y) s).support, (lawWith h (servedQ (f r.1)) r.2).toOuterMeasure {r | r.1 = true} ≤
          (if flag r.2 = true then 1 else 0) + ((M' - 1 : ℕ) : ℝ≥0∞) * c := by
        intro r hr
        cases hfr : flag r.2 with
        | true =>
          simp only [if_true]
          refine le_add_right ?_
          calc _ = ∑' x, Set.indicator {r | r.1 = true} (lawWith h (servedQ (f r.1)) r.2) x := PMF.toOuterMeasure_apply _ _
            _ ≤ ∑' x, _ := ENNReal.tsum_le_tsum (Set.indicator_le_self _ _)
            _ = 1 := PMF.tsum_coe _
        | false =>
          simp only [Bool.false_eq_true, if_false, zero_add]
          exact ih r.1 (M' - 1) (hk' r.1) r.2 (hg r hr) hfr
      calc ∑' r, (h (.call y) s) r * _ ≤ ∑' r, (h (.call y) s) r * ((if flag r.2 = true then 1 else 0) + ((M' - 1 : ℕ) : ℝ≥0∞) * c) :=
            ENNReal.tsum_le_tsum fun r => by
              by_cases hr : r ∈ (h (.call y) s).support
              · gcongr; exact hF r hr
              · rw [(PMF.apply_eq_zero_iff _ r).2 hr, zero_mul, zero_mul]
        _ = ∑' r, (h (.call y) s) r * (if flag r.2 = true then 1 else 0) + ∑' r, (h (.call y) s) r * (((M' - 1 : ℕ) : ℝ≥0∞) * c) := by
            rw [← ENNReal.tsum_add]; congr 1; funext r; rw [mul_add]
        _ = (h (.call y) s).toOuterMeasure {r | flag r.2 = true} + ((M' - 1 : ℕ) : ℝ≥0∞) * c := by
            rw [outer_eq_tsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; congr; funext r; congr
        _ ≤ c + ((M' - 1 : ℕ) : ℝ≥0∞) * c := by gcongr
        _ ≤ M' * c := by
            rw [add_comm, ← add_one_mul]; gcongr; exact_mod_cast (by omega : M' - 1 + 1 ≤ M')
end Refine.MoulinMajorityFull
