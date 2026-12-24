import Nunatak.Proof.Protocol.Keys.Inv
/-! # A false value rarely passes under the ideal parties

Under the ideal parties the hidden MAC keys enter a run only through the tags that their owner's opponent is shown, so the
end of a run keeps its law when they are redrawn with the same tags. Under the redraw each recorded false value passes
with chance `q^-9` for a pair and at most the count of blocks over the size of the field for `η`, and there are at most
as many records of each kind as attempts with a request. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable {M : EtaMac}

theorem cinv_start0 (c : Corruption) (A : Mat) (piece : Party → ModPair) (N : ℕ) :
    CInv c A piece (start0 (M := M)) ∧ reqCount (start0 (M := M)).1 + N ≤ N :=
  ⟨⟨wf_start0, fun r hr => by simp [start0] at hr, by simp [start0, etaJs], by simp [start0, vecJs]⟩,
    by simp [start0, reqCount]⟩

/-- **The chance of a bad run.** Under the ideal host, the chance that some recorded false value passes its check under
the state's keys is at most `N (q^-9 + blocks/|F|)` for a forger with at most `N` signing requests. -/
theorem bad_le (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    {α : Type} (p : Prog (Empty ⊕ Ask M) (PReply M) α) (N : ℕ)
    (hp : p.Calls (Sum.elim (fun _ => false) Ask.isRequest) N) :
    mean (lawWith (hostIX H E c a s piece) p (⟨[], [], [], []⟩, ⟨[], []⟩)) (fun r => ind (Bad r.2)) ≤
      N * (1 / (q : ℝ≥0∞) ^ 9 + M.blocks / Fintype.card M.F) := by
  have e := lawWith_redraw H E c a s piece p
  change mean (lawWith (hostIX H E c a s piece) p start0) _ ≤ _
  rw [e, mean_bind]
  simp only [mean_map]
  have hinv := lawWith_inv_calls (h := hostIX H E c a s piece) (o := Sum.elim (fun _ => false) Ask.isRequest)
    (Inv := fun m u => CInv c a.2 piece u ∧ reqCount u.1 + m ≤ N)
    (fun x u m hm hu => cinv_step c a s piece H E N x u m hm hu) (Prog.Calls.law hp) (cinv_start0 c a.2 piece N)
  calc mean (lawWith (hostIX H E c a s piece) p start0) (fun r => mean (redraw c a.2 piece r.2) fun t => ind (Bad t))
      ≤ mean (lawWith (hostIX H E c a s piece) p start0) (fun _ =>
          N * (M.blocks / Fintype.card M.F) + N * (1 / (q : ℝ≥0∞)) ^ 9) := by
        refine mean_mono _ fun r hr => ?_
        obtain ⟨m, hc, hN⟩ := hinv r hr
        refine (mean_redraw_bad c a.2 piece r.2 fun rr hrr => (hc.2.1 rr hrr).1).trans ?_
        rw [sum_recChance]
        have h1 : ((etaJs r.2.2.records).length : ℝ≥0∞) ≤ N := by exact_mod_cast (etaJs_le c a.2 piece hc).trans (by omega)
        have h2 : ((vecJs r.2.2.records).length : ℝ≥0∞) ≤ N := by exact_mod_cast (vecJs_le c a.2 piece hc).trans (by omega)
        gcongr
    _ = N * (1 / (q : ℝ≥0∞) ^ 9 + M.blocks / Fintype.card M.F) := by
        rw [mean_const, one_div, one_div, ENNReal.inv_pow, mul_add, add_comm]
end Nunatak.Protocol
