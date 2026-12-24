import SeedEngine.Keyed.Statement.Prf
import Common.Tools.Same
/-! Tables drawn at the first read, or at the start. -/
noncomputable section
namespace SeedEngine.Keyed.Proof
open Common Finset Function Classical
open scoped ENNReal
variable {O L N K α σ : Type} {RO : O → Type} {Y : L → Type} [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)]

/-- A uniform table with one entry drawn afresh is uniform. -/
theorem mean_unif_update [i : Fintype ((l : L) → Y l)] (c : L) (g : ((l : L) → Y l) → ℝ≥0∞) :
    mean (unif ((l : L) → Y l)) g = mean (unif (Y c)) fun v => mean (unif ((l : L) → Y l)) fun t => g (update t c v) := by
  let e : Equiv.Perm (Y c × ((l : L) → Y l)) :=
    ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

theorem mixing_eager [i : Fintype ((l : L) → Y l)] (F : K → (l : L) → Y l) (key : L → N) (S : Finset N) (k : N → K)
    (h : (c : O) → σ → PMF (RO c × σ)) (D : Prog (O ⊕ L) (Two RO Y) α) (T : (l : L) → Option (Y l)) (s : σ)
    (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (D.serve (mixing F key S k) T) s) (fun r => φ (r.1.1, r.2)) =
      mean (unif ((l : L) → Y l)) fun g => mean (lawWith h
        (D.via (answering fun l => if key l ∈ S then (T l).getD (g l) else F (k (key l)) l)) s) φ := by
  induction D using Prog.induction_do generalizing T s with
  | hp a => simp only [serve_pure, via_pure, mean_lawWith_pure, mean_const]
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, mean_lawWith_sample_seq, ih]
    exact mean_comm _ _ _
  | hc x f ih =>
    rcases x with y | l
    · simp only [serve_seq, serve_call, mixing, bind_map_left, via_bind, via_call, answering, mean_lawWith_call_seq, ih]
      exact mean_comm _ _ _
    · simp only [serve_seq, serve_call, mixing, via_bind, via_call, answering, pure_bind]
      by_cases hl : key l ∈ S
      · simp only [if_pos hl, fetch]
        cases hT : T l with
        | some v => simp only [pure_bind, ih, Option.getD_some]
        | none =>
          simp only [bind_map_left, mean_lawWith_sample_seq, ih, Option.getD_none]
          rw [mean_unif_update l]
          refine mean_congr _ fun v _ => mean_congr _ fun g _ => ?_
          have : (fun x => if key x ∈ S then (update T l (some v) x).getD (g x) else F (k (key x)) x) =
              fun x => if key x ∈ S then (T x).getD (update g l v x) else F (k (key x)) x := by
            funext x
            by_cases hx : x = l
            · subst hx; simp [hT]
            · simp [hx]
          rw [this, update_self]
      · simp only [if_neg hl, pure_bind, ih]

variable [Fintype K] [Nonempty K] [Fintype N]

/-- With finitely many labels, the answers at the keys in S may be drawn at the start. -/
theorem mixed_eager [Fintype L] [i : Fintype ((l : L) → Y l)] (F : K → (l : L) → Y l) (key : L → N) (S : Finset N)
    (D : Prog (O ⊕ L) (Two RO Y) α) :
    (mixed F key S D).Same (sample (unif (N → K)) >>= fun k => sample (unif ((l : L) → Y l)) >>= fun g =>
      D.via (answering fun l => if key l ∈ S then g l else F (k (key l)) l)) := by
  refine Prog.Same.right _ fun k σ h s => ext_mean fun φ => ?_
  rw [mean_lawWith_map, mean_lawWith_sample_seq]
  exact mixing_eager F key S k h D (fun _ => none) s φ

end SeedEngine.Keyed.Proof
