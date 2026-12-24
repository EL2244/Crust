import Ml87.Glaze.Common.KeyOnly.Proof.StagesSpec
import Ml87.Glaze.Common.KeyOnly.Proof.Swap
import Ml87.Glaze.Common.Ladder.Proof.Interleave
-- A copy of `Common.KeyOnly.Proof.Stages`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # Stages between hosts: proofs -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Ladder
open scoped ENNReal
variable {Q α β τ τ' υ σ : Type} {R : Q → Type}

theorem chain_append (l l' : List Stage) (x : ℝ) : chain (l ++ l') x = chain l (chain l' x) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, chain, ih]
theorem chain_mono {l : List Stage} (ok : ∀ s ∈ l, s.Ok) {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) :
    0 ≤ chain l x ∧ chain l x ≤ chain l y := by
  induction l with
  | nil => exact ⟨hx, le⟩
  | cons s l ih =>
    obtain ⟨h0, h1⟩ := ih fun s hs => ok s (List.mem_cons_of_mem _ hs)
    obtain ⟨hF, hp, -, he⟩ := ok s List.mem_cons_self
    refine ⟨by rw [chain]; positivity, ?_⟩
    rw [chain, chain]; gcongr
theorem stacked : Stacks := fun _ _ _ _ _ _ l l' ok h h' D =>
  (h D).trans ((chain_mono ok ENNReal.toReal_nonneg (h' D)).2.trans (chain_append l l' _).ge)

/-! ## Replies that are not fine -/
/-- The probability that some reply fails the test. -/
def faulty (h : (x : Q) → σ → PMF (R x × σ)) (fine : (x : Q) → R x → Prop) : Prog Q R α → σ → ℝ≥0∞
  | .ret _, _ => 0
  | .draw p k, s => mean p fun b => faulty h fine (k b) s
  | .ask x k, s => mean (h x s) fun r => if fine x r.1 then faulty h fine (k r.1) r.2 else 1
section Units
variable {ι : Type} {U σ : ι → Type} {V : (i : ι) → U i → Type} (h : (i : ι) → (y : U i) → σ i → PMF (V i y × σ i))
  (fine : (i : ι) → (y : U i) → V i y → Prop)
/-- The environment of unit `i`, with the other units inside. -/
def alone (i : ι) : Prog (Σ i, U i) (fun y => V y.1 y.2) α → ((i : ι) → σ i) → Prog (U i) (V i) Unit
  | .ret _, _ => .ret ()
  | .draw p k, s => .draw p fun b => alone i (k b) s
  | .ask ⟨j, y⟩ k, s => if e : j = i then .ask (e ▸ y) fun r => alone i (k (by subst e; exact r)) s
      else .draw (h j y (s j)) fun r => alone i (k r.1) (update s j r.2)
theorem faulty_alone (i : ι) (p : Prog (Σ i, U i) (fun y => V y.1 y.2) α) (s s' : (i : ι) → σ i) (same : ∀ j ≠ i, s j = s' j) :
    faulty (joint h) (fun y r => y.1 = i → fine y.1 y.2 r) p s = faulty (h i) (fine i) (alone h i p s') (s i) := by
  induction p generalizing s s' with
  | ret a => rfl
  | draw p k ih => exact mean_congr _ fun b _ => ih b s s' same
  | ask y k ih =>
    obtain ⟨j, y⟩ := y
    rw [faulty, alone, joint, PMF.monad_map_eq_map, KeyOnly.mean_map']
    by_cases e : j = i
    · subst e
      rw [dif_pos rfl, faulty]
      refine mean_congr _ fun r _ => ?_
      rw [ih r.1 (update s j r.2) s' fun m hm => by rw [update_of_ne hm, same m hm], update_self]
      by_cases f : fine j y r.1
      · rw [if_pos f, if_pos fun _ => f]
      · rw [if_neg f, if_neg fun a => f (a rfl)]
    · rw [dif_neg e, faulty, same j e]
      refine mean_congr _ fun r _ => ?_
      rw [if_pos fun a => absurd a e]
      refine (ih r.1 (update s j r.2) (update s' j r.2) fun m hm => ?_).trans (by rw [update_of_ne (Ne.symm e)])
      by_cases q : m = j
      · subst q; rw [update_self, update_self]
      · rw [update_of_ne q, update_of_ne q, same m hm]
theorem faulty_sum [Fintype ι] (p : Prog (Σ i, U i) (fun y => V y.1 y.2) α) (s : (i : ι) → σ i) :
    faulty (joint h) (fun y r => fine y.1 y.2 r) p s ≤ ∑ i, faulty (joint h) (fun y r => y.1 = i → fine y.1 y.2 r) p s := by
  induction p generalizing s with
  | ret a => exact zero_le
  | draw p k ih => simp only [faulty, ← mean_sum]; exact mean_mono _ fun b _ => ih b s
  | ask y k ih =>
    simp only [faulty, ← mean_sum]
    refine mean_mono _ fun r _ => ?_
    split_ifs with e
    · exact (ih r.1 r.2).trans (le_of_eq (Finset.sum_congr rfl fun i _ => (if_pos fun _ => e).symm))
    · refine le_trans (le_of_eq (if_neg fun a => e (a rfl)).symm) (Finset.single_le_sum (f := fun i =>
        if y.1 = i → fine y.1 y.2 r.1 then faulty (joint h) (fun y r => y.1 = i → fine y.1 y.2 r) (k r.1) r.2 else 1)
        (fun _ _ => zero_le) (Finset.mem_univ y.1))
theorem odds_routed {ρ : Type} (route : (x : Q) → ρ → Prog (Σ i, U i) (fun y => V y.1 y.2) (R x × ρ)) (t s) (E : α × ρ → Prop)
    (D : Prog Q R α) : (lawWith (routed route h) D (t, s)).toOuterMeasure {y | E (y.1, y.2.1)} =
      (lawWith (joint h) (D.serve route t) s).toOuterMeasure {y | y.1 ∈ {z | E z}} := by
  rw [Ladder.lawWith_serve, PMF.toOuterMeasure_map_apply]; rfl
end Units
end Common.KeyOnly
