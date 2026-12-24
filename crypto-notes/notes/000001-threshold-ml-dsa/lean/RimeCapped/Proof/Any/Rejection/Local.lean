import RimeCapped.Proof.Any.Rejection.Claims
/-! # Hidden values drawn late -/
noncomputable section
namespace RimeCapped.Any.Teams
open Classical Finset Function Common
open scoped ENNReal
variable {ι β γ δ : Type} {nil : β}

/-- Independent draws at the names in a list, and nil elsewhere. -/
def spread (nil : β) (P : ι → PMF β) : List ι → PMF (ι → β)
  | [] => .pure fun _ => nil
  | j :: S => (P j).bind fun b => (spread nil P S).map (update · j b)
theorem spread_congr {P P' : ι → PMF β} {j : ι} (hP : ∀ i, i ≠ j → P' i = P i) : ∀ (S : List ι) (φ : (ι → β) → ℝ≥0∞),
    (∀ s b, φ (update s j b) = φ s) → mean (spread nil P' S) φ = mean (spread nil P S) φ
  | [], _, _ => rfl
  | i :: S, φ, h => by
    simp only [spread, mean_bind, mean_map]
    by_cases e : i = j
    · subst e; simp only [h, mean_const]; exact spread_congr hP S φ h
    · rw [hP i e]
      exact congrArg _ (funext fun b => spread_congr hP S _ fun s c => by rw [update_comm (Ne.symm e), h])
theorem spread_again (P : ι → PMF β) (j : ι) : ∀ S : List ι, j ∈ S ∨ P j = .pure nil → ∀ φ : (ι → β) → ℝ≥0∞,
    mean (spread nil P S) φ = mean (P j) fun b => mean (spread nil P S) fun s => φ (update s j b)
  | [], h, φ => by simp [spread, h.resolve_left (by simp)]
  | i :: S, h, φ => by
    simp only [spread, mean_bind, mean_map]
    by_cases e : i = j
    · subst e; simp only [update_idem, mean_const]
    · rw [mean_comm (P j)]
      refine congrArg _ (funext fun b => ?_)
      rw [spread_again P j S (h.imp_left fun m => (List.mem_cons.1 m).resolve_left (Ne.symm e))]
      simp only [update_comm e]
theorem spread_nil {P : ι → PMF β} (h : ∀ i, P i = .pure nil) : ∀ S : List ι, spread nil P S = .pure fun _ => nil
  | [] => rfl
  | i :: S => by
    have : update (fun _ : ι => nil) i nil = fun _ => nil := update_eq_self i _
    rw [spread, h, spread_nil h S, PMF.pure_bind, PMF.pure_map, this]
/-- A step that reads and writes the value at j alone. K' gives what the step shows, with the data δ that fix the new laws P'. -/
theorem spread_one {P : ι → PMF β} {S : List ι} {j : ι} (hj : j ∈ S) (K : β → PMF (γ × β)) (K' : PMF δ) (f : δ → γ) (P' : δ → ι → PMF β)
    (comm : (P j).bind K = K'.bind fun r => (P' r j).map (f r, ·)) (others : ∀ r ∈ K'.support, ∀ i, i ≠ j → P' r i = P i)
    (φ : γ → (ι → β) → ℝ≥0∞) : mean (spread nil P S) (fun s => mean (K (s j)) fun r => φ r.1 (update s j r.2)) =
      mean K' fun r => mean (spread nil (P' r) S) (φ (f r)) := by
  calc _ = mean (P j) fun b => mean (K b) fun r => mean (spread nil P S) fun s => φ r.1 (update s j r.2) := by
        rw [spread_again P j S (.inl hj)]
        simp only [update_self, update_idem]
        exact congrArg _ (funext fun b => mean_comm ..)
    _ = mean K' fun r => mean (P' r j) fun b => mean (spread nil P S) fun s => φ (f r) (update s j b) := by
        simpa only [mean_bind, mean_map] using congrArg (mean · fun r => mean (spread nil P S) fun s => φ r.1 (update s j r.2)) comm
    _ = _ := mean_congr _ fun r hr => by
        rw [spread_again (P' r) j S (.inl hj)]
        exact congrArg _ (funext fun b => (spread_congr (others r hr) S _ fun s c => by rw [update_idem]).symm)
/-- If each step keeps the reading of the hidden values, both hosts give one law of result and public state. -/
theorem late_run {Q α σ β' : Type} {R : Q → Type} {h : (x : Q) → σ × β → PMF (R x × σ × β)} {h' : (x : Q) → σ × β' → PMF (R x × σ × β')}
    {P : σ × β' → PMF β} {Inv : σ × β' → Prop} (keep : ∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2)
    (comm : ∀ x s, Inv s → ∀ φ : R x × σ × β → ℝ≥0∞, mean (P s) (fun b => mean (h x (s.1, b)) φ) =
      mean (h' x s) fun r => mean (P r.2) fun b => φ (r.1, r.2.1, b)) (φ : α → σ → ℝ≥0∞) (p : Prog Q R α) :
    ∀ s, Inv s → mean (P s) (fun b => mean (lawWith h p (s.1, b)) fun r => φ r.1 r.2.1) = mean (lawWith h' p s) fun r => φ r.1 r.2.1 := by
  induction p with
  | ret b => intro s _; simp [lawWith]
  | draw l k ih =>
    intro s ok
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b s ok)
  | ask x k ih =>
    intro s ok
    simp only [lawWith, mean_bind]
    exact (comm x s ok _).trans (mean_congr _ fun r hr => ih r.1 r.2 (keep x s ok r hr))
end RimeCapped.Any.Teams
