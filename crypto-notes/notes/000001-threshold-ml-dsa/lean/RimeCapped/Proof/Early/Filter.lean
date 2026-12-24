import RimeCapped.Proof.Early.Cells
import Common.Tools.Given
/-! # A host with hidden cells against a host on public states

The middle host keeps, in place of each hidden cell, its law given all replies so far. It is then compared with a host on public states alone,
one step at a time, with a factor and an error that a budget in the state bounds. -/
noncomputable section
namespace RimeCapped.Early
open Classical Finset Function Common
open scoped ENNReal
variable {Q α β γ σ τ ι I : Type} {R : Q → Type}

/-- Each test of p lies below k times that of p' plus ε, and each test of p' lies below k times the sum of that of p and ε. -/
def Beneath (k ε : ℝ≥0∞) (p p' : PMF α) : Prop :=
  ∀ F : α → ℝ≥0∞, (∀ a, F a ≤ 1) → mean p F ≤ k * mean p' F + ε ∧ mean p' F ≤ k * (mean p F + ε)
theorem Beneath.of_ratio {k : ℝ≥0∞} {p p' : PMF α} (h : RatioLe k p p') (h' : RatioLe k p' p) : Beneath k 0 p p' := fun F _ => by
  simpa using ⟨h.mean_le F, h'.mean_le F⟩
theorem Beneath.of_eq {p p' : PMF α} (h : p = p') : Beneath 1 0 p p' := h ▸ .of_ratio (.refl p) (.refl p)
theorem Beneath.map {k ε : ℝ≥0∞} {p p' : PMF α} (h : Beneath k ε p p') (f : α → β) : Beneath k ε (p.map f) (p'.map f) := fun F l => by
  simpa only [mean_map] using h _ fun a => l (f a)
theorem Beneath.mono {k k' ε ε' : ℝ≥0∞} {p p' : PMF α} (h : Beneath k ε p p') (hk : k ≤ k') (he : ε ≤ ε') : Beneath k' ε' p p' := fun F l =>
  ⟨(h F l).1.trans (by gcongr), (h F l).2.trans (by gcongr)⟩

/-- Factors multiply and errors add along a run, within the budgets K and E. -/
theorem beneath_run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (π : σ → τ) {K E : I → ℝ≥0∞}
    {Inv : I → σ → Prop} (one : ∀ i, 1 ≤ K i) (step : ∀ x s i, Inv i s → ∃ k ε i', k * K i' ≤ K i ∧ ε + E i' ≤ E i ∧
      Beneath k ε ((h x s).map fun r => (r.1, π r.2)) (h' x (π s)) ∧ ∀ r ∈ (h x s).support, Inv i' r.2) (p : Prog Q R α) :
    ∀ s i, Inv i s → Beneath (K i) (E i) ((lawWith h p s).map Prod.fst) ((lawWith h' p (π s)).map Prod.fst) := by
  induction p with
  | ret a => exact fun s i _ => (Beneath.of_eq (by simp [lawWith, PMF.pure_map])).mono (one i) zero_le
  | draw l k ih =>
    intro s i hs F hF
    simp only [lawWith, mean_map, mean_bind] at ih ⊢
    refine ⟨?_, ?_⟩
    · rw [← mean_mul, ← mean_add_const]
      exact mean_mono _ fun b _ => by simpa only [mean_map] using (ih b s i hs F hF).1
    · rw [← mean_add_const, ← mean_mul]
      exact mean_mono _ fun b _ => by simpa only [mean_map] using (ih b s i hs F hF).2
  | ask x k ih =>
    intro s i hs F hF
    obtain ⟨c, ε, i', hK, hE, near, keep⟩ := step x s i hs
    let G (r : R x × σ) := mean ((lawWith h (k r.1) r.2).map Prod.fst) F
    let G' (r : R x × τ) := mean ((lawWith h' (k r.1) r.2).map Prod.fst) F
    have e : mean ((lawWith h (.ask x k) s).map Prod.fst) F = mean (h x s) G := by simp only [lawWith, mean_map, mean_bind, G]
    have e' : mean ((lawWith h' (.ask x k) (π s)).map Prod.fst) F = mean (h' x (π s)) G' := by
      simp only [lawWith, mean_map, mean_bind, G']
    rw [e, e']
    refine ⟨?_, ?_⟩
    · calc _ ≤ mean (h x s) fun r => min 1 (K i' * G' (r.1, π r.2)) + E i' := mean_mono _ fun r hr => by
            rw [← min_add_add_right]
            exact le_min ((mean_le_one _ hF).trans le_self_add) (ih r.1 r.2 i' (keep r hr) F hF).1
        _ = mean ((h x s).map fun r => (r.1, π r.2)) (fun r => min 1 (K i' * G' r)) + E i' := by rw [mean_add_const, mean_map]
        _ ≤ c * mean (h' x (π s)) (fun r => K i' * G' r) + ε + E i' := by
            gcongr
            exact (near _ fun _ => min_le_left _ _).1.trans (by gcongr; exact mean_mono _ fun _ _ => min_le_right _ _)
        _ ≤ _ := by rw [mean_mul, ← mul_assoc, add_assoc]; gcongr
    · calc _ ≤ c * (mean ((h x s).map fun r => (r.1, π r.2)) G' + ε) := (near _ fun _ => mean_le_one _ hF).2
        _ ≤ c * (K i' * (mean (h x s) G + E i') + K i' * ε) := by
            gcongr
            · rw [mean_map, ← mean_add_const, ← mean_mul]
              exact mean_mono _ fun r hr => (ih r.1 r.2 i' (keep r hr) F hF).2
            · exact le_mul_of_one_le_left' (one i')
        _ ≤ _ := by rw [← mul_add, ← mul_assoc, add_assoc, add_comm (E i')]; gcongr

/-! ## Laws given a reply -/
/-- The law of the second part, given that the first is a. -/
def after (J : PMF (α × β)) (a : α) : PMF β := (given J (·.1 = a)).map Prod.snd
theorem mul_mean_after (J : PMF (α × β)) (a : α) (φ : β → ℝ≥0∞) :
    J.map Prod.fst a * mean (after J a) φ = mean J fun r => ind (r.1 = a) * φ r.2 := by
  rw [after, mean_map, ← mean_ind_eq, mean_map, mean_ind, mul_mean_given]
  exact mean_congr _ fun r _ => by by_cases h : r.1 = a <;> simp [ind, h]
theorem bind_after (J : PMF (α × β)) : (J.map Prod.fst).bind (fun a => (after J a).map (a, ·)) = J := ext_mean fun φ => by
  rw [mean_bind, mean]
  simp only [mean_map, mul_mean_after]
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [tsum_eq_single r.1 fun a ha => by rw [ind_neg (Ne.symm ha), zero_mul, mul_zero], ind_pos rfl, one_mul]
/-- Two laws are equal if their means agree up to constant factors. -/
theorem eq_of_mul_mean {p p' : PMF α} {c c' : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) (h : ∀ φ, c * mean p φ = c' * mean p' φ) : p = p' := by
  have e := h fun _ => 1
  rw [mean_const, mean_const, mul_one, mul_one] at e
  exact ext_mean fun φ => (ENNReal.mul_right_inj h0 h1).1 (e ▸ h φ)

/-! ## The hidden and the middle host -/
variable (touch : Q → τ → ι) (obs : (x : Q) → τ → β → PMF (R x × β)) (next : (x : Q) → τ → R x → τ)
/-- A call reads one cell, gives a reply and a new value of the cell, and the reply fixes the next public state. -/
def hidden (x : Q) (u : τ × (ι → β)) : PMF (R x × τ × (ι → β)) :=
  (obs x u.1 (u.2 (touch x u.1))).map fun r => (r.1, next x u.1 r.1, update u.2 (touch x u.1) r.2)
def joint (x : Q) (u : τ × (ι → PMF β)) : PMF (R x × β) := (u.2 (touch x u.1)).bind (obs x u.1)
def updated (x : Q) (u : τ × (ι → PMF β)) (a : R x) : τ × (ι → PMF β) :=
  (next x u.1 a, update u.2 (touch x u.1) (after (joint touch obs x u) a))
def middle (x : Q) (u : τ × (ι → PMF β)) : PMF (R x × τ × (ι → PMF β)) :=
  ((joint touch obs x u).map Prod.fst).map fun a => (a, updated touch obs next x u a)
theorem hidden_eq_middle [Fintype ι] (p : Prog Q R α) (t : τ) (P : ι → PMF β) :
    ((indep P).bind fun s => (lawWith (hidden touch obs next) p (t, s)).map Prod.fst) =
      (lawWith (middle touch obs next) p (t, P)).map Prod.fst := by
  have := cells Q α (τ × (ι → PMF β)) ι β R (fun x u => touch x u.1)
    (fun x u b => (obs x u.1 b).map fun r => (r.1, updated touch obs next x u r.1, r.2)) (middle touch obs next) (·.2) (fun _ => True)
    (fun x u _ => by
      have e := congrArg (PMF.map fun r => (r.1, updated touch obs next x u r.1, r.2)) (bind_after (joint touch obs x u))
      rw [middle, PMF.bind_map, ← PMF.map_bind]
      refine e.symm.trans ?_
      rw [PMF.map_bind]
      exact congrArg _ (funext fun a => by simp [PMF.map_comp, updated, comp_def]))
    (fun x u _ r hr => ⟨trivial, fun i hi => by
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact update_of_ne hi _ _⟩) p (t, P) trivial
  rw [← this, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [← lawWith_abs (fun u : (τ × (ι → PMF β)) × (ι → β) => (u.1.1, u.2)) (h' := hidden touch obs next) _ p ((t, P), s), PMF.map_comp,
    PMF.map_comp]
  · rfl
  · exact fun x u => by simp [hidden, PMF.map_comp, updated, comp_def]
/-- The hidden host against a host that draws its replies from late on the same public states. -/
theorem beneath_hidden [Fintype ι] (late : (x : Q) → τ → PMF (R x)) {K E : I → ℝ≥0∞} {Inv : I → τ × (ι → PMF β) → Prop} (one : ∀ i, 1 ≤ K i)
    (step : ∀ x u i, Inv i u → ∃ k ε i', k * K i' ≤ K i ∧ ε + E i' ≤ E i ∧ Beneath k ε ((joint touch obs x u).map Prod.fst) (late x u.1) ∧
      ∀ a ∈ ((joint touch obs x u).map Prod.fst).support, Inv i' (updated touch obs next x u a))
    (p : Prog Q R α) (t : τ) (P : ι → PMF β) (i : I) (hi : Inv i (t, P)) :
    Beneath (K i) (E i) ((indep P).bind fun s => (lawWith (hidden touch obs next) p (t, s)).map Prod.fst)
      ((lawWith (fun x t => (late x t).map fun a => (a, next x t a)) p t).map Prod.fst) := by
  rw [hidden_eq_middle]
  refine beneath_run (Inv := Inv) Prod.fst one (fun x u i hi => ?_) p (t, P) i hi
  obtain ⟨k, ε, i', hK, hE, near, keep⟩ := step x u i hi
  refine ⟨k, ε, i', hK, hE, ?_, fun r hr => ?_⟩
  · rw [middle, PMF.map_comp]; exact near.map _
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact keep a ha
end RimeCapped.Early
