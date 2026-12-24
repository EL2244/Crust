import LowerBounds.Copies.Statement.Oracle
import LowerBounds.Copies.Proof.Prob
/-! # An oracle drawn first equals an oracle drawn as it is read -/
noncomputable section
namespace LowerBounds.Copies
open Classical Common Function
open scoped ENNReal
variable {α β : Type} {P : ℕ}

theorem mean_swap (p : PMF α) (p' : PMF β) (f : α → β → ℝ≥0∞) :
    mean p (fun a => mean p' (f a)) = mean p' fun b => mean p fun a => f a b := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

theorem mean_each_succ (ν : PMF α) (n : ℕ) (g : (Fin (n + 1) → α) → ℝ≥0∞) :
    mean (each (n + 1) fun _ => ν) g = mean ν fun a => mean (each n fun _ => ν) fun v => g (Fin.cons a v) := by
  change mean (ν.bind fun a => (each n fun _ => ν).bind fun v => PMF.pure (Fin.cons a v)) g = _
  simp only [mean_bind, mean_pure]

/-- One value of independent draws may be drawn again. -/
theorem mean_each_update (ν : PMF α) : ∀ (n : ℕ) (p : Fin n) (g : (Fin n → α) → ℝ≥0∞),
    mean (each n fun _ => ν) g = mean ν fun c => mean (each n fun _ => ν) fun H => g (update H p c)
  | n + 1, p, g => by
    simp only [mean_each_succ]
    refine Fin.cases ?_ (fun i => ?_) p
    · simp only [Fin.update_cons_zero, mean_const]
    · simp only [← Fin.cons_update]
      exact (congrArg _ (funext fun a => mean_each_update ν n i fun v => g (Fin.cons a v))).trans (mean_swap _ _ _)

abbrev Table (P : ℕ) := Fin P → Option Leak.Poly
variable (ν : PMF Leak.Poly)

/-- The mean over the oracles that agree with the table `T`. -/
def fill (T : Table P) (g : (Fin P → Leak.Poly) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (each P fun _ => ν) fun H => g fun p => (T p).getD (H p)

theorem fill_mono (T : Table P) {g g' : (Fin P → Leak.Poly) → ℝ≥0∞}
    (h : ∀ H, (∀ p v, T p = some v → H p = v) → g H ≤ g' H) : fill ν T g ≤ fill ν T g' :=
  mean_mono fun _ _ => h _ fun p v e => by simp [e]

theorem fill_congr (T : Table P) {g g' : (Fin P → Leak.Poly) → ℝ≥0∞}
    (h : ∀ H, (∀ p v, T p = some v → H p = v) → g H = g' H) : fill ν T g = fill ν T g' :=
  le_antisymm (fill_mono ν T fun H e => (h H e).le) (fill_mono ν T fun H e => (h H e).ge)

theorem fill_const (T : Table P) (c : ℝ≥0∞) : fill ν T (fun _ => c) = c := mean_const _ _

theorem fill_new {T : Table P} {p : Fin P} (h : T p = none) (g : (Fin P → Leak.Poly) → ℝ≥0∞) :
    fill ν T g = mean ν fun c => fill ν (update T p (some c)) g := by
  rw [fill, mean_each_update ν P p]
  refine congrArg _ (funext fun c => congrArg _ (funext fun H => congrArg _ (funext fun x => ?_)))
  by_cases hx : x = p
  · subst hx; simp [h]
  · simp [hx]

/-- The program with the oracle drawn as it is read. -/
def lazily : Asking P α → Table P → PMF ((α × List (Fin P)) × Table P)
  | .ret a, T => PMF.pure ((a, []), T)
  | .draw p k, T => p.bind fun b => lazily (k b) T
  | .ask x k, T => match T x with
    | some v => (lazily (k v) T).map fun r => ((r.1.1, x :: r.1.2), r.2)
    | none => ν.bind fun v => (lazily (k v) (update T x (some v))).map fun r => ((r.1.1, x :: r.1.2), r.2)

theorem fill_logged : ∀ (prog : Asking P α) (T : Table P) (g : (Fin P → Leak.Poly) → α × List (Fin P) → ℝ≥0∞),
    fill ν T (fun H => mean (logged H prog) (g H)) = mean (lazily ν prog T) fun r => fill ν r.2 fun H => g H r.1
  | .ret a, T, g => by simp only [logged, lazily, mean_pure]
  | .draw p k, T, g => by
    simp only [logged, lazily, mean_bind, ← fill_logged (k _) T g]
    exact mean_swap _ _ _
  | .ask x k, T, g => by
    have known : ∀ (T : Table P) v, T x = some v → fill ν T (fun H => mean (logged H (.ask x k)) (g H)) =
        mean (lazily ν (k v) T) fun r => fill ν r.2 fun H => g H (r.1.1, x :: r.1.2) := fun T v e => by
      rw [← fill_logged (k v) T fun H r => g H (r.1, x :: r.2)]
      exact fill_congr ν T fun H hH => by rw [logged, mean_map, hH x v e]
    rw [lazily]
    split
    · next v e => rw [known T v e, mean_map]
    · next e =>
      rw [fill_new ν e, mean_bind]
      exact congrArg _ (funext fun v => by rw [known _ v (by simp), mean_map])

/-- The table grows only at the points that were queried. -/
theorem mem_lazily : ∀ (prog : Asking P α) (T : Table P), ∀ r ∈ (lazily ν prog T).support,
    ∀ p, r.2 p ≠ none → T p ≠ none ∨ p ∈ r.1.2
  | .ret a, T, r, hr, p, hp => by simp only [lazily, PMF.mem_support_pure_iff] at hr; subst hr; exact Or.inl hp
  | .draw q k, T, r, hr, p, hp => by
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact mem_lazily (k b) T r hr p hp
  | .ask x k, T, r, hr, p, hp => by
    rw [lazily] at hr
    split at hr
    · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact (mem_lazily _ T r' hr' p hp).imp_right (List.mem_cons_of_mem _)
    · obtain ⟨v, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      by_cases hx : p = x
      · exact Or.inr (hx ▸ List.mem_cons_self)
      · exact (mem_lazily _ _ r' hr' p hp).imp (by simp [hx]) (List.mem_cons_of_mem _)
end LowerBounds.Copies
