import Common.Hops.Main
import Common.Tools.Given
import Common.Tools.Mean
/-! # Cells read through a function, with their law given what has shown -/
noncomputable section
namespace Ogive.Three.Proof.RowsStep
open Classical Function Common Common.Hop
open scoped ENNReal
variable {X Y Q α σ Z : Type} {R : Q → Type} {V : Z → Type}

/-- A draw splits into its image and a draw given the image. -/
theorem avg_split (p : PMF X) (f : X → Y) (F : Y → X → ℝ≥0∞) :
    avg p (fun x => F (f x) x) = avg (p.map f) fun y => avg (given p (f · = y)) (F y) := by
  have e (y : Y) : p.map f y * mean (given p fun x => f x = y) (F y) = mean p fun x => if f x = y then F y x else 0 := by
    have := mul_mean_given p (fun x => f x = y) (F y)
    convert this using 2
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  show mean p _ = ∑' y, p.map f y * mean (given p fun x => f x = y) (F y)
  rw [tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f x) fun y hy => if_neg hy.symm, if_pos rfl]
theorem lazy_law_congr {μ μ' : (z : Z) → PMF (V z)} (p : Prog Z V α) (T : Tab V) (h : ∀ z, T z = none → μ z = μ' z) : lazy μ p T = lazy μ' p T := by
  induction p generalizing T with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b T h)
  | ask z k ih =>
    cases e : T z with
    | some v => simp only [lazy, e]; exact ih v T h
    | none =>
      simp only [lazy, e, h z e]
      refine congrArg _ (funext fun v => ih v _ fun z' hz => h z' ?_)
      by_cases c : z' = z
      · subst c; simp at hz
      · rwa [update_of_ne c] at hz
variable [∀ z, Countable (V z)]
theorem lazy_le_of_fixed (μ : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool} (h : ∀ g, fixed g p true ≤ fixed g p' true) :
    lazy μ p (fun _ => none) true ≤ lazy μ p' (fun _ => none) true := by
  have := Hop.lazy_le μ p p' (.ret false) 1 0 fun g => by simpa [fixed] using h g
  simpa [lazy] using this
omit [∀ z, Countable (V z)] in
theorem lazy_call_bind (μ : (z : Z) → PMF (V z)) (z : Z) (k : V z → Prog Z V Bool) :
    lazy μ (call z >>= k) (fun _ => none) true = avg (μ z) fun x => lazy μ (k x) (update (fun _ => none) z (some x)) true := bind_true _ _
/-- A read through f, then the rest under the law given the image. -/
theorem lazy_peek (μ : (z : Z) → PMF (V z)) (z : Z) (f : V z → Y) (K : Y → Prog Z V Bool) :
    lazy μ (call z >>= fun x => K (f x)) (fun _ => none) true ≤
      avg ((μ z).map f) fun y => lazy (update μ z (given (μ z) (f · = y))) (K y) (fun _ => none) true := by
  rw [lazy_call_bind, avg_split (μ z) f fun y x => lazy μ (K y) (update (fun _ => none) z (some x)) true]
  refine avg_le_avg fun y _ => le_trans (le_of_eq ?_)
    (lazy_le_of_fixed (update μ z (given (μ z) (f · = y))) (p := call z >>= fun _ => K y) fun g => le_rfl)
  rw [lazy_call_bind, update_self]
  refine congrArg _ (funext fun x => congrArg (· true) (lazy_law_congr _ _ fun z' hz => ?_))
  by_cases c : z' = z
  · subst c; simp at hz
  · rw [update_of_ne c]
/-- A simulation in which each step either reads no cell, or reads one cell through a function. Inv relates a state to the laws of the cells. -/
theorem peek_le (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool) (h' : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞)
    (Dead : σ → Prop) (Inv : σ → ((z : Z) → PMF (V z)) → Prop)
    (stay : ∀ x s, Dead s → ∃ r, h x s = pure (r, s)) (lost : ∀ a s, Dead s → l a s = pure false)
    (last : ∀ a s μ, Inv s μ → ∀ g, fixed g (l a s) true ≤ fin a s)
    (step : ∀ x s μ, Inv s μ → (∃ D, (∀ g, fixed g (h x s) = D) ∧ h' x s = D ∧ ∀ y ∈ D.support, Dead y.2 ∨ Inv y.2 μ) ∨
      ∃ (z : Z) (Y : Type) (f : V z → Y) (φ : Y → R x × σ), (∀ g, fixed g (h x s) = .pure (φ (f (g z)))) ∧ h' x s = ((μ z).map f).map φ ∧
        ∀ y ∈ ((μ z).map f).support, Dead (φ y).2 ∨ Inv (φ y).2 (update μ z (given (μ z) (f · = y))))
    (p : Prog Q R α) : ∀ s μ, Dead s ∨ Inv s μ → lazy μ (p.serve h s >>= fun r => l r.1 r.2) (fun _ => none) true ≤ val h' fin p s := by
  have zero (p : Prog Q R α) (s) (d : Dead s) (g) : fixed g (p.serve h s >>= fun r => l r.1 r.2) true = 0 := by
    induction p with
    | ret a => show fixed g (l a s) true = 0; rw [lost a s d]; simp [fixed_pure]
    | draw q k ih => show (q.bind fun b => fixed g ((k b).serve h s >>= _)) true = 0; rw [bind_true]; simp only [ih]; exact avg_const ..
    | ask x k ih => obtain ⟨r, e⟩ := stay x s d; show fixed g ((h x s).bind _ >>= _) true = 0; rw [e]; exact ih r
  have const (μ) {q : Prog Z V Bool} {c : ℝ≥0∞} (e : ∀ g, fixed g q true ≤ c) : lazy μ q (fun _ => none) true ≤ c := by
    have := Hop.lazy_le μ q (.ret false) (.ret false) 1 c fun g => (e g).trans le_add_self
    simpa [lazy] using this
  induction p with
  | ret a =>
    rintro s μ (d | i)
    · exact (const μ fun g => (zero _ s d g).le).trans zero_le
    · rw [val_ret]; exact const μ (last a s μ i)
  | draw q k ih =>
    intro s μ i; rw [val_draw]
    exact (bind_true q fun b => lazy μ ((k b).serve h s >>= fun r => l r.1 r.2) fun _ => none).le.trans (avg_le_avg fun b _ => ih b s μ i)
  | ask x k ih =>
    rintro s μ (d | i)
    · exact (const μ fun g => (zero _ s d g).le).trans zero_le
    have e (g) : fixed g ((Prog.ask x k).serve h s >>= fun r => l r.1 r.2) =
        (fixed g (h x s)).bind fun y => fixed g ((k y.1).serve h y.2 >>= fun r => l r.1 r.2) := by
      show fixed g ((h x s >>= _) >>= _) = _
      simp only [fixed_bind, PMF.bind_bind]
    rw [val_ask]
    rcases step x s μ i with ⟨D, hD, hD', keep⟩ | ⟨z, Y, f, φ, hf, hf', keep⟩
    · refine (lazy_le_of_fixed μ (p' := sample D >>= fun y => (k y.1).serve h y.2 >>= fun r => l r.1 r.2) fun g => by rw [e, hD]; rfl).trans ?_
      rw [hD']
      exact (bind_true D fun y => lazy μ ((k y.1).serve h y.2 >>= fun r => l r.1 r.2) fun _ => none).le.trans
        (avg_le_avg fun y hy => ih y.1 y.2 μ (keep y hy))
    · refine (lazy_le_of_fixed μ (p' := call z >>= fun v => (k (φ (f v)).1).serve h (φ (f v)).2 >>= fun r => l r.1 r.2)
        fun g => by rw [e, hf, PMF.pure_bind]; rfl).trans ?_
      refine (lazy_peek μ z f fun y => (k (φ y).1).serve h (φ y).2 >>= fun r => l r.1 r.2).trans ?_
      rw [hf', avg_map _ φ]
      exact avg_le_avg fun y hy => ih _ _ _ (keep y hy)

/-! ## Laws that shifts keep -/
variable [AddCommGroup X] [AddCommGroup Y]
/-- Each shift in K keeps the law. -/
def Steady (K : X → Prop) (p : PMF X) : Prop := ∀ k, K k → ∀ x, p (x + k) = p x
theorem steady_unif [Fintype X] (K : X → Prop) : Steady K (unif X) := fun _ _ _ => by simp
theorem Steady.mono {K K' : X → Prop} {p : PMF X} (h : Steady K p) (s : ∀ k, K' k → K k) : Steady K' p := fun k hk => h k (s k hk)
theorem Steady.map {K : X → Prop} {H : Y → Prop} {p : PMF X} (h : Steady K p) (f : X → Y) (onto : ∀ y, H y → ∃ k, K k ∧ ∀ x, f (x + k) = f x + y) :
    Steady H (p.map f) := fun y hy y' => by
  obtain ⟨k, hk, e⟩ := onto y hy
  rw [PMF.map_apply, PMF.map_apply, ← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.coe_addRight, e, add_left_inj, h k hk]
theorem Steady.given {W : Type} {K : X → Prop} {p : PMF X} (h : Steady K p) (f : X → W) (y : W) :
    Steady (fun k => K k ∧ ∀ x, f (x + k) = f x) (given p (f · = y)) := fun k hk x => by
  by_cases z : p.toOuterMeasure {x | f x = y} = 0
  · rw [given_of_null z]; exact h k hk.1 x
  · rw [given_apply z, given_apply z, hk.2, h k hk.1]
theorem pmf_eq_of_le {W : Type} {p p' : PMF W} (h : ∀ x, p x ≤ p' x) : p = p' := PMF.ext fun x => by
  by_contra ne
  have := ENNReal.tsum_lt_tsum (i := x) (by rw [p.tsum_coe]; exact ENNReal.one_ne_top) h (lt_of_le_of_ne (h x) ne)
  rw [p.tsum_coe, p'.tsum_coe] at this; exact lt_irrefl _ this
/-- Two laws that the shifts in H keep, and whose values differ by such shifts, are equal. -/
theorem Steady.unique {H : Y → Prop} {p p' : PMF Y} (h : Steady H p) (h' : Steady H p')
    (near : ∀ y ∈ p.support, ∀ y' ∈ p'.support, H (y - y') ∧ H (y' - y)) : p = p' := by
  obtain ⟨a, ha⟩ := p.support_nonempty; obtain ⟨b, hb⟩ := p'.support_nonempty
  have one (y) (hy : y ∈ p.support) : p y = p b ∧ p' y = p' b :=
    ⟨by rw [← h _ (near y hy b hb).2 y, add_sub_cancel], by rw [← h' _ (near y hy b hb).1 b, add_sub_cancel]⟩
  have two (y) (hy : y ∈ p'.support) : p y = p a ∧ p' y = p' a :=
    ⟨by rw [← h _ (near a ha y hy).2 a, add_sub_cancel], by rw [← h' _ (near a ha y hy).1 y, add_sub_cancel]⟩
  rcases le_total (p b) (p' b) with c | c
  · refine pmf_eq_of_le fun y => ?_
    by_cases hy : y ∈ p.support
    · rw [(one y hy).1, (one y hy).2]; exact c
    · rw [not_not.1 hy]; exact zero_le
  · refine (pmf_eq_of_le fun y => ?_).symm
    by_cases hy : y ∈ p'.support
    · rw [(two y hy).1, (two y hy).2, (one a ha).1, (one a ha).2]; exact c
    · rw [not_not.1 hy]; exact zero_le
end Ogive.Three.Proof.RowsStep
