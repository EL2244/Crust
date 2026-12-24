import Common.Dist
/-! # Laws of programs, hosts and means -/
noncomputable section
namespace Common.LowBits
open Classical Function
open scoped ENNReal
variable {Q Q' Q'' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

/-! ## Programs form a lawful monad -/
theorem bind_eq (p : Prog Q R α) (f : α → Prog Q R β) : p >>= f = p.bind f := rfl
theorem pure_eq (a : α) : (pure a : Prog Q R α) = .ret a := rfl
theorem bind_ret (p : Prog Q R α) : p.bind .ret = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem bind_bind (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
instance lawfulProg : LawfulMonad (Prog Q R) :=
  LawfulMonad.mk' _ (id_map := bind_ret) (pure_bind := fun _ _ => rfl) (bind_assoc := bind_bind)

/-! ## Hosts -/
theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (bind_bind ..).symm
theorem serve_pure (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (a : α) (s : σ) :
    (pure a : Prog Q R α).serve h s = pure (a, s) := rfl
theorem serve_sample (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : PMF α) (s : σ) :
    (sample p : Prog Q R α).serve h s = (·, s) <$> sample p := rfl
theorem serve_call (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (s : σ) : (call x).serve h s = h x s := bind_ret _
theorem via_bind (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p >>= f).via h = p.via h >>= fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (congrArg _ (funext ih)).trans (bind_bind ..).symm
theorem via_pure (h : (x : Q) → Prog Q' R' (R x)) (a : α) : (pure a : Prog Q R α).via h = pure a := rfl
theorem via_sample (h : (x : Q) → Prog Q' R' (R x)) (p : PMF α) : (sample p : Prog Q R α).via h = sample p := rfl
theorem via_call (h : (x : Q) → Prog Q' R' (R x)) (x : Q) : (call x).via h = h x := bind_ret _
theorem via_map (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → β) : (f <$> p).via h = f <$> p.via h :=
  via_bind h p _
theorem via_firstSome (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R (Option α)) (n : ℕ) :
    (firstSome p n).via h = firstSome (p.via h) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [firstSome, via_bind]
    refine congrArg _ (funext fun a => ?_)
    cases a with
    | none => exact ih
    | some a => rfl
theorem via_each (h : (x : Q) → Prog Q' R' (R x)) (n : ℕ) (f : Fin n → Prog Q R α) :
    (each n f).via h = each n fun i => (f i).via h := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, via_bind, ih, via_pure]

/-! ## Laws -/
theorem lawWith_bind (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (p >>= f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b s)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact (congrArg (h x s).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind ..).symm
theorem fixed_bind (g : (x : Q) → R x) (p : Prog Q R α) (f : α → Prog Q R β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_pure (g : (x : Q) → R x) (a : α) : fixed g (pure a : Prog Q R α) = .pure a := rfl
theorem fixed_sample (g : (x : Q) → R x) (p : PMF α) : fixed g (sample p : Prog Q R α) = p := PMF.bind_pure p
theorem fixed_call (g : (x : Q) → R x) (x : Q) : fixed g (call x) = .pure (g x) := rfl
theorem fixed_map (g : (x : Q) → R x) (p : Prog Q R α) (f : α → β) : fixed g (f <$> p) = (fixed g p).map f :=
  fixed_bind g p _
theorem fixed_each (g : (x : Q) → R x) (n : ℕ) (f : Fin n → Prog Q R α) :
    fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fixed_bind, ih]; rfl
theorem fixed_via (g : (x : Q) → R x) (g' : (x : Q') → R' x) (p : Prog Q R α) :
    fixed g' (p.via fun x => pure (g x)) = fixed g p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact ih _

/-! ## Means -/
theorem mean_pure (a : α) (g : α → ℝ≥0∞) : mean (.pure a) g = g a := by
  rw [mean, tsum_eq_single a fun b hb => by rw [PMF.pure_apply, if_neg hb, zero_mul]]; simp
theorem mean_bind (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) : mean (p.bind f) g = mean p fun a => mean (f a) g := by
  simp only [mean, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem mean_map (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) : mean (p.map f) g = mean p fun a => g (f a) := by
  simp only [PMF.map, mean_bind, comp, mean_pure]
theorem mean_mono_on {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) : mean p f ≤ mean p g :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases ha : p a = 0
    · simp [ha]
    · exact mul_le_mul_right (h a ha) _
theorem mean_mono {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : mean p f ≤ mean p g := mean_mono_on fun a _ => h a
theorem mean_add (p : PMF α) (f g : α → ℝ≥0∞) : mean p (fun a => f a + g a) = mean p f + mean p g := by
  simp only [mean, mul_add, ENNReal.tsum_add]
theorem mean_const (p : PMF α) (c : ℝ≥0∞) : mean p (fun _ => c) = c := by
  rw [mean, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem mean_mul (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : mean p (fun a => c * f a) = c * mean p f := by
  simp only [mean, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem mean_comm (p : PMF α) (p' : PMF β) (f : α → β → ℝ≥0∞) :
    mean p (fun a => mean p' (f a)) = mean p' fun b => mean p fun a => f a b := by
  simp only [mean, ← ENNReal.tsum_mul_left, mul_left_comm (p _)]
  exact ENNReal.tsum_comm
theorem mean_le {p : PMF α} {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ c) : mean p f ≤ c :=
  (mean_mono_on h).trans (mean_const p c).le
/-- The indicator of a proposition. -/
def oneIf (P : Prop) : ℝ≥0∞ := if P then 1 else 0
theorem oneIf_le_one (P : Prop) : oneIf P ≤ 1 := by unfold oneIf; split_ifs <;> simp
theorem oneIf_mono {P P' : Prop} (h : P → P') : oneIf P ≤ oneIf P' := by
  unfold oneIf; split_ifs with h1 h2
  exacts [le_rfl, absurd (h h1) h2, zero_le_one, le_rfl]
theorem oneIf_or (P P' : Prop) : oneIf (P ∨ P') ≤ oneIf P + oneIf P' := by
  by_cases h : P <;> by_cases h' : P' <;> simp [oneIf, h, h']
theorem mean_oneIf_ne_top (p : PMF α) (E : α → Prop) : mean p (fun a => oneIf (E a)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le fun _ _ => oneIf_le_one _)
theorem apply_true (p : PMF Prop) : p True = mean p oneIf := by
  rw [mean, tsum_eq_single True fun b hb => by rw [oneIf, if_neg fun h => hb (eq_true h), mul_zero]]; simp [oneIf]
theorem outer_eq (p : PMF α) (E : α → Prop) : p.toOuterMeasure {x | E x} = mean p fun a => oneIf (E a) := by
  rw [PMF.toOuterMeasure_apply, mean]
  refine tsum_congr fun a => ?_
  by_cases h : E a <;> simp [oneIf, h, Set.indicator]
end Common.LowBits
