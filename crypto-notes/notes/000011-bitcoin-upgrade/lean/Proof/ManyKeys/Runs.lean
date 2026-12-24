import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-! Three rules for programs that run against an oracle fixed by a sample `ω` and the state. -/
open Sylvanite Classical ENNReal
noncomputable section
namespace Upgrade.ManyKeys
variable {Q S Ω α : Type} {R : Q → Type} (step : S → ∀ q, R q → S)

/-- The mean of `F` at the end of a run. -/
def ev (ans : S → ∀ q, R q) (c : Comp Q R α) (s : S) (F : α × S → ℝ≥0∞) : ℝ≥0∞ :=
  Ex (c.run (fun q s => PMF.pure (ans s q, step s q (ans s q))) s) F

variable {step} {ans : S → ∀ q, R q} {F : α × S → ℝ≥0∞}
theorem ev_pure (a : α) (s) : ev step ans (.pure a) s F = F (a, s) := ex_pure _ _
theorem ev_query (q k s) : ev step ans (.query q k) s F = ev step ans (k (ans s q)) (step s q (ans s q)) F := by
  simp only [ev, Comp.run, PMF.pure_bind]
theorem ev_sample {β} (p : PMF β) (k s) : ev step ans (.sample p k) s F = Ex p fun b => ev step ans (k b) s F :=
  ex_bind _ _ _
theorem ev_le_one (h : ∀ o, F o ≤ 1) (c s) : ev step ans c s F ≤ 1 := ex_le_of_le _ fun o _ => h o
theorem ev_bind {β} (c : Comp Q R β) (f : β → Comp Q R α) (s) :
    ev step ans (c >>= f) s F = ev step ans c s fun o => ev step ans (f o.1) o.2 F := by
  induction c generalizing s with
  | pure a => rw [ev_pure]; rfl
  | query q k ih => rw [ev_query, ← ih]; exact ev_query ..
  | sample p k ih => rw [ev_sample]; simp only [← ih]; exact ev_sample ..

theorem ex_comm {β} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    (Ex p fun a => Ex q fun b => f a b) = Ex q fun b => Ex p fun a => f a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]; simp only [mul_left_comm]
theorem ex_tsum {ι : Type} (μ : PMF Ω) (f : ι → Ω → ℝ≥0∞) : Ex μ (fun ω => ∑' a, f a ω) = ∑' a, Ex μ (f a) := by
  simp only [Ex, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem ex_mul (μ : PMF Ω) (c : ℝ≥0∞) (f : Ω → ℝ≥0∞) : Ex μ (fun ω => c * f ω) = c * Ex μ f := by
  simp only [mul_comm c, ex_mul_const]
theorem ex_le (μ : PMF Ω) {f g : Ω → ℝ≥0∞} (h : ∀ ω, f ω ≤ g ω) : Ex μ f ≤ Ex μ g := ex_mono _ fun ω _ => h ω
theorem split {ι : Type} (a : ι) (f : ι → ℝ≥0∞) : f a = ∑' b, (if a = b then 1 else 0) * f b := by
  rw [tsum_eq_single a] <;> simp +contextual [eq_comm]

/-- Moving fresh parts of the sample as the run goes on changes nothing. -/
theorem moved (μ : PMF Ω) (ans : Ω → S → ∀ q, R q) (eff : S → Ω → Ω) (effq : S → Q → Ω → Ω) (rel : S → Ω → Ω → Prop)
    (inv : ∀ s f, Ex μ (fun ω => f (eff s ω)) = Ex μ f) (nxt : ∀ s q a, eff (step s q a) = effq s q)
    (anti : ∀ s q a x y, rel (step s q a) x y → rel s x y ∧ ans x s q = ans y s q)
    (fresh : ∀ s q ω, rel s (eff s ω) (effq s q ω)) (c : Comp Q R α) (s : S) (g : Ω → ℝ≥0∞)
    (hg : ∀ x y, rel s x y → g x = g y) :
    Ex μ (fun x => g x * ev step (ans x) c s F) =
      Ex μ fun ω => g (eff s ω) * ev step (fun s q => ans (effq s q ω) s q) c s F := by
  induction c generalizing s g with
  | pure a => simp only [ev_pure]; exact (inv s fun x => g x * F (a, s)).symm
  | sample p k ih =>
    simp only [ev_sample, ← ex_mul p]
    rw [ex_comm, ex_comm μ]; exact ex_congr _ fun b _ => ih b s g hg
  | query q k ih =>
    simp only [ev_query]
    have l := fun x => split (ans x s q) fun a => ev step (ans x) (k a) (step s q a) F
    have r := fun ω => split (ans (effq s q ω) s q) fun a =>
      ev step (fun s q => ans (effq s q ω) s q) (k a) (step s q a) F
    simp only [l, r, ← ENNReal.tsum_mul_left, ex_tsum, ← mul_assoc]
    refine tsum_congr fun a => ?_
    rw [ih a _ (fun x => g x * if ans x s q = a then 1 else 0) fun x y h => by
      rw [hg x y (anti _ _ _ _ _ h).1, (anti _ _ _ _ _ h).2]]
    simp only [nxt, hg _ _ (fresh s q _)]

/-- A run in which each counted query is bad with probability at most `Λ`, given what earlier answers depend on. -/
theorem bad_le (μ : PMF Ω) (ans : Ω → S → ∀ q, R q) (ok : Ω → S → Prop) (bad : Ω → S → Q → Prop)
    (rel : S → Ω → Ω → Prop) (w : Q → ℕ) (Λ : Ω → ℝ≥0∞) (eqv : ∀ s, Equivalence (rel s))
    (oks : ∀ ω s q a, ok ω (step s q a) ↔ ok ω s ∧ ¬ bad ω s q)
    (anti : ∀ s q a x y, rel (step s q a) x y → rel s x y) (ind : ∀ s q a b, rel (step s q a) = rel (step s q b))
    (same : ∀ s q a x y, rel (step s q a) x y → ok x (step s q a) → ok y (step s q a) → ans x s q = ans y s q)
    (rare : ∀ s q (g : Ω → ℝ≥0∞), (∀ x y, rel s x y → g x = g y) →
      Ex μ (fun ω => if ok ω s ∧ bad ω s q then g ω else 0) ≤ w q * Ex μ fun ω => g ω * Λ ω)
    {c : Comp Q R α} {n : ℕ} (hc : c.Cost w n) (s : S) (g : Ω → ℝ≥0∞) (hg : ∀ x y, rel s x y → g x = g y) :
    Ex μ (fun ω => if ok ω s then g ω * ev step (ans ω) c s (fun o => if ok ω o.2 then 0 else 1) else 0)
      ≤ n * Ex μ fun ω => g ω * Λ ω := by
  induction hc generalizing s g with
  | pure a n => exact (ex_le_of_le _ fun ω _ => by split_ifs with h <;> simp [ev_pure, *]).trans (zero_le (a := _))
  | sample p k n _ ih =>
    refine le_trans (le_of_eq ?_) (ex_le_of_le p fun b _ => ih b s g hg)
    rw [ex_comm]; refine ex_congr _ fun ω _ => ?_
    split_ifs <;> simp [ev_sample, ex_mul, ex_const]
  | query q k n _ ih =>
    let P a x := ∃ y, rel (step s q a) x y ∧ ok y (step s q a) ∧ ans y s q = a
    let G a x := if P a x then g x else 0
    have uniq : ∀ a b x, P a x → P b x → a = b := by
      rintro a b x ⟨y, r, o, rfl⟩ ⟨z, r', o', e⟩
      rw [ind s q b (ans y s q)] at r'
      rw [← e]; exact same s q _ y z ((eqv _).trans ((eqv _).symm r) r') o ((oks ..).2 ((oks ..).1 o'))
    have sum : ∀ x, ∑' a, G a x ≤ g x := fun x => by
      by_cases h : ∃ a, P a x
      · obtain ⟨a, h⟩ := h
        rw [tsum_eq_single a fun b e => ite_eq_right fun k => e (uniq _ _ _ k h)]; exact (ite_eq_left h).le
      · simp [G, not_exists.1 h]
    have resp : ∀ a x y, rel (step s q a) x y → G a x = G a y := fun a x y r => by
      have : P a x ↔ P a y := exists_congr fun z => and_congr_left fun _ =>
        ⟨(eqv _).trans ((eqv _).symm r), (eqv _).trans r⟩
      simp only [G, this, hg x y (anti _ _ _ _ _ r)]
    calc _ ≤ Ex μ fun ω => (if ok ω s ∧ bad ω s q then g ω else 0) + ∑' a, if ok ω (step s q a) then
          G a ω * ev step (ans ω) (k a) (step s q a) (fun o => if ok ω o.2 then 0 else 1) else 0 := by
          refine ex_le _ fun ω => ?_
          by_cases o : ok ω s
          swap; · simp [o]
          by_cases b : bad ω s q
          · simp only [o, b, and_self, ite_true]
            refine le_add_right (mul_le_of_le_one_right' (ev_le_one (fun _ => ?_) _ _))
            split_ifs <;> simp
          · have o' := (oks ω s q (ans ω s q)).2 ⟨o, b⟩
            refine le_add_left (le_trans (le_of_eq ?_) (ENNReal.le_tsum (ans ω s q)))
            have hp : P (ans ω s q) ω := ⟨ω, (eqv _).refl _, o', rfl⟩
            simp only [o, o', ite_true, ev_query, G, hp]
      _ ≤ w q * Ex μ (fun ω => g ω * Λ ω) + n * Ex μ fun ω => g ω * Λ ω := by
          rw [ex_add, ex_tsum]
          refine add_le_add (rare s q g hg) ((ENNReal.tsum_le_tsum fun a => ih a _ _ (resp a)).trans ?_)
          rw [ENNReal.tsum_mul_left, ← ex_tsum]
          gcongr
          exact ex_le _ fun ω => by rw [ENNReal.tsum_mul_right]; gcongr; exact sum ω
      _ = _ := by push_cast; ring

/-- Two oracles that agree while `I` holds. -/
theorem until_le (ans' : S → ∀ q, R q) (I : S → Prop) (anti : ∀ s q a, I (step s q a) → I s)
    (same : ∀ s q, I (step s q (ans s q)) → ans s q = ans' s q) (c : Comp Q R α) (s : S) :
    ev step ans c s (fun o => if I o.2 then F o else 0) ≤ ev step ans' c s F := by
  induction c generalizing s with
  | pure a => simp only [ev_pure]; split_ifs <;> simp
  | sample p k ih => simp only [ev_sample]; exact ex_le _ fun b => ih b s
  | query q k ih =>
    simp only [ev_query]
    by_cases h : I (step s q (ans s q))
    · rw [← same s q h]; exact ih _ _
    · refine le_trans (ex_le_of_le _ fun o ho => ?_) zero_le
      rw [ite_eq_right (Comp.run_inv _ (¬ I ·) (fun q s n o ho => ?_) _ _ h o ho)]
      obtain rfl : o = _ := by simpa using ho
      exact fun i => n (anti _ _ _ i)

/-- An invariant of the run. -/
theorem ev_congr_inv {G : α × S → ℝ≥0∞} (I : S → Prop) (keep : ∀ s q, I s → I (step s q (ans s q)))
    (h : ∀ o, I o.2 → F o ≤ G o) (c : Comp Q R α) (s : S) (hs : I s) : ev step ans c s F ≤ ev step ans c s G :=
  ex_mono _ fun o ho => h o (Comp.run_inv _ I (fun q s n o ho => by
    obtain rfl : o = _ := by simpa using ho
    exact keep _ _ n) _ _ hs o ho)

end Upgrade.ManyKeys
