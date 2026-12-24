import Common.Tools.Coupled
/-! # Instances of a host side by side

Each index has an instance with a state of its own. A kernel from ideal states to real states that commutes with each
call bounds the gap for one instance in any context, and the instances are then switched one by one as they are met. -/
noncomputable section
namespace Common.Channels
open Classical Function
open scoped ENNReal
variable {Q σ τ ι α : Type} {R : Q → Type}

/-- The chance that the program returns true beside the host `h`. -/
def win (h : (x : Q) → σ → PMF (R x × σ)) (A : Prog Q R Prop) (s : σ) : ℝ≥0∞ := mean (lawWith h A s) fun r => ind r.1
variable (h : (x : Q) → σ → PMF (R x × σ))
theorem win_ret (a : Prop) (s : σ) : win h (.ret a) s = ind a := by rw [win, lawWith, mean_pure]
theorem win_draw (p : PMF α) (k : α → Prog Q R Prop) (s : σ) : win h (.draw p k) s = mean p fun b => win h (k b) s := by
  rw [win, lawWith, mean_bind]; rfl
theorem win_ask (x : Q) (k : R x → Prog Q R Prop) (s : σ) :
    win h (.ask x k) s = mean (h x s) fun r => win h (k r.1) r.2 := by rw [win, lawWith, mean_bind]; rfl
theorem win_le_one (A : Prog Q R Prop) (s : σ) : win h A s ≤ 1 := mean_le_one _ fun _ => ind_le_one _
theorem spent_zero (A : Prog Q R α) : A.Spent (fun _ => 0) 0 := by
  induction A with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
/-- One instance of `h` for each index. -/
def par (x : ι × Q) (s : ι → σ) : PMF (R x.2 × (ι → σ)) := (h x.2 (s x.1)).map fun r => (r.1, update s x.1 r.2)
theorem win_par_ask (x : ι × Q) (k : R x.2 → Prog (ι × Q) (fun x => R x.2) Prop) (s : ι → σ) :
    win (par h) (.ask x k) s = mean (h x.2 (s x.1)) fun r => win (par h) (k r.1) (update s x.1 r.2) := by
  rw [win_ask, par, mean_map]

/-- A kernel from the states of `h'` to those of `h` that commutes with each call, up to an error that a potential pays. -/
theorem kernel_le (h' : (x : Q) → τ → PMF (R x × τ)) (K : τ → PMF σ) (Inv : ℕ → τ → Prop) (Φ : ℕ → τ → ℝ≥0∞) (c : Q → ℕ)
    (step : ∀ x t n, c x ≤ n → Inv n t → ∃ δ, (∀ F : R x × σ → ℝ≥0∞, (∀ r, F r ≤ 1) →
      mean (K t) (fun a => mean (h x a) F) ≤ mean (h' x t) (fun r => mean (K r.2) fun a => F (r.1, a)) + δ) ∧
      ∀ r ∈ (h' x t).support, Inv (n - c x) r.2 ∧ δ + Φ (n - c x) r.2 ≤ Φ n t)
    (A : Prog Q R Prop) {n : ℕ} (hA : A.Spent c n) {t : τ} (ht : Inv n t) :
    mean (K t) (win h A) ≤ win h' A t + Φ n t := by
  induction A generalizing n t with
  | ret a => simp only [funext (win_ret h a), win_ret, mean_const]; exact le_self_add
  | draw p k ih =>
    simp only [funext (win_draw h p k), win_draw]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hA b) ht
  | ask x k ih =>
    simp only [funext (win_ask h x k), win_ask]
    obtain ⟨δ, hc, hr⟩ := step x t n hA.1 ht
    refine (hc (fun r => win h (k r.1) r.2) fun _ => win_le_one ..).trans ?_
    rw [← mean_add_const, ← mean_add_const]
    refine mean_mono _ fun r m => (add_le_add_left (ih r.1 (hA.2 r.1) (hr r m).1) δ).trans ?_
    rw [add_assoc, add_comm _ δ]
    exact add_le_add_right (hr r m).2 _
theorem kernel_eq (h' : (x : Q) → τ → PMF (R x × τ)) (K : τ → PMF σ) (Inv : τ → Prop)
    (step : ∀ x t, Inv t → (∀ F : R x × σ → ℝ≥0∞,
      mean (K t) (fun a => mean (h x a) F) = mean (h' x t) fun r => mean (K r.2) fun a => F (r.1, a)) ∧
      ∀ r ∈ (h' x t).support, Inv r.2) (A : Prog Q R α) (F : α → ℝ≥0∞) {t : τ} (ht : Inv t) :
    mean (K t) (fun a => mean (lawWith h A a) fun r => F r.1) = mean (lawWith h' A t) fun r => F r.1 := by
  induction A generalizing t with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw p k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b ht
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [(step x t ht).1 fun r => mean (lawWith h (k r.1) r.2) fun r => F r.1]
    exact mean_congr _ fun r m => ih r.1 ((step x t ht).2 r m)

section
variable {Q' σ' : Type} {R' : Q' → Type} (i : ι) (tr : (x : Q) → Prog Q' R' (R x))
/-- The program with all instances but `i` run inside, and the calls of `i` passed on through `tr`. -/
def alone : Prog (ι × Q) (fun x => R x.2) α → (ι → σ) → Prog Q' R' α
  | .ret a, _ => .ret a
  | .draw p k, s => .draw p fun b => alone (k b) s
  | .ask x k, s => if x.1 = i then (tr x.2).bind fun r => alone (k r) s
      else .draw (h x.2 (s x.1)) fun r => alone (k r.1) (update s x.1 r.2)
theorem win_alone (g : (y : Q') → σ' → PMF (R' y × σ')) (e : σ' → σ)
    (he : ∀ x a, h x (e a) = (lawWith g (tr x) a).map fun r => (r.1, e r.2))
    (A : Prog (ι × Q) (fun x => R x.2) Prop) (s : ι → σ) (a : σ') :
    win (par h) A (update s i (e a)) = win g (alone h i tr A s) a := by
  induction A generalizing s a with
  | ret b => rw [alone, win_ret, win_ret]
  | draw p k ih => simp only [alone, win_draw, ih]
  | ask x k ih =>
    obtain ⟨j, x⟩ := x
    rw [win_par_ask, alone]
    split_ifs with c
    · obtain rfl : j = i := c
      simp only [update_self, update_idem, he, mean_map, ih]
      exact (mean_lawWith_seq (h := g) (p := tr x) (f := fun r => alone h j tr (k r) s) (s := a) (φ := fun r => ind r.1)).symm
    · simp only [win_draw, update_of_ne c, update_comm (Ne.symm c), ih]
theorem spent_mono {c : Q' → ℕ} {p : Prog Q' R' α} {m n : ℕ} (hp : p.Spent c m) (hm : m ≤ n) : p.Spent c n := by
  induction p generalizing m n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hp b) hm
  | ask x k ih => exact ⟨hp.1.trans hm, fun r => ih r (hp.2 r) (Nat.sub_le_sub_right hm _)⟩
theorem spent_bind {β : Type} {c : Q' → ℕ} {p : Prog Q' R' α} {f : α → Prog Q' R' β} {m n : ℕ} (hp : p.Spent c m)
    (hf : ∀ a, (f a).Spent c n) : (p.bind f).Spent c (m + n) := by
  induction p generalizing m with
  | ret a => exact spent_mono (hf a) (Nat.le_add_left _ _)
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right _ _), fun r => by
      rw [show m + n - c x = m - c x + n by have := hp.1; omega]; exact ih r (hp.2 r)⟩
theorem spent_alone {c : ι × Q → ℕ} {c' : Q' → ℕ} (ht : ∀ x, (tr x).Spent c' (c (i, x)))
    {A : Prog (ι × Q) (fun x => R x.2) α} {n : ℕ} (hA : A.Spent c n) (s : ι → σ) : (alone h i tr A s).Spent c' n := by
  induction A generalizing n s with
  | ret b => trivial
  | draw p k ih => exact fun b => ih b (hA b) s
  | ask x k ih =>
    obtain ⟨j, x⟩ := x
    rw [alone]
    split_ifs with e
    · obtain rfl : j = i := e
      exact spent_mono (spent_bind (ht x) fun r => ih r (hA.2 r) s) (by have := hA.1; omega)
    · exact fun r => spent_mono (ih r.1 (hA.2 r.1) _) (Nat.sub_le _ _)
end

/-- Instances are switched from `s₀` to `s₁` when they are first called. -/
theorem par_switch (s₀ s₁ : ι → σ) (c : ι × Q → ℕ) (ε : ℝ≥0∞) (T : ℕ)
    (hc : ∀ i x, s₀ i ≠ s₁ i → 1 ≤ c (i, x) ∨ ε = 0)
    (one : ∀ i A s n, n ≤ T → Prog.Spent c A n →
      win (par h) A (update s i (s₀ i)) ≤ win (par h) A (update s i (s₁ i)) + ε)
    (A : Prog (ι × Q) (fun x => R x.2) Prop) {n : ℕ} (hn : n ≤ T) (hA : A.Spent c n) :
    win (par h) A s₀ ≤ win (par h) A s₁ + n * ε := by
  suffices ∀ (U : ι → Prop) (s : ι → σ), (∀ i, U i → s i = s₀ i) →
      win (par h) A s ≤ win (par h) A (fun i => if U i then s₁ i else s i) + n * ε by
    simpa using this (fun _ => True) s₀ fun _ _ => rfl
  induction A generalizing n with
  | ret a => intro U s _; simp only [win_ret]; exact le_self_add
  | draw p k ih =>
    intro U s hs
    simp only [win_draw]
    rw [← mean_const p (n * ε), ← mean_add]
    exact mean_mono _ fun b _ => ih b hn (hA b) U s hs
  | ask x k ih =>
    obtain ⟨j, x⟩ := x
    intro U s hs
    have go (s' : ι → σ) (h1 : ∀ i, i ≠ j → s' i = s i) (h2 : s' j = if U j then s₁ j else s j) :
        win (par h) (.ask (j, x) k) s' ≤ win (par h) (.ask (j, x) k) (fun i => if U i then s₁ i else s i) +
          (n - c (j, x) : ℕ) * ε := by
      simp only [win_par_ask, h2]
      rw [← mean_const (h x _) (_ * ε), ← mean_add]
      refine mean_mono _ fun r _ => ?_
      refine (ih r.1 ((Nat.sub_le _ _).trans hn) (hA.2 r.1) (fun i => U i ∧ i ≠ j) _ fun i hi => ?_).trans_eq ?_
      · rw [update_of_ne hi.2, h1 i hi.2, hs i hi.1]
      · congr 2
        funext i
        by_cases e : i = j
        · subst e; simp
        · simp [e, h1 i e]
    by_cases u : U j ∧ s₀ j ≠ s₁ j
    · have a := one j (.ask (j, x) k) s n hn hA
      rw [← hs j u.1, update_eq_self] at a
      refine a.trans ((add_le_add_left (go _ (fun i e => update_of_ne e ..) (by simp [u.1])) ε).trans ?_)
      rw [add_assoc]
      refine add_le_add_right ?_ _
      rcases hc j x u.2 with h1 | rfl
      · have : n - c (j, x) + 1 ≤ n := by have := hA.1; omega
        calc _ = ((n - c (j, x) + 1 : ℕ) : ℝ≥0∞) * ε := by push_cast; ring
          _ ≤ _ := by gcongr
      · simp
    · refine (go s (fun _ _ => rfl) ?_).trans (by gcongr; exact Nat.sub_le _ _)
      split_ifs with v
      · rw [hs j v]; exact by_contra fun e => u ⟨v, e⟩
      · rfl
end Common.Channels
