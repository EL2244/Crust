import SeedEngine.Proof.PagesCore
/-! A run with pages under uniform keys lies below the run with pages of their own, up to clashes of keys. -/
noncomputable section
namespace SeedEngine.Proof.Pages
open Common Finset Function Classical
open scoped ENNReal
variable {O I K W α σ : Type} {RO : O → Type} [Fintype I] [Fintype K] [Nonempty K] [Fintype W] [Nonempty W]
  (h : (c : O) → σ → PMF (RO c × σ)) (φ : α → ℝ≥0∞)

/-- The value of a run on keys and pages. -/
def left (D : Prog (O ⊕ Ask I K) (Two RO (Ask.Ans W)) α) (s : σ) (d : I → K) (g : K → W) : ℝ≥0∞ :=
  mean (lawWith h (D.via (chained d g)) s) fun r => φ r.1

/-- The value of a run on pages of their own, with the tables so far. -/
def right (D : Prog (O ⊕ Ask I K) (Two RO (Ask.Ans W)) α) (s : σ) (Td : I → Option K) (Tt : I → Option W) (Tg : K → Option W) :
    ℝ≥0∞ :=
  mean (unif (I → K)) fun d => mean (unif (K → W)) fun g => mean (unif (I → W)) fun t =>
    mean (lawWith h (D.serve (apart (filled Td d) (filled Tg g) (filled Tt t)) Td) s) fun r => φ r.1.1

variable {h φ} {D : Prog (O ⊕ Ask I K) (Two RO (Ask.Ans W)) α} {s : σ} {Td : I → Option K} {Tt : I → Option W} {Tg : K → Option W}

theorem right_point {i : I} (hi : Tt i = none) :
    right h φ D s Td Tt Tg = mean (unif W) fun w => right h φ D s Td (update Tt i (some w)) Tg := by
  unfold right
  rw [mean_comm (unif W)]
  refine mean_congr _ fun d _ => ?_
  rw [mean_comm (unif W)]
  refine mean_congr _ fun g _ => ?_
  rw [redraw i]
  simp only [filled_update hi]

theorem right_key {κ : K} (hg : Tg κ = none) :
    right h φ D s Td Tt Tg = mean (unif W) fun w => right h φ D s Td Tt (update Tg κ (some w)) := by
  unfold right
  rw [mean_comm (unif W)]
  refine mean_congr _ fun d _ => ?_
  rw [redraw κ]
  simp only [filled_update hg]

theorem step_le {a b : ℝ≥0∞} {n q m : ℕ} (pos : 1 ≤ n) (hm : m ≤ q) (e : a ≤ b + (n - 1 : ℕ) * (q / Fintype.card K) + m / Fintype.card K) :
    a ≤ b + n * (q / Fintype.card K) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' pos
  refine e.trans ?_
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  gcongr

theorem run_tables (hφ : ∀ a, φ a ≤ 1) {n q : ℕ} (hn : D.Calls Sum.isRight n) (size : #(dom Tt) + #(dom Tg) + n ≤ q)
    (sub : ∀ i, Td i ≠ none → Tt i ≠ none) :
    avg Td Tt Tg (left h φ D s) ≤ right h φ D s Td Tt Tg + n * (q / Fintype.card K) := by
  induction D using Prog.induction_do generalizing n s Td Tt Tg with
  | hp a =>
    refine le_add_right ?_
    simp only [avg, left, right, via_pure, serve_pure, mean_lawWith_pure, mean_const]
    exact mean_le _ fun _ _ => mul_le_of_le_one_left' (ind_le_one _)
  | hs β p f ih =>
    have l : left h φ (sample p >>= f) s = fun d g => mean p fun b => left h φ (f b) s d g := by
      funext d g; simp only [left, via_bind, via_sample, mean_lawWith_sample_seq]
    have r : right h φ (sample p >>= f) s Td Tt Tg = mean p fun b => right h φ (f b) s Td Tt Tg := by
      simp only [right, serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, mean_comm p]
    rw [l, r, avg_mean, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hn b) size sub
  | hc x f ih =>
    have one (D : Prog (O ⊕ Ask I K) (Two RO (Ask.Ans W)) α) d g : left h φ D s d g ≤ 1 := mean_le_one _ fun _ => hφ _
    rcases x with y | x
    · have l : left h φ (call (R := Two RO (Ask.Ans W)) (.inl y) >>= f) s =
          fun d g => mean (h y s) fun r => left h φ (f r.1) r.2 d g := by
        funext d g; simp only [left, via_bind, via_call, chained, mean_lawWith_call_seq]
      have r : right h φ (call (R := Two RO (Ask.Ans W)) (.inl y) >>= f) s Td Tt Tg =
          mean (h y s) fun r => right h φ (f r.1) r.2 Td Tt Tg := by
        simp only [right, serve_seq, serve_call, apart, bind_map_left, mean_lawWith_call_seq, mean_comm (h y s)]
      rw [l, r, avg_mean, ← mean_add_const]
      exact mean_mono _ fun r _ => ih r.1 (hn.2 r.1) size sub
    have pos : 1 ≤ n := hn.1
    have hk (a) : (f a).Calls Sum.isRight (n - 1) := hn.2 a
    -- a call at a point may take the point as one that has pages
    have touch (i : I) (k : ∀ Tt : I → Option W, #(dom Tt) + #(dom Tg) + (n - 1) ≤ q → (∀ i, Td i ≠ none → Tt i ≠ none) → Tt i ≠ none →
        avg Td Tt Tg (left h φ (call (R := Two RO (Ask.Ans W)) (.inr x) >>= f) s) ≤
          right h φ (call (R := Two RO (Ask.Ans W)) (.inr x) >>= f) s Td Tt Tg + (n - 1 : ℕ) * (q / Fintype.card K)) :
        avg Td Tt Tg (left h φ (call (R := Two RO (Ask.Ans W)) (.inr x) >>= f) s) ≤
          right h φ (call (R := Two RO (Ask.Ans W)) (.inr x) >>= f) s Td Tt Tg + n * (q / Fintype.card K) := by
      by_cases hi : Tt i = none
      · refine step_le pos (m := #(dom Tt) + #(dom Tg)) (by omega) ((avg_point (one _) hi (by_contra fun c => sub i c hi)).trans ?_)
        rw [right_point hi, ← mean_add_const (unif W) _ (_ * _)]
        refine add_le_add_left (mean_mono _ fun w _ => k (update Tt i (some w)) (by have := card_update Tt i w; omega) (fun j hj => ?_) (by simp)) _
        by_cases e : j = i
        exacts [by simp [e], by simpa [e] using sub j hj]
      · exact step_le pos (m := 0) (Nat.zero_le _) (le_add_right (k Tt (by omega) sub hi))
    rcases x with i | i | κ
    · refine touch i fun Tt size sub hi => ?_
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hi
      rw [avg_congr (F' := left h φ (f w) s) fun d g e => by
        simp only [left, via_bind, via_call, chained, pure_bind, pagesAt_point e hw]]
      refine (ih w (hk w) size sub).trans_eq ?_
      simp only [right, serve_seq, serve_call, apart, pure_bind, filled_some hw]
    · refine touch i fun Tt size sub hi => ?_
      have key (Td : I → Option K) (κ : K) (e : Td i = some κ) (sub : ∀ i, Td i ≠ none → Tt i ≠ none) :
          avg Td Tt Tg (left h φ (call (R := Two RO (Ask.Ans W)) (.inr (.inr (.inl i))) >>= f) s) ≤
            right h φ (f κ) s Td Tt Tg + (n - 1 : ℕ) * (q / Fintype.card K) := by
        rw [avg_congr (F' := left h φ (f κ) s) fun d g _ => by
          simp only [left, via_bind, via_call, chained, pure_bind, filled_some e]]
        exact ih κ (hk κ) size sub
      cases e : Td i with
      | some κ =>
        refine (key Td κ e sub).trans_eq ?_
        simp only [right, serve_seq, serve_call, apart, pure_bind, filled_some e, ← e, update_eq_self]
      | none =>
        have r : right h φ (call (R := Two RO (Ask.Ans W)) (.inr (.inr (.inl i))) >>= f) s Td Tt Tg =
            mean (unif K) fun κ => right h φ (f κ) s (update Td i (some κ)) Tt Tg := by
          unfold right
          rw [redraw i]
          simp only [filled_update e, serve_seq, serve_call, apart, pure_bind, filled_some (update_self i _ Td)]
        rw [avg_digest e, r, ← mean_add_const]
        refine mean_mono _ fun κ _ => key _ κ (update_self ..) fun j hj => ?_
        by_cases c : j = i
        exacts [c ▸ hi, sub j (by simpa [c] using hj)]
    by_cases ex : ∃ i, Td i = some κ
    · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (sub ex.choose (by simp [ex.choose_spec]))
      rw [avg_congr (F' := left h φ (f w) s) fun d g e => by
        have := pagesAt_point e hw g
        rw [filled_some ex.choose_spec] at this
        simp only [left, via_bind, via_call, chained, pure_bind, this]]
      refine step_le pos (m := 0) (Nat.zero_le _) (le_add_right ((ih w (hk w) (by omega) sub).trans_eq ?_))
      simp only [right, serve_seq, serve_call, apart, pure_bind, dif_pos ex, filled_some hw]
    have key (Tg : K → Option W) (w : W) (e : Tg κ = some w) (size : #(dom Tt) + #(dom Tg) + (n - 1) ≤ q) :
        avg Td Tt Tg (left h φ (call (R := Two RO (Ask.Ans W)) (.inr (.inr (.inr κ))) >>= f) s) ≤
          right h φ (call (R := Two RO (Ask.Ans W)) (.inr (.inr (.inr κ))) >>= f) s Td Tt Tg + (n - 1 : ℕ) * (q / Fintype.card K) := by
      rw [avg_congr (F' := left h φ (f w) s) fun d g c => by
        have := pagesAt_key (d := filled Td d) (Tt := Tt) (Tg := Tg) (κ := κ) (fun j hj b => by have := c.2 j hj; rw [b, e] at this; cases this) g
        simp only [left, via_bind, via_call, chained, pure_bind, this, filled_some e]]
      refine (ih w (hk w) size sub).trans_eq ?_
      simp only [right, serve_seq, serve_call, apart, pure_bind, dif_neg ex, filled_some e]
    cases e : Tg κ with
    | some w => exact step_le pos (m := 0) (Nat.zero_le _) (le_add_right (key Tg w e (by omega)))
    | none =>
      refine step_le pos (m := #(dom Tt)) (by omega) ((avg_key (one _) e fun i c => ex ⟨i, c⟩).trans ?_)
      rw [right_key e, ← mean_add_const (unif W) _ (_ * _)]
      exact add_le_add_left (mean_mono _ fun w _ => key (update Tg κ (some w)) w (update_self ..) (by have := card_update Tg κ w; omega)) _

/-- With `n` calls the two runs differ by at most `n²` over the number of keys. -/
theorem run_le (hφ : ∀ a, φ a ≤ 1) {n : ℕ} (hn : D.Calls Sum.isRight n) :
    mean (unif (I → K)) (fun d => mean (unif (K → W)) fun g => left h φ D s d g) ≤
      mean (unif (I → K)) (fun d => mean (unif (K → W)) fun g => mean (unif (I → W)) fun t =>
        mean (lawWith h (D.serve (apart d g t) fun _ => none) s) fun r => φ r.1.1) + n * (n / Fintype.card K) := by
  refine le_trans (le_of_eq ?_) (run_tables (Td := fun _ => none) (Tt := fun _ => none) (Tg := fun _ => none) hφ hn (q := n)
    (by simp [dom]) fun _ c => c rfl |>.elim)
  refine mean_congr _ fun d _ => mean_congr _ fun g _ => ?_
  rw [ind_pos ⟨fun _ _ c => (c rfl).elim, fun _ _ => rfl⟩, one_mul]
  exact congrArg _ (funext fun κ => (pagesAt_key (Tg := fun _ => none) (κ := κ) (fun _ c => (c rfl).elim) g).symm)

end SeedEngine.Proof.Pages
