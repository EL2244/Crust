import Sylvanite.Proof.Math.Cost.Goals
/-! KeyGen as a sum over the number of failed attempts. -/
open ENNReal
namespace Sylvanite.Cost
open Suite Sylvanite.Comp
open Privacy
variable {S : Suite}

theorem sum_ex_range {α} (p : PMF α) (F : ℕ → α → ℝ≥0∞) (n : ℕ) :
    ∑ i ∈ Finset.range n, Ex p (F i) = Ex p fun o => ∑ i ∈ Finset.range n, F i o := by
  induction n with
  | zero => simp [ex_const]
  | succ n ih => simp only [Finset.sum_range_succ, ih, ex_add]

theorem const_mul_ex {α} (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    c * Ex p f = Ex p fun a => c * f a := by
  rw [mul_comm, ← ex_mul_const]; simp only [mul_comm]

theorem ex_ite {α} (p : PMF (Bool × α)) (x : ℝ≥0∞) (f : α → ℝ≥0∞) :
    Ex p (fun o => if o.1 then x else f o.2) =
      (p.map Prod.fst) true * x + Ex p fun o => if o.1 then 0 else f o.2 := by
  rw [← pr_true_eq, Pr_map, pr_eq_ex, ← ex_mul_const, ← ex_add]
  refine ex_congr _ fun o _ => ?_
  by_cases h : o.1 = true <;> simp [h]

theorem keyOnly_ask {q : S.Q} (h : IsKey q) : KeyOnly (ask q : S.M _) :=
  (Cost.ask q).mono (if_pos h).le

theorem keyOnly_liftPk {α} (c : Comp S.pk.Q S.pk.R α) : KeyOnly (liftPk c) :=
  Cost.subst (fun q => keyOnly_ask (q := .inr (.inr q)) trivial) (Cost.zero c)

theorem keyOnly_attemptOk : KeyOnly (attemptOk S) := by
  classical
  unfold attemptOk KeyOnly
  refine Cost.bind' (m := 0) (Cost.coin _ 0) (fun seed => Cost.bind' (m := 0)
    (keyOnly_ask (q := .inl (.expA seed)) trivial) (fun r => ?_) le_rfl) le_rfl
  split
  · refine Cost.bind' (m := 0) (Cost.coin _ 0) (fun c => ?_) le_rfl
    split
    · exact .pure _ _
    · exact Cost.bind' (m := 0) (Cost.coin _ 0) (fun m => (keyOnly_liftPk _).map _) le_rfl
  · exact .pure _ _

theorem keyOnly_fails (j : ℕ) : KeyOnly (fails S j) := by
  induction j with
  | zero => exact .pure _ _
  | succ j ih => exact Cost.bind' keyOnly_attemptOk (fun b => by cases b; exacts [ih, .pure _ _]) le_rfl

/-- The attempt and its verdict leave the same tables when they fail. -/
theorem ex_attempt {σ} (h : ∀ q, σ → PMF (S.R q × σ)) (s : σ) (x : ℝ≥0∞) (f : σ → ℝ≥0∞) :
    Ex (S.keyAttempt.run h s) (fun o => if o.1.isSome then x else f o.2) =
      Ex ((attemptOk S).run h s) fun o => if o.1 then x else f o.2 := by
  classical
  simp only [keyAttempt, attemptOk, run_bind, run_coin, ex_bind, ex_map]
  congr 1; funext seed; congr 1; funext o
  cases S.H.toA o.1 with
  | none => simp [ex_pure]
  | some M =>
    simp only [run_bind, run_coin, ex_bind, ex_map]
    congr 1; funext c
    split_ifs
    · simp only [run_bind, run_coin, ex_bind, ex_map, run_map]
      congr 1; funext m; congr 1; funext ⟨π, L⟩
      cases π <;> simp [ex_pure, ex_bind, ex_const]
    · simp [ex_pure]

theorem outS_attemptOk (L : S.Logs) : outS (attemptOk S) L true =
    Pr (S.keyAttempt.run S.rom L) fun o => o.1.isSome = true := by
  classical
  have := ex_attempt S.rom L 1 fun _ => 0
  rw [outS, ← pr_true_eq, Pr_map, pr_eq_ex, pr_eq_ex]
  convert this.symm

variable {cp cv : ℕ}

theorem leftover_attemptOk (hc : S.pk.Costs cp cv) {T : ℕ} {L : S.Logs} (hL : S.Leftover T L) :
    ∀ o ∈ ((attemptOk S).run S.rom L).support, o.1 = false → S.Leftover (T + (cp + 1)) o.2 := by
  classical
  intro o ho hf
  by_contra hn
  have e := ex_attempt S.rom L 0 fun L => if S.Leftover (T + (cp + 1)) L then 0 else 1
  rw [ex_congr (g := fun _ => 0) _ fun o ho => by
    cases h : o.1 <;> simp [leftover_of_fail hc hL o ho, h], ex_const, Ex, eq_comm,
    ENNReal.tsum_eq_zero] at e
  have := e o
  simp [hf, hn] at this
  exact ho this

theorem rateTyped (hc : S.pk.Costs cp cv) {T₀ : ℕ} {a : ℝ≥0∞}
    (h₀ : S.P.keyTries * (cp + 1) ≤ T₀) (ha : S.KeyRate T₀ a) : RateTyped S T₀ a := by
  refine ⟨fun j hj o ho e => ?_, ?_, fun g hg => ?_⟩
  · have : ∀ j T L, S.Leftover T L → ∀ o ∈ ((fails S j).run S.rom L).support, o.1 = true →
        S.Leftover (T + j * (cp + 1)) o.2 := by
      intro j
      induction j with
      | zero => intro T L hL o ho _; obtain rfl : o = (true, L) := by simpa [fails] using ho
                simpa using hL
      | succ j ih =>
        intro T L hL o ho e
        rw [fails, run_bind, PMF.mem_support_bind_iff] at ho
        obtain ⟨⟨b, L'⟩, h1, h2⟩ := ho
        cases b
        · exact (ih _ _ (leftover_attemptOk hc hL _ h1 rfl) o h2 e).mono (by rw [add_mul]; omega)
        · obtain rfl : o = (false, L') := by simpa using h2
          cases e
    exact (this j 0 _ (leftover_nil 0) o ho e).mono
      (by rw [zero_add]; exact (Nat.mul_le_mul_right _ hj.le).trans h₀)
  · have : ∀ n T L, T + n * (cp + 1) ≤ T₀ → S.Leftover T L →
        a * ∑ j ∈ Finset.range n, outS (fails S j) L true ≤ 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro T L hT hL
        have e : ∀ j, outS (fails S (j + 1)) L true = Ex ((attemptOk S).run S.rom L) fun o =>
            if o.1 then 0 else outS (fails S j) o.2 true := fun j => by
          simp only [outS, fails, run_bind, PMF.map_bind, ← pr_true_eq, pr_bind_ex]
          congr 1; funext ⟨b, L'⟩; cases b <;> simp [PMF.pure_map]
        rw [Finset.sum_range_succ', add_comm, mul_add]
        simp only [e, sum_ex_range, const_mul_ex]
        calc _ ≤ outS (attemptOk S) L true * 1 + Ex ((attemptOk S).run S.rom L) fun o =>
              if o.1 then 0 else 1 := by
              gcongr
              · rw [outS_attemptOk]; exact ha L (hL.mono (by omega))
              · exact PMF.coe_le_one _ _
              · refine ex_mono _ fun ⟨b, L'⟩ ho => ?_
                cases b
                · simpa using ih _ L' (by rw [add_mul] at hT; omega) (leftover_attemptOk hc hL _ ho rfl)
                · simp
          _ = 1 := by
              rw [outS, ← ex_ite _ 1 fun _ => 1]; simp [ex_const]
    exact this _ 0 _ (by omega) (leftover_nil 0)
  · have : ∀ n L, Ex ((Suite.retry S.keyAttempt n).run S.rom L) g ≤ ∑ j ∈ Finset.range n,
        Ex ((fails S j).run S.rom L) fun o =>
          if o.1 then Ex (S.keyAttempt.run S.rom o.2) g else 0 := by
      intro n
      induction n with
      | zero => simp [Suite.retry, ex_pure, hg]
      | succ n ih =>
        intro L
        rw [Suite.retry, run_bind, ex_bind, Finset.sum_range_succ', add_comm]
        simp only [fails, run_bind, ex_bind, sum_ex_range]
        calc _ ≤ Ex (S.keyAttempt.run S.rom L) fun o => g o + if o.1.isSome then 0 else
              ∑ j ∈ Finset.range n, Ex ((fails S j).run S.rom o.2) fun o =>
                if o.1 then Ex (S.keyAttempt.run S.rom o.2) g else 0 := by
              refine ex_mono _ fun ⟨o, L'⟩ _ => ?_
              cases o
              · simpa [hg] using ih L'
              · simp [ex_pure]
          _ = _ := by
              rw [ex_add, ex_attempt S.rom L 0 fun L => ∑ j ∈ Finset.range n,
                Ex ((fails S j).run S.rom L) fun o =>
                  if o.1 then Ex (S.keyAttempt.run S.rom o.2) g else 0]
              congr 1
              · simp [ex_pure]
              · congr 1; funext ⟨b, L'⟩; cases b <;> simp [ex_pure]
    exact this _ _

end Sylvanite.Cost
