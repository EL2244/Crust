import Common.Tools.Same
/-! # Couplings with a factor and an error

`Coupled Rel k ε p p'` says that each test of `p`'s values lies below `k` times a test of `p'`'s values that dominates it
along `Rel`, plus `ε`. With `Rel = Eq`, `k = 1` it says that `p` is within statistical distance `ε` of `p'` in one
direction; with `ε = 0` it is a bound on the ratio of masses. Couplings compose along binds, where factors multiply and
errors add, and so along a whole run of an adversary against two hosts (`Coupled.run`). Identical until bad is
`mean_lawWith_until_bad`. -/
noncomputable section
namespace Common
open Classical Function Finset
open scoped ENNReal
variable {Q Q' α β γ α' β' σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Every test `F ≤ 1` of `p` is at most `k` times the mean under `p'` of any `F'` that dominates it along `Rel`, plus `ε`. -/
def Coupled (Rel : α → β → Prop) (k ε : ℝ≥0∞) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a, F a ≤ 1) → (∀ a b, Rel a b → F a ≤ F' b) → mean p F ≤ k * mean p' F' + ε

namespace Coupled
variable {Rel Rel' : α → β → Prop} {k k' ε ε' : ℝ≥0∞} {p : PMF α} {p' : PMF β}
theorem mono (c : Coupled Rel k ε p p') (hR : ∀ a b, Rel a b → Rel' a b) (hk : k ≤ k') (he : ε ≤ ε') :
    Coupled Rel' k' ε' p p' := fun F F' h1 h =>
  (c F F' h1 fun a b r => h a b (hR a b r)).trans (by gcongr)
/-- A joint distribution whose support lies in `Rel`. -/
theorem of_joint (μ : PMF (α × β)) (h1 : μ.map Prod.fst = p) (h2 : μ.map Prod.snd = p')
    (hs : ∀ c ∈ μ.support, Rel c.1 c.2) : Coupled Rel 1 0 p p' := fun F F' _ h => by
  rw [← h1, ← h2, mean_map, mean_map, one_mul, add_zero]
  exact mean_mono μ fun c hc => h c.1 c.2 (hs c hc)
theorem pure {a : α} {b : β} (r : Rel a b) : Coupled Rel 1 0 (PMF.pure a) (PMF.pure b) := fun F F' _ h => by
  simpa using h a b r
theorem refl (p : PMF α) : Coupled Eq 1 0 p p := fun F F' _ h => by
  simpa using mean_mono p fun a _ => h a a rfl
/-- A value of `p'` that is related to every value. -/
theorem of_forall (p : PMF α) (h : ∀ b ∈ p'.support, ∀ a, Rel a b) : Coupled Rel 1 0 p p' := fun F F' h1 hF => by
  rw [one_mul, add_zero]
  calc mean p F = mean p' (fun _ => mean p F) := (mean_const _ _).symm
    _ ≤ mean p' F' := mean_mono p' fun b hb => mean_le p fun a _ => hF a b (h b hb a)
/-- A bound on the ratio of masses. -/
theorem of_ratio {p p' : PMF α} (h : RatioLe k p p') : Coupled Eq k 0 p p' := fun F F' _ hF => by
  rw [add_zero]; exact (mean_law_le h F).trans (by gcongr; exact mean_mono p' fun a _ => hF a a rfl)
/-- The same law in the same distribution. -/
theorem of_eq {p p' : PMF α} (e : p = p') : Coupled Eq 1 0 p p' := e ▸ refl p
theorem map {f : α → α'} {g : β → β'} {Rel : α' → β' → Prop} (c : Coupled (fun a b => Rel (f a) (g b)) k ε p p') :
    Coupled Rel k ε (p.map f) (p'.map g) := fun F F' h1 h => by
  rw [mean_map, mean_map]; exact c _ _ (fun a => h1 _) fun a b r => h _ _ r
theorem of_map {f : α → α'} {g : β → β'} {Rel : α' → β' → Prop} (c : Coupled Rel k ε (p.map f) (p'.map g)) :
    Coupled (fun a b => Rel (f a) (g b)) k ε p p' := by
  intro F F' h1 h
  let G : α' → ℝ≥0∞ := fun x => ⨆ a : {a // f a = x}, F a
  let G' : β' → ℝ≥0∞ := fun y => ⨅ b : {b // g b = y}, F' b
  refine le_trans ?_ ((c G G' (fun x => iSup_le fun a => h1 a) fun x y r => iSup_le fun a => le_iInf fun b => ?_).trans ?_)
  · rw [mean_map]; exact mean_mono p fun a _ => le_iSup (fun a' : {a' // f a' = f a} => F a') ⟨a, rfl⟩
  · exact h a.1 b.1 (show Rel (f a.1) (g b.1) by rw [a.2, b.2]; exact r)
  · rw [mean_map]; gcongr; exact mean_mono p' fun b _ => iInf_le (fun b' : {b' // g b' = g b} => F' b') ⟨b, rfl⟩
/-- Along a bind, factors multiply and errors add. -/
theorem bind {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ : α' → β' → Prop} {k₂ ε₂ : ℝ≥0∞}
    (c : Coupled Rel k ε p p') (c₂ : ∀ a b, Rel a b → Coupled Rel₂ k₂ ε₂ (f a) (f' b)) :
    Coupled Rel₂ (k * k₂) (ε + ε₂) (p.bind f) (p'.bind f') := by
  intro F F' h1 h
  let G : α → ℝ≥0∞ := fun a => mean (f a) F - ε₂
  have hG : ∀ a b, Rel a b → G a ≤ k₂ * mean (f' b) F' := fun a b r =>
    tsub_le_iff_right.2 (c₂ a b r F F' h1 h)
  calc mean (p.bind f) F = mean p fun a => mean (f a) F := mean_bind _ _ _
    _ ≤ mean p fun a => G a + ε₂ := mean_mono p fun a _ => le_tsub_add
    _ = mean p G + ε₂ := mean_add_const _ _ _
    _ ≤ (k * mean p' (fun b => k₂ * mean (f' b) F') + ε) + ε₂ := by
        gcongr; exact c G _ (fun a => tsub_le_iff_right.2 ((mean_le_one _ h1).trans le_self_add)) hG
    _ = k * k₂ * mean (p'.bind f') F' + (ε + ε₂) := by rw [mean_mul, mean_bind, mul_assoc, add_assoc]
/-- Couplings compose; the middle relation is the composition. -/
theorem trans {γ' : Type} {q : PMF γ'} {Rel₂ : β → γ' → Prop} {k₂ ε₂ : ℝ≥0∞} (c : Coupled Rel k ε p p')
    (c₂ : Coupled Rel₂ k₂ ε₂ p' q) : Coupled (fun a z => ∃ b, Rel a b ∧ Rel₂ b z) (k * k₂) (ε + k * ε₂) p q := by
  intro F F'' h1 h
  let F' : β → ℝ≥0∞ := fun b => ⨆ a : {a // Rel a b}, F a
  calc mean p F ≤ k * mean p' F' + ε := c F F' h1 fun a b r => le_iSup (fun a' : {a' // Rel a' b} => F a') ⟨a, r⟩
    _ ≤ k * (k₂ * mean q F'' + ε₂) + ε := by
        gcongr
        exact c₂ F' F'' (fun b => iSup_le fun a => h1 a) fun b z r => iSup_le fun a => h a z ⟨b, a.2, r⟩
    _ = k * k₂ * mean q F'' + (ε + k * ε₂) := by ring
/-- The usual direction of a statistical distance: an event is at most `ε` more likely under `p`. -/
theorem event_le {p p' : PMF α} (c : Coupled Eq 1 ε p p') (E : α → Prop) :
    mean p (fun a => ind (E a)) ≤ mean p' (fun a => ind (E a)) + ε := by
  simpa using c (fun a => ind (E a)) (fun a => ind (E a)) (fun _ => ind_le_one _) fun _ _ r => r ▸ le_rfl
theorem mean_le' {p p' : PMF α} (c : Coupled Eq k ε p p') {F : α → ℝ≥0∞} (h1 : ∀ a, F a ≤ 1) :
    mean p F ≤ k * mean p' F + ε := c F F h1 fun _ _ r => r ▸ le_rfl
/-- A test of a result that both sides share. -/
theorem mean_fst_le {Rel : α × σ → α × τ → Prop} {p : PMF (α × σ)} {p' : PMF (α × τ)} (c : Coupled Rel k ε p p')
    (hR : ∀ r r', Rel r r' → r.1 = r'.1) {F : α → ℝ≥0∞} (h1 : ∀ a, F a ≤ 1) :
    mean p (fun r => F r.1) ≤ k * mean p' (fun r => F r.1) + ε :=
  c _ _ (fun r => h1 r.1) fun r r' e => (hR r r' e) ▸ le_rfl
end Coupled

/-! ## Two hosts along a whole run -/
/-- On each path the calls of the program spend at most `n`, where the call `x` costs `c x`. -/
def Prog.Spent (c : Q → ℕ) : Prog Q R α → ℕ → Prop
  | .ret _, _ => True
  | .draw _ k, n => ∀ b, Prog.Spent c (k b) n
  | .ask x k, n => c x ≤ n ∧ ∀ r, Prog.Spent c (k r) (n - c x)
theorem Prog.Spent.of_calls {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) :
    p.Spent (fun x => (o x).toNat) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
/-- Let two hosts, on states that an invariant with a budget relates, give equal answers up to a coupling with factor
`κ ^ c x` and error `c x * δ`, where the call `x` spends `c x` of the budget. Then two runs of a program whose calls spend at
most `n` give equal results and related states, up to the factor `κ ^ n` and the error `n δ`. -/
theorem Coupled.run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : ℕ → σ → τ → Prop}
    {c : Q → ℕ} {κ δ : ℝ≥0∞} (hκ : 1 ≤ κ)
    (hh : ∀ x s t n, c x ≤ n → Inv n s t →
      Coupled (fun r r' => r.1 = r'.1 ∧ Inv (n - c x) r.2 r'.2) (κ ^ c x) (c x * δ) (h x s) (h' x t))
    {p : Prog Q R α} {n : ℕ} (hp : p.Spent c n) {s : σ} {t : τ} (hs : Inv n s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∃ m, Inv m r.2 r'.2) (κ ^ n) (n * δ) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing n s t with
  | ret a => exact (Coupled.pure ⟨rfl, n, hs⟩).mono (fun _ _ r => r) (one_le_pow₀ hκ) (by simp)
  | draw l k ih =>
    have := (Coupled.refl l).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ ∃ m, Inv m r.2 r'.2)
      (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b (hp b) hs
    simpa [lawWith] using this
  | ask x k ih =>
    have := (hh x s t n hp.1 hs).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ ∃ m, Inv m r.2 r'.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        obtain ⟨e1, e2⟩ := e
        have := ih r.1 (hp.2 r.1) e2; rwa [e1] at this ⊢
    refine this.mono (fun _ _ r => r) (by rw [← pow_add, Nat.add_sub_cancel' hp.1]) ?_
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hp.1]
/-- The form with one result in the end: a test of the result alone. -/
theorem Coupled.run_mean {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {Inv : ℕ → σ → τ → Prop} {c : Q → ℕ} {κ δ : ℝ≥0∞} (hκ : 1 ≤ κ)
    (hh : ∀ x s t n, c x ≤ n → Inv n s t →
      Coupled (fun r r' => r.1 = r'.1 ∧ Inv (n - c x) r.2 r'.2) (κ ^ c x) (c x * δ) (h x s) (h' x t))
    {p : Prog Q R α} {n : ℕ} (hp : p.Spent c n) {s : σ} {t : τ} (hs : Inv n s t) {F : α → ℝ≥0∞} (h1 : ∀ a, F a ≤ 1) :
    mean (lawWith h p s) (fun r => F r.1) ≤ κ ^ n * mean (lawWith h' p t) (fun r => F r.1) + n * δ :=
  (Coupled.run hκ hh hp hs).mean_fst_le (fun _ _ r => r.1) h1

/-- **Identical until bad.** Two hosts on one state whose answers agree, from a state that is not bad, on every answer
that leads to a state that is not bad, and under which a bad state stays bad. Then a test of the end under the first host
is at most the same test under the second plus the probability that the second ends bad. -/
theorem mean_lawWith_until_bad {h h' : (x : Q) → σ → PMF (R x × σ)} {Bad : σ → Prop}
    (agree : ∀ x s, ¬ Bad s → ∀ r, ¬ Bad r.2 → h x s r = h' x s r)
    (stays : ∀ x s, Bad s → ∀ r ∈ (h' x s).support, Bad r.2) (p : Prog Q R α) (s : σ) {F : α × σ → ℝ≥0∞}
    (h1 : ∀ r, F r ≤ 1) : mean (lawWith h p s) F ≤ mean (lawWith h' p s) F + mean (lawWith h' p s) fun r => ind (Bad r.2) := by
  rw [← mean_add]
  -- a bad start ends bad under the second host
  have bad_end : ∀ (p : Prog Q R α) s, Bad s → mean (lawWith h' p s) (fun r => F r + ind (Bad r.2)) ≥ 1 := fun p s hs =>
    le_mean _ fun r hr => (ind_pos (lawWith_inv (Inv := Bad) stays p hs r hr)).symm.le.trans le_add_self
  induction p generalizing s with
  | ret a =>
    simp only [lawWith, mean_pure]; exact le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b s
  | ask x k ih =>
    by_cases hs : Bad s
    · exact (mean_le_one _ fun r => h1 r).trans (bad_end _ s hs)
    simp only [lawWith, mean_bind]
    let G : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h (k r.1) r.2) F
    let G' : R x × σ → ℝ≥0∞ := fun r => mean (lawWith h' (k r.1) r.2) fun r => F r + ind (Bad r.2)
    have hG : ∀ r, ¬ Bad r.2 → G r ≤ G' r := fun r _ => ih r.1 r.2
    have hG1 : ∀ r, Bad r.2 → G r ≤ G' r := fun r b => (mean_le_one _ fun r => h1 r).trans (bad_end _ r.2 b)
    show mean (h x s) G ≤ mean (h' x s) G'
    have e1 : ∀ Φ : R x × σ → ℝ≥0∞, mean (h x s) (fun r => ind (¬ Bad r.2) * Φ r) =
        mean (h' x s) (fun r => ind (¬ Bad r.2) * Φ r) := fun Φ => by
      unfold mean; congr 1; funext r
      by_cases b : Bad r.2
      · simp [ind_neg (not_not.2 b)]
      · rw [agree x s hs r b]
    have e2 : mean (h x s) (fun r => ind (Bad r.2)) = mean (h' x s) (fun r => ind (Bad r.2)) := by
      have a := mean_ind_add_not (h x s) fun r => Bad r.2
      have a' := mean_ind_add_not (h' x s) fun r => Bad r.2
      have c := e1 fun _ => 1
      simp only [mul_one] at c
      rw [c, ← a'] at a
      exact (ENNReal.add_left_inj (mean_ind_ne_top _ _)).1 a
    calc mean (h x s) G ≤ mean (h x s) (fun r => ind (¬ Bad r.2) * G' r + ind (Bad r.2)) := mean_mono _ fun r _ => by
          by_cases b : Bad r.2
          · rw [ind_neg (not_not.2 b), ind_pos b, zero_mul, zero_add]
            exact mean_le_one _ fun r => h1 r
          · rw [ind_pos b, ind_neg b, one_mul, add_zero]; exact hG r b
      _ = mean (h' x s) (fun r => ind (¬ Bad r.2) * G' r) + mean (h' x s) (fun r => ind (Bad r.2)) := by
          rw [mean_add, e1, e2]
      _ ≤ mean (h' x s) (fun r => ind (¬ Bad r.2) * G' r) + mean (h' x s) (fun r => ind (Bad r.2) * G' r) := by
          gcongr with r
          refine mean_mono _ fun r _ => ?_
          by_cases b : Bad r.2
          · rw [ind_pos b, one_mul]; exact bad_end _ r.2 b
          · simp [ind_neg b]
      _ = mean (h' x s) G' := by
          rw [← mean_add]; congr 1; funext r
          rw [← add_mul, add_comm, ind_add_ind_not, one_mul]

/-! ## The same in environments -/
namespace Env
variable {Q : Type} {R : Q → Type}
/-- Two environments whose first states a joint distribution relates, and whose hosts are coupled as in `Coupled.run`,
give probabilities of one event within a factor `κ ^ n` and an error `n δ`. -/
theorem law_le_run (E E' : Env Q R) {Inv : ℕ → E.σ → E'.σ → Prop} {c : Q → ℕ} {κ δ : ℝ≥0∞} (hκ : 1 ≤ κ)
    (μ : PMF (E.σ × E'.σ)) (h1 : μ.map Prod.fst = E.start) (h2 : μ.map Prod.snd = E'.start) {n : ℕ}
    (hμ : ∀ u ∈ μ.support, Inv n u.1 u.2)
    (hh : ∀ x s t m, c x ≤ m → Inv m s t →
      Coupled (fun r r' => r.1 = r'.1 ∧ Inv (m - c x) r.2 r'.2) (κ ^ c x) (c x * δ) (E.answer x s) (E'.answer x t))
    {p : Prog Q R Prop} (hp : p.Spent c n) : E.law p True ≤ κ ^ n * E'.law p True + n * δ := by
  rw [law_true, law_true, ← h1, ← h2, mean_map, mean_map]
  calc mean μ (fun u => mean (lawWith E.answer p u.1) fun r => ind r.1)
      ≤ mean μ (fun u => κ ^ n * mean (lawWith E'.answer p u.2) (fun r => ind r.1) + n * δ) :=
        mean_mono μ fun u hu => Coupled.run_mean hκ hh hp (hμ u hu) fun _ => ind_le_one _
    _ = _ := by rw [mean_add_const, mean_mul]
/-- Identical until bad, for an environment: two hosts on one state that agree until the second reaches a bad state. -/
theorem law_le_until_bad {σ : Type} (start : PMF σ) {h h' : (x : Q) → σ → PMF (R x × σ)} {Bad : σ → Prop}
    (agree : ∀ x s, ¬ Bad s → ∀ r, ¬ Bad r.2 → h x s r = h' x s r)
    (stays : ∀ x s, Bad s → ∀ r ∈ (h' x s).support, Bad r.2) (p : Prog Q R Prop) :
    (Env.mk σ start h).law p True ≤ (Env.mk σ start h').law p True +
      mean start (fun s => mean (lawWith h' p s) fun r => ind (Bad r.2)) := by
  rw [law_true, law_true, ← mean_add]
  exact mean_mono _ fun s _ => mean_lawWith_until_bad agree stays p s fun r => ind_le_one _
end Env
end Common
