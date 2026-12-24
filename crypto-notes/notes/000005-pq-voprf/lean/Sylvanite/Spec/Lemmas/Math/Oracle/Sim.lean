import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-!
One-sided approximate lifting `Lift` between distributions and its rules; simulation results for oracle computations
run with two stateful oracles, including until-bad.
-/
open PMF ENNReal
namespace Sylvanite
open Privacy

/-- One-sided approximate lifting of `Φ`: a test bounded by 1 under `p` is matched, up to `ε`,
by any test under `p'` that dominates it along `Φ`. -/
def Lift {α β : Type*} (Φ : α → β → Prop) (ε : ℝ≥0∞) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ f g, (∀ a, f a ≤ 1) → (∀ a b, Φ a b → f a ≤ g b) → Ex p f ≤ Ex p' g + ε

namespace Lift
variable {α β γ α' β' : Type*} {Φ : α → β → Prop} {ε δ : ℝ≥0∞} {p : PMF α} {p' : PMF β}

theorem mono {Ψ : α → β → Prop} (h : Lift Φ ε p p') (hΦ : ∀ a b, Φ a b → Ψ a b) (hε : ε ≤ δ) :
    Lift Ψ δ p p' :=
  fun f g hf hfg => (h f g hf fun a b hab => hfg a b (hΦ a b hab)).trans (by gcongr)

/-- Only points of the supports matter. -/
theorem mono_support {Ψ : α → β → Prop} (h : Lift Φ ε p p')
    (hΦ : ∀ a ∈ p.support, ∀ b ∈ p'.support, Φ a b → Ψ a b) : Lift Ψ ε p p' := by
  classical
  intro f g hf hfg
  have := h (fun a => if a ∈ p.support then f a else 0) (fun b => if b ∈ p'.support then g b else 1)
    (fun a => by split_ifs <;> simp [hf]) fun a b hab => by
      split_ifs with ha hb
      · exact hfg a b (hΦ a ha b hb hab)
      · exact hf a
      all_goals exact zero_le
  rwa [ex_congr p (g := f) fun a ha => if_pos ha, ex_congr p' (g := g) fun a ha => if_pos ha] at this

theorem of_forall (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, Φ a b) (ε : ℝ≥0∞ := 0) :
    Lift Φ ε p p' := fun f g _ hfg => by
  refine le_add_right (ex_le_of_le p fun a ha => ?_)
  rw [← ex_const p' (f a)]
  exact ex_mono p' fun b hb => hfg a b (h a ha b hb)

theorem pure {a : α} {b : β} (h : Φ a b) (ε : ℝ≥0∞ := 0) : Lift Φ ε (PMF.pure a) (PMF.pure b) :=
  of_forall (by simpa using h) ε

/-- A common source of randomness. -/
theorem of_map (μ : PMF γ) (u : γ → α) (v : γ → β) (h : ∀ c ∈ μ.support, Φ (u c) (v c))
    (ε : ℝ≥0∞ := 0) : Lift Φ ε (μ.map u) (μ.map v) := fun f g _ hfg => by
  rw [ex_map, ex_map]; exact le_add_right (ex_mono μ fun c hc => hfg _ _ (h c hc))

theorem refl (p : PMF α) {Φ : α → α → Prop} (h : ∀ a ∈ p.support, Φ a a) (ε : ℝ≥0∞ := 0) :
    Lift Φ ε p p := by simpa [PMF.map_id] using of_map (Φ := Φ) p id id h ε

theorem of_eq_map {u : β → α} (h : p = p'.map u) : Lift (fun a b => a = u b) ε p p' := by
  simpa [PMF.map_id, h] using of_map (Φ := fun a b => a = u b) p' u id (fun _ _ => rfl) ε

theorem bind {Ψ : α' → β' → Prop} {k : α → PMF α'} {k' : β → PMF β'} (h : Lift Φ ε p p')
    (hk : ∀ a ∈ p.support, ∀ b ∈ p'.support, Φ a b → Lift Ψ δ (k a) (k' b)) :
    Lift Ψ (ε + δ) (p.bind k) (p'.bind k') := fun f g hf hfg => by
  rw [ex_bind, ex_bind]
  have := h.mono_support hk (fun a => Ex (k a) f) (fun b => Ex (k' b) g + δ)
    (fun a => ex_le_of_le _ fun x _ => hf x) fun a b hab => hab f g hf hfg
  rw [ex_add, ex_const] at this
  exact this.trans (le_of_eq (by ring))

theorem bind_same {Ψ : α' → β' → Prop} (p : PMF α) {k : α → PMF α'} {k' : α → PMF β'}
    (hk : ∀ a ∈ p.support, Lift Ψ δ (k a) (k' a)) : Lift Ψ δ (p.bind k) (p.bind k') := by
  simpa using (refl p (Φ := Eq) fun _ _ => rfl).bind fun a ha b _ hab => hab ▸ hk a ha

theorem map_iff {u : γ → α} {γ' : Type*} {v : γ' → β} {μ : PMF γ} {ν : PMF γ'}
    (h : Lift (fun c c' => Φ (u c) (v c')) ε μ ν) : Lift Φ ε (μ.map u) (ν.map v) :=
  fun f g hf hfg => by
    rw [ex_map, ex_map]; exact h _ _ (fun _ => hf _) fun a b hab => hfg _ _ hab

theorem map_left {u : γ → α} {μ : PMF γ} (h : Lift (fun c b => Φ (u c) b) ε μ p') :
    Lift Φ ε (μ.map u) p' := by simpa [PMF.map_id] using map_iff (Φ := Φ) (v := id) h

theorem map_right {v : γ → β} {ν : PMF γ} (h : Lift (fun a c => Φ a (v c)) ε p ν) :
    Lift Φ ε p (ν.map v) := by simpa [PMF.map_id] using map_iff (Φ := Φ) (u := id) h

theorem pr_le (h : Lift Φ ε p p') {E : α → Prop} {E' : β → Prop} (hE : ∀ a b, Φ a b → E a → E' b) :
    Pr p E ≤ Pr p' E' + ε := by
  classical
  rw [pr_eq_ex, pr_eq_ex]
  refine h _ _ (fun a => by split_ifs <;> simp) fun a b hab => ?_
  by_cases ha : E a
  · simp [ha, hE a b hab ha]
  · simp [ha]

theorem close {u : α → γ} {v : β → γ} (h : Lift Φ ε p p') (huv : ∀ a b, Φ a b → u a = v b) :
    Close ε (p.map u) (p'.map v) :=
  Close.of_le fun E => by rw [Pr_map, Pr_map]; exact h.pr_le fun a b hab ha => huv a b hab ▸ ha

end Lift

theorem close_zero {α : Type*} {p q : PMF α} (h : Close 0 p q) : p = q := by
  ext a
  have := h (· = a)
  simp only [Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton, add_zero] at this
  exact le_antisymm this.1 this.2

namespace Comp
variable {Q : Type} {R : Q → Type} {α σ τ : Type} {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)}
/-- **Simulation until bad, with slack.** `Φ m` relates states that may still spend `m` of the
weight `v`. Each query keeps answers equal and states related, or goes bad, up to `w q * ε`. -/
theorem run_lift_bad {w v : Q → ℕ} {ε : ℝ≥0∞} (Φ : ℕ → σ → τ → Prop) (bad : σ → Prop)
    (bad' : τ → Prop) (hb : ∀ q s, bad s → ∀ o ∈ (h q s).support, bad o.2)
    (hb' : ∀ q t, bad' t → ∀ o ∈ (h' q t).support, bad' o.2)
    (step : ∀ q m s t, Φ (v q + m) s t → ¬ bad s → ¬ bad' t →
      Lift (fun o o' => bad o.2 ∨ bad' o'.2 ∨ (o.1 = o'.1 ∧ Φ m o.2 o'.2)) (w q * ε) (h q s) (h' q t))
    {c : Comp Q R α} {n m : ℕ} (hw : c.Cost w n) (hv : c.Cost v m) {s : σ} {t : τ} (hst : Φ m s t) :
    Lift (fun o o' => bad o.2 ∨ bad' o'.2 ∨ (o.1 = o'.1 ∧ ∃ m, Φ m o.2 o'.2)) (n * ε)
      (c.run h s) (c.run h' t) := by
  have stop : ∀ (c : Comp Q R α) s t δ, bad s ∨ bad' t →
      Lift (fun o o' => bad o.2 ∨ bad' o'.2 ∨ (o.1 = o'.1 ∧ ∃ m, Φ m o.2 o'.2)) δ
        (c.run h s) (c.run h' t) := fun c s t δ hbad =>
    Lift.of_forall (fun a ha b hb2 => hbad.imp (fun e => run_inv h bad hb c s e a ha)
      fun e => Or.inl (run_inv h' bad' hb' c t e b hb2)) δ
  induction hw generalizing m s t with
  | pure a n => exact Lift.pure (by exact Or.inr (Or.inr ⟨rfl, m, hst⟩)) _
  | query q k n _ ih =>
    by_cases hs : bad s ∨ bad' t
    · exact stop _ _ _ _ hs
    obtain ⟨hm, hk⟩ := hv.of_query
    rw [run_query, run_query, Nat.cast_add, add_mul]
    refine (step q (m - v q) s t (by rwa [Nat.add_sub_cancel' hm]) (fun e => hs (.inl e))
      fun e => hs (.inr e)).bind ?_
    rintro ⟨r, s'⟩ - ⟨r', t'⟩ - (e | e | ⟨e, he⟩)
    · exact Lift.of_forall (fun a ha b _ => .inl (run_inv h bad hb _ _ e a ha)) _
    · exact Lift.of_forall (fun a _ b hb2 => .inr (.inl (run_inv h' bad' hb' _ _ e b hb2))) _
    · cases e; exact ih r (hk r) he
  | sample p k n _ ih => exact Lift.bind_same p fun b _ => ih b (hv.of_sample b) hst

/-- Simulation with slack and a budget. -/
theorem run_lift_idx {w v : Q → ℕ} {ε : ℝ≥0∞} (Φ : ℕ → σ → τ → Prop)
    (step : ∀ q m s t, Φ (v q + m) s t →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ m o.2 o'.2) (w q * ε) (h q s) (h' q t))
    {c : Comp Q R α} {n m : ℕ} (hw : c.Cost w n) (hv : c.Cost v m) {s : σ} {t : τ} (hst : Φ m s t) :
    Lift (fun o o' => o.1 = o'.1 ∧ ∃ m, Φ m o.2 o'.2) (n * ε) (c.run h s) (c.run h' t) := by
  simpa using run_lift_bad Φ (fun _ => False) (fun _ => False) (by simp) (by simp)
    (fun q m s t e _ _ => by simpa using step q m s t e) hw hv hst

/-- Simulation with slack. -/
theorem run_lift {w : Q → ℕ} {ε : ℝ≥0∞} (Φ : σ → τ → Prop)
    (step : ∀ q s t, Φ s t →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) (w q * ε) (h q s) (h' q t))
    {c : Comp Q R α} {n : ℕ} (hw : c.Cost w n) {s : σ} {t : τ} (hst : Φ s t) :
    Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) (n * ε) (c.run h s) (c.run h' t) := by
  simpa using run_lift_idx (fun _ => Φ) (fun q _ => step q) hw (Cost.zero c) hst

/-- Exact simulation. -/
theorem run_lift_zero (Φ : σ → τ → Prop)
    (step : ∀ q s t, Φ s t → Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 (h q s) (h' q t))
    (c : Comp Q R α) {s : σ} {t : τ} (hst : Φ s t) :
    Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 (c.run h s) (c.run h' t) := by
  simpa using run_lift (ε := 0) Φ (by simpa using step) (Cost.zero c) hst

theorem run_fst_eq (Φ : σ → τ → Prop)
    (step : ∀ q s t, Φ s t → Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 (h q s) (h' q t))
    (c : Comp Q R α) {s : σ} {t : τ} (hst : Φ s t) :
    (c.run h s).map Prod.fst = (c.run h' t).map Prod.fst :=
  close_zero ((run_lift_zero Φ step c hst).close fun _ _ e => e.1)

/-- **Functional simulation** along a map of states, under an invariant. -/
theorem run_map_state (f : σ → τ) (I : σ → Prop)
    (hI : ∀ q s, I s → ∀ o ∈ (h q s).support, I o.2)
    (step : ∀ q s, I s → (h q s).map (fun o => (o.1, f o.2)) = h' q (f s))
    (c : Comp Q R α) (s : σ) (hs : I s) :
    (c.run h s).map (fun o => (o.1, f o.2)) = c.run h' (f s) := by
  induction c generalizing s with
  | pure a => simp [PMF.pure_map]
  | query q k ih =>
    rw [run_query, run_query, ← step q s hs, PMF.map_bind, PMF.bind_map]
    exact bind_congr_support _ fun o ho => ih _ _ (hI q s hs o ho)
  | sample p k ih => simp only [run_sample, PMF.map_bind, ih _ _ hs]

theorem run_map_state' (f : σ → τ)
    (step : ∀ q s, (h q s).map (fun o => (o.1, f o.2)) = h' q (f s)) (c : Comp Q R α) (s : σ) :
    (c.run h s).map (fun o => (o.1, f o.2)) = c.run h' (f s) :=
  run_map_state f (fun _ => True) (by simp) (fun q s _ => step q s) c s trivial

end Comp
end Sylvanite
