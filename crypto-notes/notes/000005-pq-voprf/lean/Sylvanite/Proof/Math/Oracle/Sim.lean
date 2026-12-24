import Sylvanite.Spec.Lemmas.Math.Oracle.Sim
import Sylvanite.Proof.Math.Oracle.Basic
import Sylvanite.Spec.Lemmas.Math.Oracle.BridgeLemmas
/-! Comparing one program's runs against two oracles. -/
open PMF ENNReal
namespace Sylvanite
open Privacy

namespace Lift
variable {α β γ α' β' : Type*} {Φ : α → β → Prop} {ε δ : ℝ≥0∞} {p : PMF α} {p' : PMF β}

theorem one (Φ : α → β → Prop) (p : PMF α) (p' : PMF β) : Lift Φ 1 p p' :=
  fun _ _ hf _ => le_add_left (ex_le_of_le p fun a _ => hf a)

/-- A coupling that fails with probability at most `ε`. -/
theorem of_coupling (μ : PMF γ) (u : γ → α) (v : γ → β)
    (h : Pr μ (fun c => ¬ Φ (u c) (v c)) ≤ ε) : Lift Φ ε (μ.map u) (μ.map v) := by
  classical
  intro f g hf hfg
  rw [ex_map, ex_map]
  rw [pr_eq_ex] at h
  refine le_trans (ex_mono μ fun c _ => ?_) ((ex_add μ _ _).le.trans (add_le_add le_rfl h))
  by_cases hc : Φ (u c) (v c)
  · exact le_add_right (hfg _ _ hc)
  · simp only [hc, not_false_eq_true, if_true]; exact le_add_left (hf _)

theorem of_close {p q : PMF α} (h : Close ε p q) : Lift Eq ε p q := fun f _ hf hfg =>
  (h.ex_le f hf).trans (add_le_add (ex_mono q fun a _ => hfg a a rfl) le_rfl)

theorem of_eq {p q : PMF α} (h : p = q) : Lift Eq ε p q := of_close (Close.of_eq h)

theorem of_map_eq {u : α → β} (h : p.map u = p') : Lift (fun a b => u a = b) ε p p' := by
  simpa [PMF.map_id, h] using of_map (Φ := fun a b => u a = b) p id u (fun _ _ => rfl) ε

theorem bind_left {Ψ : α' → β → Prop} {k : α → PMF α'}
    (hk : ∀ a ∈ p.support, Lift Ψ δ (k a) p') : Lift Ψ δ (p.bind k) p' := by
  simpa using bind_same (k' := fun _ => p') p hk

theorem bind_right {Ψ : α → β' → Prop} {k : β → PMF β'}
    (hk : ∀ b ∈ p'.support, Lift Ψ δ p (k b)) : Lift Ψ δ p (p'.bind k) := by
  simpa using bind_same (k := fun _ => p) p' hk

theorem trans {Ψ : β → γ → Prop} {p'' : PMF γ} (h : Lift Φ ε p p') (h' : Lift Ψ δ p' p'') :
    Lift (fun a c => ∃ b, Φ a b ∧ Ψ b c) (ε + δ) p p'' := fun f g hf hfg => by
  have h1 := h f (fun b => ⨆ a, ⨆ _ : Φ a b, f a) hf fun a b hab => le_iSup₂_of_le a hab le_rfl
  have h2 := h' (fun b => ⨆ a, ⨆ _ : Φ a b, f a) g (fun b => iSup₂_le fun a _ => hf a)
    fun b c hbc => iSup₂_le fun a hab => hfg a c ⟨b, hab, hbc⟩
  exact h1.trans ((add_le_add h2 le_rfl).trans (le_of_eq (by ring)))

/-- Equal unless a bad event happens on the right. -/
theorem close_bad_right {u : α → γ} {v : β → γ} {bad : β → Prop} (h : Lift Φ ε p p')
    (huv : ∀ a b, Φ a b → bad b ∨ u a = v b) : Close (ε + Pr p' bad) (p.map u) (p'.map v) :=
  Close.of_le fun E => by
    rw [Pr_map, Pr_map]
    refine (h.pr_le (E' := fun b => E (v b) ∨ bad b) fun a b hab ha => ?_).trans ?_
    · exact (huv a b hab).symm.imp_left fun e : u a = v b => e ▸ ha
    · exact (add_le_add (Pr_or _ _ _) le_rfl).trans (le_of_eq (by ring))

/-- Equal unless a bad event happens on the left. -/
theorem close_bad_left {u : α → γ} {v : β → γ} {bad : α → Prop} (h : Lift Φ ε p p')
    (huv : ∀ a b, Φ a b → bad a ∨ u a = v b) : Close (ε + Pr p bad) (p.map u) (p'.map v) :=
  Close.of_le fun E => by
    rw [Pr_map, Pr_map]
    have h1 := h.pr_le (E := fun a => E (u a) ∧ ¬ bad a) (E' := fun b => E (v b))
      fun a b hab ha => ((huv a b hab).resolve_left ha.2) ▸ ha.1
    refine (Pr_mono p (F := fun a => (E (u a) ∧ ¬ bad a) ∨ bad a) fun a _ ha => by tauto).trans ?_
    exact (Pr_or _ _ _).trans ((add_le_add h1 le_rfl).trans (le_of_eq (by ring)))
end Lift

namespace Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α γ σ τ : Type}
  {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)}

/-- Exact simulation until bad. -/
theorem run_until_bad (Φ : σ → τ → Prop) (bad : σ → Prop) (bad' : τ → Prop)
    (hb : ∀ q s, bad s → ∀ o ∈ (h q s).support, bad o.2)
    (hb' : ∀ q t, bad' t → ∀ o ∈ (h' q t).support, bad' o.2)
    (step : ∀ q s t, Φ s t → ¬ bad s → ¬ bad' t →
      Lift (fun o o' => bad o.2 ∨ bad' o'.2 ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0 (h q s) (h' q t))
    (c : Comp Q R α) {s : σ} {t : τ} (hst : Φ s t) :
    Lift (fun o o' => bad o.2 ∨ bad' o'.2 ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0
      (c.run h s) (c.run h' t) := by
  simpa using run_lift_bad (ε := 0) (fun _ => Φ) bad bad' hb hb'
    (fun q _ => by simpa using step q) (Cost.zero c) (Cost.zero c) hst

/-- **Identical until bad**: two oracles on one state space that agree on every outcome that is
not bad. -/
theorem close_until_bad {h₁ h₂ : ∀ q, σ → PMF (R q × σ)} (bad : σ → Prop)
    (hb : ∀ q s, bad s → ∀ o ∈ (h₂ q s).support, bad o.2)
    (step : ∀ q s, ¬ bad s → Lift (fun o o' => bad o'.2 ∨ o = o') 0 (h₁ q s) (h₂ q s))
    (c : Comp Q R α) (s : σ) :
    Close (Pr (c.run h₂ s) fun o => bad o.2) (c.run h₁ s) (c.run h₂ s) := by
  have := (run_until_bad (h := h₁) (h' := h₂) Eq (fun _ => False) bad (by simp) hb
    (fun q s t e _ hb => e ▸ (step q s (e ▸ hb)).mono
      (fun a b hab => .inr (hab.imp_right fun e : a = b => ⟨e ▸ rfl, e ▸ rfl⟩)) le_rfl) c
    (rfl : s = s)).close_bad_right (u := id) (v := id) (bad := fun o => bad o.2)
    fun a b hab => (hab.resolve_left id).imp_right fun e => Prod.ext e.1 e.2
  simpa [PMF.map_id] using this

/-- Oracles that agree on reachable states give the same run. -/
theorem run_congr {h₁ h₂ : ∀ q, σ → PMF (R q × σ)} (I : σ → Prop)
    (hI : ∀ q s, I s → ∀ o ∈ (h₁ q s).support, I o.2) (step : ∀ q s, I s → h₁ q s = h₂ q s)
    (c : Comp Q R α) (s : σ) (hs : I s) : c.run h₁ s = c.run h₂ s := by
  have := run_map_state (h := h₁) (h' := h₂) id I hI
    (fun q s hs => step q s hs ▸ PMF.map_id _) c s hs
  exact (PMF.map_id _).symm.trans this

/-- **Potential bound.** If every query keeps `I` and a query from a state with `I` raises the expected potential by at
most `w q * ε`, then a run of cost `n` from a state with `I` raises it by at most `n * ε`. -/
theorem run_potential {w : Q → ℕ} {ε : ℝ≥0∞} (φ : σ → ℝ≥0∞) (I : σ → Prop)
    (hI : ∀ q s, I s → ∀ o ∈ (h q s).support, I o.2)
    (step : ∀ q s, I s → Ex (h q s) (fun o => φ o.2) ≤ φ s + w q * ε)
    {c : Comp Q R α} {n : ℕ} (hw : c.Cost w n) (s : σ) (hs : I s) :
    Ex (c.run h s) (fun o => φ o.2) ≤ φ s + n * ε := by
  induction hw generalizing s with
  | pure a n => simp [ex_pure]
  | query q k n _ ih =>
    rw [run_query, ex_bind]
    refine (ex_le_add _ fun o ho => ih o.1 o.2 (hI q s hs o ho)).trans ?_
    rw [Nat.cast_add, add_mul, ← add_assoc]; gcongr; exact step q s hs
  | sample p k n _ ih => rw [run_sample, ex_bind]; exact ex_le_of_le _ fun b _ => ih b s hs

/-- Hazard bound for any oracle, with a budget: a query from a good state goes bad with
probability at most `w q * ε`. -/
theorem run_hazard {w v : Q → ℕ} {ε : ℝ≥0∞} (I : ℕ → σ → Prop) (bad : σ → Prop)
    (hI : ∀ q m s, I (v q + m) s → ¬ bad s → ∀ o ∈ (h q s).support, bad o.2 ∨ I m o.2)
    (step : ∀ q m s, I (v q + m) s → ¬ bad s → Pr (h q s) (fun o => bad o.2) ≤ w q * ε)
    {c : Comp Q R α} {n m : ℕ} (hw : c.Cost w n) (hv : c.Cost v m) (s : σ) (hs : I m s)
    (hb : ¬ bad s) : Pr (c.run h s) (fun o => bad o.2) ≤ n * ε := by
  classical
  induction hw generalizing s m with
  | pure a n => rw [pr_eq_zero (by simpa using hb)]; exact zero_le
  | query q k n _ ih =>
    obtain ⟨hm, hk⟩ := hv.of_query
    rw [← Nat.add_sub_cancel' hm] at hs
    rw [run_query, pr_bind_ex]
    refine (ex_le_add _ (g := fun o => if bad o.2 then 1 else 0) (c := n * ε)
      fun o ho => ?_).trans ?_
    · split_ifs with e
      · exact (Pr_le_one _ _).trans le_self_add
      · rw [zero_add]; exact ih _ (hk _) _ ((hI q _ s hs hb o ho).resolve_left e) e
    · rw [← pr_eq_ex, Nat.cast_add, add_mul]; gcongr; exact step q _ s hs hb
  | sample p k n _ ih => exact Pr_bind_le _ _ _ fun b _ => ih b (hv.of_sample b) s hs hb

/-- **Contextual replacement.** `real` answers with programs over an oracle `g`; `ideal` may
read and write that oracle's state. If one call can be swapped under every continuation of cost
at most `T`, at a loss of `w q * δ`, then all calls can. -/
theorem replace {w v : Q → ℕ} {u : Q' → ℕ} {δ : ℝ≥0∞} {T : ℕ} (g : ∀ q, τ → PMF (R' q × τ))
    (real : ∀ q, σ → Comp Q' R' (R q × σ)) (ideal : ∀ q, σ × τ → PMF (R q × σ × τ))
    (I : ℕ → σ × τ → Prop) (hreal : ∀ q s, (real q s).Cost u (v q))
    (hI : ∀ q m x, I (v q + m) x → ∀ o ∈ (ideal q x).support, I m o.2)
    (step : ∀ q m s t (K : R q × σ → Comp Q' R' γ), I (v q + m) (s, t) → (∀ o, (K o).Cost u T) →
      Close (w q * δ) (((real q s >>= K).run g t).map Prod.fst)
        ((ideal q (s, t)).bind fun o => ((K (o.1, o.2.1)).run g o.2.2).map Prod.fst))
    {c : Comp Q R α} {n m m' : ℕ} (hw : c.Cost w n) (hv : c.Cost v m)
    (K : α × σ → Comp Q' R' γ) (hK : ∀ o, (K o).Cost u m') (hT : m + m' ≤ T)
    (s : σ) (t : τ) (hs : I m (s, t)) :
    Close (n * δ) (((c.sim real s >>= K).run g t).map Prod.fst)
      ((c.run ideal (s, t)).bind fun o => ((K (o.1, o.2.1)).run g o.2.2).map Prod.fst) := by
  induction hw generalizing m s t with
  | pure a n => exact Close.of_eq (by simp)
  | query q k n _ ih =>
    obtain ⟨hm, hk⟩ := hv.of_query
    rw [← Nat.add_sub_cancel' hm] at hs
    rw [sim_query, bind_assoc', run_query, PMF.bind_bind, Nat.cast_add, add_mul]
    refine (step q _ s t _ hs fun o =>
      ((hk o.1).sim hreal o.2).bind' hK (by omega)).trans (Close.bind_left fun o ho => ?_)
    exact ih o.1 (hk o.1) (by omega) o.2.1 o.2.2 (hI q _ _ hs o ho)
  | sample p k n _ ih =>
    rw [sim_sample, sample_bind, run_sample, run_sample, PMF.map_bind, PMF.bind_bind]
    exact Close.bind_left fun b _ => ih b (hv.of_sample b) hT s t hs

end Comp
end Sylvanite
