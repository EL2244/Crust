import OutsideTables.Proof.Wire.Ends.Base

/-! # Programs that read few cells, a sum with one fresh cell, and couplings with a cost for marked calls -/
noncomputable section
namespace OutsideTables.Wire.Ends.Macs
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_binds coupled_seq)
open scoped ENNReal
variable {Z Z' α β γ σ τ : Type} {V : Z → Type} {V' : Z' → Type}

/-- Each call meets `P`, and each result meets `Φ`. -/
def Does (P : Z → Prop) (Φ : α → Prop) : Prog Z V α → Prop
  | .ret a => Φ a
  | .draw _ k => ∀ b, Does P Φ (k b)
  | .ask z k => P z ∧ ∀ v, Does P Φ (k v)
namespace Does
variable {P P' : Z → Prop} {Φ Φ' : α → Prop} {Ψ : β → Prop} {c : Prog Z V α}
theorem mono (h : Does P Φ c) (a : ∀ z, P z → P' z) (b : ∀ x, Φ x → Φ' x) : Does P' Φ' c := by
  induction c with
  | ret x => exact b x h
  | draw l k ih => exact fun y => ih y (h y)
  | ask z k ih => exact ⟨a z h.1, fun v => ih v (h.2 v)⟩
theorem bind {f : α → Prog Z V β} (h : Does P Φ c) (hf : ∀ a, Φ a → Does P Ψ (f a)) : Does P Ψ (c >>= f) := by
  induction c with
  | ret x => exact hf x h
  | draw l k ih => exact fun y => ih y (h y)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem seq {f : α → Prog Z V β} (h : Does P (fun _ => True) c) (hf : ∀ a, Does P Ψ (f a)) : Does P Ψ (c >>= f) := h.bind fun a _ => hf a
theorem map {f : α → β} (h : Does P Φ c) (hf : ∀ a, Φ a → Ψ (f a)) : Does P Ψ (f <$> c) := h.bind (f := fun a => pure (f a)) hf
theorem sample (μ : PMF α) : Does (V := V) P (fun _ => True) (Common.sample μ) := fun _ => trivial
theorem call {z : Z} (h : P z) : Does (V := V) P (fun _ => True) (Common.call z) := ⟨h, fun _ => trivial⟩
theorem ite {e : Prop} {_ : Decidable e} {d : Prog Z V α} (h : e → Does P Φ c) (h' : ¬ e → Does P Φ d) : Does P Φ (if e then c else d) := by
  split_ifs with a; exacts [h a, h' a]
theorem each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Does P (fun _ => True) (f i)) : Does P (fun _ => True) (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).seq fun _ => (ih fun i => h i.succ).seq fun _ => trivial
theorem foldlM {f : α → β → Prog Z V α} (h : ∀ a b, Φ a → Does P Φ (f a b)) (l : List β) {a : α} (ha : Φ a) : Does P Φ (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih => exact (h a b ha).bind fun _ => ih
theorem serve {h : (z : Z') → σ → Prog Z V (V' z × σ)} (hh : ∀ z s, Does P (fun _ => True) (h z s)) {c : Prog Z' V' α} (hc : Leaves Φ c) (s : σ) :
    Does P (fun r => Φ r.1) (c.serve h s) := by
  induction c generalizing s with
  | ret x => exact hc
  | draw l k ih => exact fun y => ih y (hc y) s
  | ask z k ih => exact (hh z s).seq fun r => ih r.1 (hc r.1) r.2
theorem via {Q : Z' → Prop} {k : (z : Z) → Prog Z' V' (V z)} (hk : ∀ z, P z → Does Q (fun _ => True) (k z)) (h : Does P Φ c) : Does Q Φ (c.via k) := by
  induction c with
  | ret x => exact h
  | draw l f ih => exact fun y => ih y (h y)
  | ask z f ih => exact (hk z h.1).seq fun v => ih v (h.2 v)
variable {ν : (z : Z) → PMF (V z)}
/-- Other cells stay as they are. -/
theorem run (h : Does P Φ c) {T : Tab V} {r} (hr : r ∈ (lawWith (ro ν) c T).support) : Φ r.1 ∧ ∀ z, ¬ P z → r.2 z = T z := by
  induction c generalizing T with
  | ret x => rw [(PMF.mem_support_pure_iff ..).1 hr]; exact ⟨h, fun _ _ => rfl⟩
  | draw l k ih => obtain ⟨y, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih y (h y) hr
  | ask z k ih =>
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    refine ⟨(ih y.1 (h.2 _) hr).1, fun w hw => ((ih y.1 (h.2 _) hr).2 w hw).trans ?_⟩
    rw [(mem_ro ν hy).1, update_of_ne fun e : w = z => hw (e ▸ h.1)]
/-- A cell that is not read does not bear on the result. -/
theorem apart {z₀ : Z} (h : Does (· ≠ z₀) Φ c) (T : Tab V) (v) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro ν) c (update T z₀ v)) (fun r => φ r.1) = mean (lawWith (ro ν) c T) fun r => φ r.1 := by
  induction c generalizing T with
  | ret x => simp only [lawWith, mean_pure]
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_congr _ fun y _ => ih y (h y) T
  | ask z k ih =>
    simp only [lawWith, mean_bind]
    rcases e : T z with _ | w
    · rw [ro_none ν e, ro_none ν ((update_of_ne h.1 ..).trans e), mean_map, mean_map]
      exact mean_congr _ fun y _ => by rw [update_comm (Ne.symm h.1)]; exact ih y (h.2 y) _
    · rw [ro_some ν e, ro_some ν ((update_of_ne h.1 ..).trans e), mean_pure, mean_pure]; exact ih w (h.2 w) T
end Does

/-- A sum of values, one of which is uniform from a fresh cell that the others do not read, meets a given value with chance `1 / |W|`. -/
theorem guess {W : Type} [AddCommGroup W] [Fintype W] {ν : (z : Z) → PMF (V z)} {z₀ : Z} {n : ℕ} (f : Fin n → Prog Z V W) (i₀ : Fin n)
    (h₀ : ∀ T : Tab V, T z₀ = none → ∃ t : W → V z₀, lawWith (ro ν) (f i₀) T = (unif W).map fun w => (w, update T z₀ (some (t w))))
    (h : ∀ i, i ≠ i₀ → Does (· ≠ z₀) (fun _ => True) (f i)) (T : Tab V) (hT : T z₀ = none) (m : W) :
    mean (lawWith (ro ν) (each n f) T) (fun r => ind (m = ∑ i, r.1 i)) ≤ (Fintype.card W : ℝ≥0∞)⁻¹ := by
  induction n generalizing T m with
  | zero => exact i₀.elim0
  | succ n ih =>
    simp only [each_succ, mean_lawWith_seq, mean_lawWith_pure, Fin.sum_cons]
    cases i₀ using Fin.cases with
    | zero =>
      obtain ⟨t, e⟩ := h₀ T hT
      have d : Does (· ≠ z₀) (fun _ => True) (each n fun i => f i.succ) := .each fun i => h _ (Fin.succ_ne_zero i)
      rw [e, mean_map, mean_congr _ fun a _ => d.apart T (some (t a)) fun v => ind (m = a + ∑ i, v i), mean_comm]
      refine mean_le _ fun r _ => ?_
      simp only [← sub_eq_iff_eq_add, eq_comm (a := m - _)]
      rw [mean_ind_eq, PMF.uniformOfFintype_apply]
    | succ i₀ =>
      refine mean_le _ fun r hr => ?_
      simp only [← sub_eq_iff_eq_add']
      exact ih (fun i => f i.succ) i₀ h₀ (fun i e => h _ fun a => e (Fin.succ_injective _ a)) r.2
        ((((h 0 (Fin.succ_ne_zero i₀).symm).run hr).2 z₀ (not_not.2 rfl)).trans hT) _

/-- One draw, followed by steps that are coupled but on a rare event. -/
theorem coupled_unless {Rel : α → β → Prop} (μ : PMF γ) {f : γ → PMF α} {g : γ → PMF β} (bad : γ → Prop) {δ : ℝ≥0∞}
    (hδ : mean μ (fun c => ind (bad c)) ≤ δ) (h : ∀ c ∈ μ.support, ¬ bad c → Coupled Rel 1 0 (f c) (g c)) : Coupled Rel 1 δ (μ.bind f) (μ.bind g) :=
  fun F F' h1 hF => by
    rw [mean_bind, mean_bind, one_mul]
    exact (mean_le_add_bad μ (fun _ => mean_le_one _ h1) fun c hc b => by simpa using h c hc b F F' h1 hF).trans (add_le_add le_rfl hδ)
/-- Two hosts that are coupled at the cost `δ` for each marked call. -/
theorem coupled_calls {h : (x : Z) → σ → PMF (V x × σ)} {h' : (x : Z) → τ → PMF (V x × τ)} {Inv : σ → τ → Prop} {o : Z → Bool} {δ : ℝ≥0∞}
    (hh : ∀ x s t, Inv s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 ((o x).toNat * δ) (h x s) (h' x t))
    {c : Prog Z V α} {n : ℕ} (hc : Law.Calls o c n) {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 (n * δ) (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing n s t with
  | ret a => exact (Coupled.pure ⟨rfl, hs⟩).mono (fun _ _ r => r) le_rfl (by simp)
  | draw l k ih =>
    intro F F' h1 hF
    simp only [lawWith, mean_bind, one_mul]
    rw [← mean_add_const]
    exact mean_mono l fun b hb => by simpa only [one_mul] using ih b (hc b hb) hs F F' h1 hF
  | ask x k ih =>
    have := (hh x s t hs).bind (Rel₂ := fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        have := ih r.1 (hc.2 r.1) e.2; rwa [e.1] at this ⊢
    refine this.mono (fun _ _ r => r) (by rw [one_mul]) ?_
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hc.1]

end OutsideTables.Wire.Ends.Macs
