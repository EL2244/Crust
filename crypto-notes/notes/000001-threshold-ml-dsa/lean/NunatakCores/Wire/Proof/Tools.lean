import NunatakCores.Proof.Tools
/-! # Hidden values given the view, sums under fresh pads, and cells that are drawn anew -/
noncomputable section
namespace NunatakCores.Wire
open Classical Finset Function Common
open scoped ENNReal
variable {Q α σ τ Ω : Type} {R : Q → Type}

/-- Let the state of the first host be a function of the state of the second and of hidden values, whose distribution each step carries
on, up to `ε` at a marked call. Then the first host gives each caller at most what the second gives, plus `ε` for each marked call. -/
theorem posterior {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (join : τ → Ω → σ) (Good : PMF Ω → τ → Prop)
    {o : Q → Bool} {ε : ℝ≥0∞}
    (step : ∀ x μ t, Good μ t → ∃ ν : R x × τ → PMF Ω, (∀ r ∈ (h' x t).support, Good (ν r) r.2) ∧ ∀ F : R x × σ → ℝ≥0∞, (∀ r, F r ≤ 1) →
      mean μ (fun ω => mean (h x (join t ω)) F) ≤ mean (h' x t) (fun r => mean (ν r) fun ω => F (r.1, join r.2 ω)) + (o x).toNat * ε)
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (one : ∀ r, φ r ≤ 1) (last : ∀ a t ω, φ (a, join t ω) ≤ φ' (a, t))
    (D : Prog Q R α) {n : ℕ} (c : Law.Calls o D n) {μ t} (good : Good μ t) :
    mean μ (fun ω => mean (lawWith h D (join t ω)) φ) ≤ mean (lawWith h' D t) φ' + n * ε := by
  induction D generalizing n μ t with
  | ret a =>
    simp only [lawWith, mean_pure]
    exact (mean_le _ fun ω _ => last a t ω).trans le_self_add
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm, ← mean_const l (n * ε), ← mean_add]
    exact mean_mono _ fun b hb => ih b (c b hb) good
  | ask x k ih =>
    obtain ⟨ν, next, le⟩ := step x μ t good
    simp only [lawWith, mean_bind]
    refine (le _ fun r => mean_le_one _ one).trans ?_
    have : (n : ℝ≥0∞) = (n - (o x).toNat : ℕ) + (o x).toNat := by exact_mod_cast (Nat.sub_add_cancel c.1).symm
    rw [this, add_mul, ← add_assoc, ← mean_const (h' x t) ((n - (o x).toNat : ℕ) * ε), ← mean_add]
    exact add_le_add (mean_mono _ fun r hr => ih r.1 (c.2 r.1) (next r hr)) le_rfl

section Uniform
variable {G P : Type} [AddCommGroup G] [Fintype G] [Fintype P] [DecidableEq P]
theorem mean_shift (c : G) (φ : G → ℝ≥0∞) : mean (unif G) (fun u => φ (c + u)) = mean (unif G) φ := mean_unif_equiv (Equiv.addLeft c) φ
theorem mean_flip (c : G) (φ : G → ℝ≥0∞) : mean (unif G) (fun u => φ (c - u)) = mean (unif G) φ := mean_unif_equiv (Equiv.subLeft c) φ
/-- A sum that holds one fresh pad is uniform. -/
theorem mean_sum_pads (c : G) {S : Finset P} {i : P} (hi : i ∈ S) (φ : G → ℝ≥0∞) :
    mean (unif (P → G)) (fun u => φ (c + ∑ l ∈ S, u l)) = mean (unif G) φ := by
  have (d : G) : mean (unif (P → G)) (fun u => φ (c + ∑ l ∈ S, u l)) = mean (unif (P → G)) fun u => φ (c + ∑ l ∈ S, u l + d) := by
    rw [← mean_shift (Pi.single i d)]
    refine mean_congr _ fun u _ => congrArg φ ?_
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', if_pos hi]; abel
  rw [← mean_const (unif G) (mean _ _), mean_congr _ fun d _ => this d, mean_comm]
  exact (mean_congr _ fun u _ => mean_shift _ φ).trans (mean_const _ _)
theorem mean_hit (c : G) : mean (unif G) (fun u => ind (u = c)) ≤ (Fintype.card G : ℝ≥0∞)⁻¹ := by
  simpa using mean_unif_set {c} 1 (by simp)
end Uniform
/-- One entry of a uniform table is uniform. -/
theorem mean_entry {P β : Type} [Fintype P] [DecidableEq P] [Fintype β] [Nonempty β] (i : P) (φ : (P → β) → ℝ≥0∞) :
    mean (unif (P → β)) φ = mean (unif (P → β)) fun u => mean (unif β) fun b => φ (update u i b) := by
  have swap := mean_unif_equiv (Involutive.toPerm (fun x : (P → β) × β => (update x.1 i x.2, x.1 i)) fun x => by simp) fun x => φ x.1
  rw [mean_unif_prod, mean_unif_prod] at swap
  simp only [mean_const] at swap
  exact swap.symm

section Cells
variable {ι β : Type} [DecidableEq ι] [Fintype β] [Nonempty β]
/-- The cell `i` drawn anew. -/
def again (η : PMF (ι → β)) (i : ι) : PMF (ι → β) := η.bind fun h => (unif β).map (update h i)
theorem mean_again (η : PMF (ι → β)) (i : ι) (φ) : mean (again η i) φ = mean η fun h => mean (unif β) fun y => φ (update h i y) := by
  simp only [again, mean_bind, mean_map]
theorem again_again (η : PMF (ι → β)) (i : ι) : again (again η i) i = again η i :=
  ext_mean fun φ => by simp only [mean_again, update_idem, mean_const]
theorem again_stays {η : PMF (ι → β)} {i : ι} (h : again η i = η) (j : ι) : again (again η j) i = again η j := by
  by_cases e : i = j
  · rw [e, again_again]
  · refine ext_mean fun φ => ?_
    conv_rhs => rw [← h]
    simp only [mean_again]
    exact mean_congr _ fun h _ => by rw [mean_comm]; simp only [update_comm e]
end Cells

/-- A property of all results holds of each run. -/
theorem leaves_serve {Q' : Type} {R' : Q' → Type} {P : α → Prop} {c : Prog Q R α} (hc : Leaves P c) (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (c.serve k s) := by
  have bind {β γ : Type} {P : γ → Prop} (d : Prog Q' R' β) {f : β → Prog Q' R' γ} (h : ∀ b, Leaves P (f b)) : Leaves P (d.bind f) := by
    induction d with
    | ret a => exact h a
    | draw l k ih => exact ih
    | ask x k ih => exact ih
  induction c generalizing s with
  | ret a => exact hc
  | draw l f ih => exact fun b => ih b (hc b) s
  | ask x f ih => exact bind _ fun r => ih _ (hc _) _
theorem leaves_fixed {P : α → Prop} {c : Prog Q R α} (hc : Leaves P c) (g : (x : Q) → R x) : ∀ r ∈ (fixed g c).support, P r := by
  induction c with
  | ret a => intro r hr; rwa [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hc b) r hb
  | ask x f ih => exact ih _ (hc _)
end NunatakCores.Wire
