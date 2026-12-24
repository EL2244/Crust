import Common.Tools.Law
/-! # Draws that are put off

A host that draws hidden values early is compared with one that draws them late. A kernel gives the states of the first host
from a state of the second. -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Function Common
open scoped ENNReal

/-- If each answer carries tests that agree under the kernel to tests that agree, then so does each whole run. -/
theorem mean_kernel {Q α σ σ' τ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → σ' → PMF (R x × σ'))
    (K : τ → PMF σ) (π : τ → σ') (Inv : τ → Prop)
    (step : ∀ x (F : R x × σ → ℝ≥0∞) (F' : R x × σ' → ℝ≥0∞), (∀ a t, Inv t → (mean (K t) fun s => F (a, s)) = F' (a, π t)) →
      ∀ t, Inv t → (mean (K t) fun s => mean (h x s) F) = mean (h' x (π t)) F')
    (φ : α × σ → ℝ≥0∞) (φ' : α × σ' → ℝ≥0∞) (e : ∀ a t, Inv t → (mean (K t) fun s => φ (a, s)) = φ' (a, π t))
    (p : Prog Q R α) (t : τ) (ht : Inv t) :
    (mean (K t) fun s => mean (lawWith h p s) φ) = mean (lawWith h' p (π t)) φ' := by
  induction p generalizing t with
  | ret a => simpa only [lawWith, mean_pure] using e a t ht
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact congrArg _ (funext fun b => ih b t ht)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact step x _ _ (fun a t ht => ih a t ht) t ht

variable {α : Type}
/-- The values `γ`, drawn afresh at each index under `n` for which `p` names a distribution. -/
def redo (p : ℕ → Option (PMF α)) (γ : ℕ → α) : ℕ → PMF (ℕ → α)
  | 0 => pure γ
  | n + 1 => (redo p γ n).bind fun v => (p n).elim (pure v) fun q => q.map (update v n)
theorem redo_congr {p p' : ℕ → Option (PMF α)} (γ : ℕ → α) {n : ℕ} (h : ∀ i < n, p i = p' i) : redo p γ n = redo p' γ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [redo, redo, ih fun i hi => h i (by omega), h n (by omega)]
theorem redo_succ {p : ℕ → Option (PMF α)} (γ : ℕ → α) {n : ℕ} (h : p n = none) : redo p γ (n + 1) = redo p γ n := by
  rw [redo, h]; exact PMF.bind_pure _
theorem mean_redo_succ (p : ℕ → Option (PMF α)) (γ : ℕ → α) (n : ℕ) (F : (ℕ → α) → ℝ≥0∞) : mean (redo p γ (n + 1)) F =
    mean (redo p γ n) fun v => (p n).elim (F v) fun q => mean q fun a => F (update v n a) := by
  rw [redo, mean_bind]
  cases p n <;> simp
/-- A value that is not drawn afresh may be set before or after. -/
theorem mean_redo_update {p : ℕ → Option (PMF α)} {i : ℕ} (hi : p i = none) (γ : ℕ → α) (a : α) (n : ℕ)
    (F : (ℕ → α) → ℝ≥0∞) : (mean (redo p γ n) fun v => F (update v i a)) = mean (redo p (update γ i a) n) F := by
  induction n generalizing F with
  | zero => simp [redo]
  | succ n ih =>
    rw [mean_redo_succ, mean_redo_succ, ← ih]
    refine congrArg _ (funext fun v => ?_)
    cases e : p n with
    | none => rfl
    | some q =>
      have : n ≠ i := fun c => by rw [c, hi] at e; cases e
      simp only [Option.elim_some, update_comm this]
theorem redo_support {p : ℕ → Option (PMF α)} {i : ℕ} (hi : p i = none) {γ : ℕ → α} {n : ℕ} {v : ℕ → α}
    (hv : v ∈ (redo p γ n).support) : v i = γ i := by
  induction n generalizing v with
  | zero => rw [(PMF.mem_support_pure_iff _ _).1 hv]
  | succ n ih =>
    obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
    cases e : p n with
    | none => rw [e] at h; rw [(PMF.mem_support_pure_iff _ _).1 h, ih hw]
    | some q =>
      rw [e] at h
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      have : i ≠ n := fun c => by rw [← c, hi] at e; cases e
      rw [update_of_ne this, ih hw]
/-- One draw may be made first. -/
theorem mean_redo_first {p : ℕ → Option (PMF α)} {i n : ℕ} {q : PMF α} (hn : i < n) (hi : p i = some q) (γ : ℕ → α)
    (F : (ℕ → α) → ℝ≥0∞) :
    mean (redo p γ n) F = mean q fun a => mean (redo (update p i none) (update γ i a) n) F := by
  induction n generalizing F with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
    · simp only [mean_redo_succ, ih h, update_of_ne h.ne']
    · have c : redo p γ i = redo (update p i none) γ i := redo_congr γ fun j hj => (update_of_ne hj.ne ..).symm
      simp only [mean_redo_succ, hi, update_self, Option.elim_some, Option.elim_none]
      rw [mean_comm, c]
      exact congrArg _ (funext fun a => mean_redo_update (update_self ..) γ a i F)
theorem redo_mem {p : ℕ → Option (PMF α)} {i n : ℕ} {q : PMF α} (hn : i < n) (hi : p i = some q) {γ v : ℕ → α}
    (hv : v ∈ (redo p γ n).support) : v i ∈ q.support := by
  have e := mean_redo_first hn hi γ fun v => ind (v i ∉ q.support)
  rw [mean_congr q (g' := fun _ => 0) fun a ha => (mean_ind_eq_zero _ _).2 fun w hw => by
    rw [redo_support (update_self ..) hw, update_self]; exact not_not.2 ha, mean_const] at e
  exact not_not.1 ((mean_ind_eq_zero _ _).1 e v hv)
end ExactSeeds.Proof.Batch
