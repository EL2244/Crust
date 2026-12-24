import Ogive.Proof.Core.Base
/-! # Independent draws along a list, and runs under a kernel between states -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open scoped ENNReal
variable {ρ : Row} {M : Model ρ} {σ τ α β : Type}

/-- One draw for each entry of a list. -/
def draws (κ : α → PMF β) : List α → PMF (List β)
  | [] => .pure []
  | a :: l => (κ a).bind fun b => (draws κ l).map (b :: ·)
variable (κ : α → PMF β)
theorem mean_draws_cons (a : α) (l : List α) (F : List β → ℝ≥0∞) :
    mean (draws κ (a :: l)) F = mean (κ a) fun b => mean (draws κ l) fun t => F (b :: t) := by
  simp only [draws, mean_bind, mean_map]
theorem draws_set {l : List α} {j : ℕ} (h : j < l.length) (a : α) (F : List β → ℝ≥0∞) :
    mean (draws κ (l.set j a)) F = mean (κ a) fun b => mean (draws κ l) fun t => F (t.set j b) := by
  induction l generalizing j F with
  | nil => cases h
  | cons a' l ih =>
    cases j with
    | zero => simp only [List.set_cons_zero, mean_draws_cons, mean_const]
    | succ j =>
      simp only [List.set_cons_succ, mean_draws_cons]
      rw [mean_comm (κ a)]
      exact congrArg _ (funext fun b => ih (by simpa using h) _)
theorem draws_pull {l : List α} {j : ℕ} {a : α} (h : l[j]? = some a) (F : List β → ℝ≥0∞) :
    mean (draws κ l) F = mean (κ a) fun b => mean (draws κ l) fun t => F (t.set j b) := by
  obtain ⟨h', rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [← draws_set κ h', List.set_getElem_self]
theorem draws_append (l : List α) (a : α) (F : List β → ℝ≥0∞) :
    mean (draws κ (l ++ [a])) F = mean (draws κ l) fun t => mean (κ a) fun b => F (t ++ [b]) := by
  induction l generalizing F with
  | nil => simp only [List.nil_append, draws, mean_bind, mean_map, mean_pure]
  | cons a' l ih => simp only [List.cons_append, mean_draws_cons, ih]
theorem draws_at {l : List α} {t : List β} (ht : t ∈ (draws κ l).support) :
    t.length = l.length ∧ ∀ (j : ℕ) a, l[j]? = some a → ∃ b ∈ (κ a).support, t[j]? = some b := by
  induction l generalizing t with
  | nil => obtain rfl := (PMF.mem_support_pure_iff _ _).1 ht; exact ⟨rfl, fun _ _ h => by cases h⟩
  | cons a' l ih =>
    obtain ⟨b, hb, h₁⟩ := (PMF.mem_support_bind_iff ..).1 ht
    obtain ⟨t, ht', rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
    refine ⟨congrArg (· + 1) (ih ht').1, fun j a h => ?_⟩
    cases j with
    | zero => cases h; exact ⟨b, hb, rfl⟩
    | succ j => exact (ih ht').2 j a h

theorem fixed_sample' {Z : Type} {V : Z → Type} (G : (z : Z) → V z) (p : PMF β) : fixed G (sample p : Prog Z V β) = p := PMF.bind_pure p
/-- A run from a state is bounded by the mean of the runs from the states that a kernel draws. -/
theorem run_kernel {Even : Table → Prop} {guard : Bool} {dealt : σ → Bool} {host : Start → (c : Call M) → σ → P (c.Reply × σ)}
    {last : Start → Bytes × Sig → σ → P Bool} {dealt' : τ → Bool} {host' : Start → (c : Call M) → τ → P (c.Reply × τ)}
    {last' : Start → Bytes × Sig → τ → P Bool} (w : Start) (G : Bytes → Out) (K : σ → PMF τ) (Inv : σ → Prop)
    (deal : ∀ s, ∀ t ∈ (K s).support, dealt' t = dealt s)
    (fin : ∀ o s, ∀ t ∈ (K s).support, fixed G (last w o s) true ≤ fixed G (last' w o t) true)
    (keep : ∀ c s, Inv s → ∀ y ∈ (fixed G (host w c s)).support, Inv y.2)
    (step : ∀ c s (F : c.Reply × τ → ℝ≥0∞), Inv s → (mean (fixed G (host w c s)) fun y => mean (K y.2) fun t => F (y.1, t)) ≤
      mean (K s) fun t => mean (fixed G (host' w c t)) F) (p : Prog (Call M) Call.Reply (Bytes × Sig)) (s : σ) (hs : Inv s) :
    fixed G (run Even guard dealt host last w p s) true ≤ mean (K s) fun t => fixed G (run Even guard dealt' host' last' w p t) true := by
  induction p generalizing s with
  | ret o => exact (mean_const (K s) _).symm.trans_le (mean_mono _ (fin o s))
  | draw q k ih =>
    refine (bind_true _ _).trans_le (le_trans (mean_mono q fun b _ => ih b s hs) (le_of_eq ?_))
    rw [mean_comm]; exact congrArg _ (funext fun t => (bind_true _ _).symm)
  | ask c k ih =>
    by_cases h : guard → Fair Even w (dealt s) c
    · rw [run, if_pos h, fixed_bind, bind_true]
      refine le_trans (mean_mono _ fun y hy => ih y.1 y.2 (keep c s hs y hy)) ((step c s
        (fun y => fixed G (run Even guard dealt' host' last' w (k y.1) y.2) true) hs).trans (le_of_eq (mean_congr _ fun t ht => ?_)))
      rw [run, if_pos (deal s t ht ▸ h), fixed_bind, bind_true]; rfl
    · rw [run, if_neg h]
      exact le_trans (le_of_eq (by show (PMF.pure false) true = 0; simp)) zero_le
end Ogive.Core
