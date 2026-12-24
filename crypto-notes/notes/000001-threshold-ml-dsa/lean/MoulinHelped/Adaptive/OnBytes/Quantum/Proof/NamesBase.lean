import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Plan
import Common.Hops.Proof.HiddenBase
import Common.Hops.Proof.LawVia
/-! # Means of runs beside an environment and private oracles, and a simulation until a state is lost -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Rare
open Classical Common Function
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map avg_add)
open scoped ENNReal
variable {Q S Z σ τ α β : Type} {R : Q → Type} {RS : S → Type} {V : Z → Type}
  (h : (x : S) → τ → PMF (RS x × τ)) (ν : (z : Z) → PMF (V z))

abbrev Tb (V : Z → Type) := (z : Z) → Option (V z)
/-- The mean of F at the end of q, from the table T and the environment's state u. -/
def W (q : Prog (S ⊕ Z) (Two RS V) α) (F : α → Tb V → τ → ℝ≥0∞) (T : Tb V) (u : τ) : ℝ≥0∞ :=
  avg (lawWith h (q.serve (keeps ν) T) u) fun r => F r.1.1 r.1.2 r.2
theorem W_ret (a : α) (F T u) : W h ν (.ret a : Prog (S ⊕ Z) (Two RS V) α) F T u = F a T u := avg_pure ..
theorem W_draw (p : PMF β) (f : β → Prog (S ⊕ Z) (Two RS V) α) (F T u) : W h ν (.draw p f) F T u = avg p fun b => W h ν (f b) F T u :=
  avg_bind' ..
theorem W_bind (q : Prog (S ⊕ Z) (Two RS V) β) (f : β → Prog (S ⊕ Z) (Two RS V) α) (F T u) :
    W h ν (q.bind f) F T u = W h ν q (fun a T u => W h ν (f a) F T u) T u := by
  unfold W; rw [Law.serve_bind]
  exact (congrArg (avg · _) (lawWith_bind ..)).trans (avg_bind' ..)
theorem W_ask (c : S ⊕ Z) (f : Two RS V c → Prog (S ⊕ Z) (Two RS V) α) (F T u) :
    W h ν (.ask c f) F T u = avg (lawWith h (keeps ν c T) u) fun r => W h ν (f r.1.1) F r.1.2 r.2 :=
  (congrArg (avg · _) (lawWith_bind (h := h) (keeps ν c T) (fun r => (f r.1).serve (keeps ν) r.2) u)).trans (avg_bind' ..)
theorem W_leaves {P : α → Prop} {F F' : α → Tb V → τ → ℝ≥0∞} (le : ∀ a, P a → ∀ T u, F a T u ≤ F' a T u)
    (q : Prog (S ⊕ Z) (Two RS V) α) : Leaves P q → ∀ T u, W h ν q F T u ≤ W h ν q F' T u := by
  induction q with
  | ret a => exact fun l T u => by rw [W_ret, W_ret]; exact le a l T u
  | draw p f ih => exact fun l T u => by rw [W_draw, W_draw]; exact avg_mono _ fun b => ih b (l b) T u
  | ask c f ih => exact fun l T u => by rw [W_ask, W_ask]; exact avg_mono _ fun r => ih _ (l _) _ _
theorem W_mono {F F' : α → Tb V → τ → ℝ≥0∞} (le : ∀ a T u, F a T u ≤ F' a T u) (q : Prog (S ⊕ Z) (Two RS V) α) (T u) :
    W h ν q F T u ≤ W h ν q F' T u := avg_mono _ fun _ => le ..
theorem W_const (q : Prog (S ⊕ Z) (Two RS V) α) (c : ℝ≥0∞) (T u) : W h ν q (fun _ _ _ => c) T u = c := avg_const ..
theorem W_map (q : Prog (S ⊕ Z) (Two RS V) β) (f : β → α) (F T u) : W h ν (f <$> q) F T u = W h ν q (fun b => F (f b)) T u :=
  (W_bind h ν q _ F T u).trans (congrArg (W h ν q · T u) (funext fun _ => funext fun _ => funext fun _ => W_ret ..))

variable (host : (x : Q) → σ → Prog (S ⊕ Z) (Two RS V) (R x × σ))
theorem lost_zero {dead : σ → Prop} (stay : ∀ x s, dead s → Leaves (fun r => dead r.2) (host x s)) {F : α × σ → ℝ≥0∞}
    (lost : ∀ a s, dead s → F (a, s) = 0) (p : Prog Q R α) : ∀ s T u, dead s → W h ν (p.serve host s) (fun r _ _ => F r) T u = 0 := by
  induction p with
  | ret a => exact fun s T u d => (W_ret ..).trans (lost a s d)
  | draw q f ih => exact fun s T u d => le_antisymm ((W_draw ..).trans_le ((avg_mono _ fun b => (ih b s T u d).le).trans (avg_const ..).le)) zero_le
  | ask x f ih =>
    intro s T u d
    refine le_antisymm ((W_bind h ν (host x s) _ _ T u).trans_le ?_) zero_le
    exact (W_leaves h ν (fun r d' T u => (ih r.1 r.2 T u d').le) _ (stay x s d) T u).trans (W_const ..).le
theorem sim {Rel : σ → σ → Prop} {dead : σ → Prop} (stay : ∀ x s, dead s → Leaves (fun r => dead r.2) (host x s))
    (step : ∀ x s s', Rel s s' → (∃ (f : Prog (S ⊕ Z) (Two RS V) (R x)) (s₁ s₁' : σ), host x s = (·, s₁) <$> f ∧ host x s' = (·, s₁') <$> f ∧ Rel s₁ s₁') ∨
      Leaves (fun r => dead r.2) (host x s)) {F F' : α × σ → ℝ≥0∞} (lost : ∀ a s, dead s → F (a, s) = 0)
    (le : ∀ a s s', Rel s s' → F (a, s) ≤ F' (a, s')) (p : Prog Q R α) : ∀ s s' T u, Rel s s' →
    W h ν (p.serve host s) (fun r _ _ => F r) T u ≤ W h ν (p.serve host s') (fun r _ _ => F' r) T u := by
  induction p with
  | ret a => exact fun s s' T u r => (W_ret ..).trans_le ((le a s s' r).trans (W_ret h ν (a, s') (fun r _ _ => F' r) T u).ge)
  | draw q f ih => exact fun s s' T u r => (W_draw ..).trans_le ((avg_mono _ fun b => ih b s s' T u r).trans (W_draw ..).ge)
  | ask x f ih =>
    intro s s' T u r
    refine (W_bind h ν (host x s) _ _ T u).trans_le (le_trans ?_ (W_bind h ν (host x s') _ _ T u).ge)
    rcases step x s s' r with ⟨g, s₁, s₁', e, e', r'⟩ | d
    · rw [e, e', W_map, W_map]; exact W_mono h ν (fun a T u => ih a s₁ s₁' T u r') ..
    · exact (W_leaves h ν (fun r d' T u => (lost_zero h ν host stay lost _ r.2 T u d').le) _ d T u).trans ((W_const ..).le.trans zero_le)

/-- 1 on the event, and else 0. -/
def ind (P : Prop) : ℝ≥0∞ := if P then 1 else 0
theorem avg_ind (p : PMF α) (P : α → Prop) : avg p (fun a => ind (P a)) = p.toOuterMeasure {a | P a} := by
  rw [PMF.toOuterMeasure_apply]; unfold avg ind
  exact tsum_congr fun a => by by_cases c : P a <;> simp [Set.indicator, c]
theorem avg_sum {ι : Type} (l : Finset ι) (p : PMF α) (F : ι → α → ℝ≥0∞) : avg p (fun a => ∑ i ∈ l, F i a) = ∑ i ∈ l, avg p (F i) := by
  induction l using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact avg_const ..
  | insert i l n ih => simp only [Finset.sum_insert n]; rw [avg_add, ih]
theorem pr_eq (E : Env S RS) (q : Prog (S ⊕ Z) (Two RS V) α) (P : α → Prop) : Quantum.Textbook.pr (E.law (aside ν q)) P =
    (avg E.start fun u => W E.answer ν q (fun a _ _ => ind (P a)) (fun _ => none) u).toReal := by
  unfold Quantum.Textbook.pr Env.law aside W
  rw [← avg_ind, avg_bind']
  refine congrArg _ (congrArg _ (funext fun u => ?_))
  rw [avg_map, Law.map_eq, lawWith_bind, avg_bind']
  exact congrArg _ (funext fun r => avg_pure ..)
end MoulinHelped.Adaptive.OnBytes.Superposed.Rare
