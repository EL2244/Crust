import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Box.RenyiEach
import Rime.Estimates.Proof.Rest
open Common.Hop Rime.Constants
noncomputable section
namespace Rime.Estimates.Rest.Core.Late
open Classical Function Shared.Games Common
open scoped ENNReal
variable {Q α β γ σ τ M : Type} {R : Q → Type} {n h : ℕ}
theorem val_two {l : (x : Q) → σ → PMF (R x × σ)} {r : (x : Q) → τ → PMF (R x × τ)} {f : α → σ → ℝ≥0∞} {f' : α → τ → ℝ≥0∞}
    (K : M → PMF σ) (K' : M → PMF τ) (Inv : M → Prop) (last : ∀ a m, Inv m → mean (K m) (f a) ≤ mean (K' m) (f' a))
    (step : ∀ x m (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Inv m →
      (∀ y m', Inv m' → mean (K m') (fun s => F (y, s)) ≤ mean (K' m') fun t => F' (y, t)) →
      mean (K m) (fun s => mean (l x s) F) ≤ mean (K' m) fun t => mean (r x t) F') (p : Prog Q R α) :
    ∀ m, Inv m → mean (K m) (val l f p) ≤ mean (K' m) (val r f' p) := by
  induction p with
  | ret a => intro m e; simpa only [funext (val_ret l f a), funext (val_ret r f' a)] using last a m e
  | draw q k ih =>
    intro m e
    simp only [funext (val_draw l f q k), funext (val_draw r f' q k), avg_eq_mean]
    rw [mean_comm, mean_comm (K' m)]; exact mean_mono _ fun b _ => ih b m e
  | ask x k ih =>
    intro m e
    simp only [funext (val_ask l f x k), funext (val_ask r f' x k), avg_eq_mean]
    exact step x m _ _ e fun y m' e' => ih y m' e'
def prodL : List (PMF α) → PMF (List α)
  | [] => PMF.pure []
  | p :: l => p.bind fun a => (prodL l).map (a :: ·)
theorem mean_cons (p : PMF α) (l) (G : List α → ℝ≥0∞) : mean (prodL (p :: l)) G = mean p fun a => mean (prodL l) fun v => G (a :: v) := by
  simp [prodL]
theorem prodL_append (l : List (PMF α)) (p : PMF α) (G : List α → ℝ≥0∞) :
    mean (prodL (l ++ [p])) G = mean (prodL l) fun v => mean p fun b => G (v ++ [b]) := by
  induction l generalizing G with
  | nil => simp [prodL]
  | cons q l ih => simp only [List.cons_append, mean_cons, ih]
theorem prodL_set (l : List (PMF α)) (m : ℕ) (hm : m < l.length) (p : PMF α) (G : List α → ℝ≥0∞) :
    mean (prodL (l.set m p)) G = mean p fun b => mean (prodL l) fun v => G (v.set m b) := by
  induction l generalizing G m with
  | nil => cases hm
  | cons q l ih =>
    rcases m with _ | m
    · simp only [List.set_cons_zero, mean_cons, mean_const]
    · simp only [List.set_cons_succ, mean_cons, ih m (by simpa using hm)]; exact mean_comm ..
theorem prodL_support {l : List (PMF α)} {v : List α} (hv : v ∈ (prodL l).support) : List.Forall₂ (fun p a => a ∈ PMF.support p) l v := by
  induction l generalizing v with
  | nil => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hv; exact .nil
  | cons q l ih =>
    simp only [prodL, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hv
    obtain ⟨a, ha, u, hu, rfl⟩ := hv; exact .cons ha (ih hu)
theorem mean_succ (p : Fin (n + 1) → PMF α) (G : (Fin (n + 1) → α) → ℝ≥0∞) :
    mean (each (n + 1) p) G = mean (p 0) fun a => mean (each n fun j => p j.succ) fun w => G (Fin.cons a w) := by
  simp [each_succ]
theorem mean_each_comp (p : Fin n → PMF α) (e : Fin h → Fin n) (he : Injective e) (G : (Fin h → α) → ℝ≥0∞) :
    mean (each n p) (fun v => G fun i => v (e i)) = mean (each h fun i => p (e i)) G := by
  induction h with
  | zero => simp only [Subsingleton.elim _ (Fin.elim0 : Fin 0 → α), mean_const]; exact (mean_pure _ _).symm
  | succ h ih =>
    rw [mean_each_update p (e 0), mean_succ]
    refine mean_congr _ fun a _ => ?_
    rw [← ih (fun i => e i.succ) (he.comp (Fin.succ_injective _))]
    refine mean_congr _ fun v _ => congrArg G (funext fun i => ?_)
    refine Fin.cases (by simp) (fun j => ?_) i
    simp [update_of_ne (he.ne (Fin.succ_ne_zero j))]
theorem mean_each_swap (p : Fin h → Fin n → PMF α) (G : (Fin h → Fin n → α) → ℝ≥0∞) :
    mean (each h fun i => each n (p i)) G = mean (each n fun k => each h (p · k)) fun v => G fun i k => v k i := by
  unfold mean
  rw [← (Equiv.piComm fun (_ : Fin n) (_ : Fin h) => α).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [each_apply, Equiv.piComm_apply, Function.swap]
  rw [Finset.prod_comm]; rfl
theorem mean_each_put (p : Fin n → PMF α) (i : Fin n) (q : PMF α) (G : (Fin n → α) → ℝ≥0∞) :
    mean (each n (update p i q)) G = mean q fun a => mean (each n p) fun v => G (update v i a) := by
  rw [mean_each_update _ i, update_self]
  refine mean_congr _ fun a _ => ?_
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [mean_succ, mean_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.update_cons_zero, mean_const, update_of_ne (Fin.succ_ne_zero _)]
    · rw [update_of_ne (Fin.succ_ne_zero j).symm]
      refine mean_congr _ fun b _ => ?_
      simp only [← Fin.cons_update]
      have : (fun k : Fin n => update p j.succ q k.succ) = update (fun k => p k.succ) j q := by
        funext k; by_cases e : k = j
        · subst e; simp
        · rw [update_of_ne e, update_of_ne ((Fin.succ_injective _).ne e)]
      rw [this]; exact ih _ j (fun w => G (Fin.cons b w))
theorem mean_each_two (p : Fin n → PMF α) (q : Fin n → α → PMF β) (f : Fin n → α → β → γ) (G : (Fin n → γ) → ℝ≥0∞) :
    mean (each n fun m => (p m).bind fun a => (q m a).map (f m a)) G =
    mean (each n p) fun a => mean (each n fun m => q m (a m)) fun b => G fun m => f m (a m) (b m) := by
  simp only [each_bind, each_pmf_map, mean_bind, mean_map]
theorem mean_each_fibre (p : PMF α) (f : α → β) (G : (Fin n → β) → (Fin n → α) → ℝ≥0∞) :
    mean (each n fun _ => p) (fun x => G (fun k => f (x k)) x) =
    mean (each n fun _ => p.map f) fun w => mean (each n fun k => given p (f · = w k)) (G w) := by
  have := congrArg (fun q => mean (each n fun _ => q) fun z => G (fun k => (z k).1) fun k => (z k).2)
    (split_at p f fun w x => PMF.pure (w, x))
  have a := mean_each_two (n := n) (fun _ => p.map f) (fun _ w => given p (f · = w)) (fun _ w a => (w, a))
    fun z => G (fun k => (z k).1) fun k => (z k).2
  have b := congrArg (mean · fun z => G (fun k => (z k).1) fun k => (z k).2) (each_pmf_map (n := n) (fun _ => p) fun _ x => (f x, x))
  simp only [mean_map] at b
  exact b.symm.trans (this.trans a)
theorem mean_flags (p : Fin h → PMF α) (k : Fin h → α → PMF Bool) (G : (Fin h → Bool) → Option (Fin h → α) → ℝ≥0∞) :
    mean (each h p) (fun x => mean (each h fun i => k i (x i)) fun f => G f (if ∀ i, f i then some x else none)) =
    mean (each h fun i => (p i).bind (k i)) fun f => if ∀ i, f i then
      mean (each h fun i => after (p i) (k i) (· = true)) fun x => G f (some x) else G f none := by
  have e (i) : ((p i).bind fun x => (k i x).map (x, ·)) = ((p i).bind (k i)).bind fun f => (after (p i) (k i) (· = f)).map (·, f) := by
    have := split_at ((p i).bind fun x => (k i x).map (x, ·)) Prod.snd fun w z => PMF.pure (z.1, w)
    rw [PMF.bind_pure] at this
    rw [this]; simp only [PMF.map_bind, PMF.map_comp, after]
    congr 1; congr 1; funext x; exact PMF.map_id _
  rw [← mean_each_two p k (fun _ a b => (a, b)) fun z => G (fun i => (z i).2) (if ∀ i, (z i).2 then some fun i => (z i).1 else none)]
  simp only [e]
  rw [mean_each_two]
  refine mean_congr _ fun f _ => ?_
  split_ifs with c
  · rw [show f = fun _ => true from funext c]
  · exact mean_const _ (G f none)
end Rime.Estimates.Rest.Core.Late
