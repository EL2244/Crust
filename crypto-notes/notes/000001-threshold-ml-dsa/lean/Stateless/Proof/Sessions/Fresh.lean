import Common.Tools.Law
/-! # Draws at keys that no earlier step read

A host may draw its randomness as the run goes, or read it from one uniform table that is drawn before the run. The two
give one law when each step reads the table only at keys that no earlier step read, and marks them as read: then the
values that a step reads are uniform and independent of everything before it, as fresh draws are. -/
noncomputable section
namespace Stateless
open Classical Function Common
open scoped ENNReal

section Fresh
variable {Q α σ K : Type} {R : Q → Type} {V : K → Type}

/-- Two tables that agree off the keys that the state has read give one run, if each step reads only keys that are not
yet read and marks them as read. -/
theorem lawWith_agree_off (used : σ → Set K) (new : (x : Q) → σ → Set K)
    (he : ((k : K) → V k) → (x : Q) → σ → PMF (R x × σ))
    (disj : ∀ x s, Disjoint (new x s) (used s))
    (reads : ∀ x s f f', (∀ k ∈ new x s, f k = f' k) → he f x s = he f' x s)
    (grows : ∀ x s f, ∀ r ∈ (he f x s).support, used s ∪ new x s ⊆ used r.2)
    (p : Prog Q R α) (s : σ) (f f' : (k : K) → V k) (h : ∀ k ∉ used s, f k = f' k) :
    lawWith (he f) p s = lawWith (he f') p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s h)
  | ask x k ih =>
    show (he f x s).bind _ = (he f' x s).bind _
    have e : he f x s = he f' x s := reads x s f f' fun k hk => h k (Set.disjoint_left.1 (disj x s) hk)
    rw [← e]
    refine bind_congr_support _ fun r hr => ih r.1 r.2 fun k hk => h k fun hu => hk ?_
    exact grows x s f r hr (Or.inl hu)

/-- The table that takes `a` on the keys of `N` and `b` elsewhere. -/
def mixOn (N : Set K) (a b : (k : K) → V k) : (k : K) → V k := fun k => if k ∈ N then a k else b k

theorem mixOn_mixOn_left (N : Set K) (a b : (k : K) → V k) : mixOn N (mixOn N a b) (mixOn N b a) = a := by
  funext k; by_cases hk : k ∈ N <;> simp [mixOn, hk]

/-- Exchanging two tables on the keys of `N`, an involution of pairs of tables. -/
def swapOn (N : Set K) : ((k : K) → V k) × ((k : K) → V k) ≃ ((k : K) → V k) × ((k : K) → V k) where
  toFun u := (mixOn N u.1 u.2, mixOn N u.2 u.1)
  invFun u := (mixOn N u.1 u.2, mixOn N u.2 u.1)
  left_inv u := Prod.ext (mixOn_mixOn_left N u.1 u.2) (mixOn_mixOn_left N u.2 u.1)
  right_inv u := Prod.ext (mixOn_mixOn_left N u.1 u.2) (mixOn_mixOn_left N u.2 u.1)

theorem swapOn_apply (N : Set K) (u : ((k : K) → V k) × ((k : K) → V k)) :
    swapOn N u = (mixOn N u.1 u.2, mixOn N u.2 u.1) := rfl

variable [Fintype K] [DecidableEq K] [∀ k, Fintype (V k)] [∀ k, Nonempty (V k)]

/-- **Draws at fresh keys.** Let each step of the host `he f` read the table `f` only at the keys `new x s`, which the state
`s` has not read, and mark them as read. Let the host `hl` draw those values at the step instead: its step is the step of
`he f` for a uniform table `f`. Then a run under `hl` has the law of a run under `he f` for one uniform table drawn
before the run. -/
theorem lawWith_fresh (used : σ → Set K) (new : (x : Q) → σ → Set K)
    (he : ((k : K) → V k) → (x : Q) → σ → PMF (R x × σ)) (hl : (x : Q) → σ → PMF (R x × σ))
    (disj : ∀ x s, Disjoint (new x s) (used s))
    (reads : ∀ x s f f', (∀ k ∈ new x s, f k = f' k) → he f x s = he f' x s)
    (grows : ∀ x s f, ∀ r ∈ (he f x s).support, used s ∪ new x s ⊆ used r.2)
    (lazy : ∀ x s, hl x s = (unif ((k : K) → V k)).bind fun f => he f x s)
    (p : Prog Q R α) (s : σ) :
    (unif ((k : K) → V k)).bind (fun f => lawWith (he f) p s) = lawWith hl p s := by
  induction p generalizing s with
  | ret a => exact PMF.bind_const _ _
  | draw l k ih =>
    show (unif _).bind (fun f => l.bind fun b => lawWith (he f) (k b) s) = l.bind fun b => lawWith hl (k b) s
    rw [PMF.bind_comm]; exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih =>
    show (unif _).bind (fun f => (he f x s).bind fun r => lawWith (he f) (k r.1) r.2) =
      (hl x s).bind fun r => lawWith hl (k r.1) r.2
    -- the run after the step, under the table `h`
    let L : ((k : K) → V k) → R x × σ → PMF (α × σ) := fun h r => lawWith (he h) (k r.1) r.2
    -- exchanging the tables off the keys that the step reads changes nothing
    have hmix : ∀ f f', ((he f x s).bind fun r => L f r) =
        (he (mixOn (new x s) f f') x s).bind fun r => L (mixOn (new x s) f' f) r := fun f f' => by
      rw [reads x s (mixOn (new x s) f f') f fun j hj => by simp [mixOn, hj]]
      refine bind_congr_support _ fun r hr => ?_
      refine lawWith_agree_off used new he disj reads grows (k r.1) r.2 f (mixOn (new x s) f' f) fun j hj => ?_
      have hn : j ∉ new x s := fun hn => hj (grows x s f r hr (Or.inr hn))
      simp [mixOn, hn]
    refine ext_mean fun φ => ?_
    rw [mean_bind, mean_bind]
    calc mean (unif _) (fun f => mean ((he f x s).bind fun r => L f r) φ)
        = mean (unif _) (fun f => mean (unif _) fun f' =>
            mean ((he (mixOn (new x s) f f') x s).bind fun r => L (mixOn (new x s) f' f) r) φ) := by
          refine congrArg _ (funext fun f => ?_)
          rw [← mean_const (unif ((k : K) → V k)) (mean ((he f x s).bind fun r => L f r) φ)]
          exact congrArg _ (funext fun f' => by rw [hmix f f'])
      _ = mean (unif (((k : K) → V k) × ((k : K) → V k))) (fun u =>
            mean ((he (swapOn (new x s) u).1 x s).bind fun r => L (swapOn (new x s) u).2 r) φ) := by
          rw [mean_unif_prod]; simp only [swapOn_apply]
      _ = mean (unif (((k : K) → V k) × ((k : K) → V k))) (fun u =>
            mean ((he u.1 x s).bind fun r => L u.2 r) φ) :=
          mean_unif_equiv (swapOn (new x s)) (fun u => mean ((he u.1 x s).bind fun r => L u.2 r) φ)
      _ = mean (unif _) (fun g => mean (he g x s) fun r => mean (lawWith hl (k r.1) r.2) φ) := by
          rw [mean_unif_prod]
          refine congrArg _ (funext fun g => ?_)
          simp only [mean_bind]
          rw [mean_comm]
          refine congrArg _ (funext fun r => ?_)
          rw [← ih r.1 r.2, mean_bind]
      _ = mean (hl x s) (fun r => mean (lawWith hl (k r.1) r.2) φ) := by
          rw [lazy x s, mean_bind]
end Fresh
end Stateless
