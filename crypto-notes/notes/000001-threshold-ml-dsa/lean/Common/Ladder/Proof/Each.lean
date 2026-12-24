import Common.Ladder.Proof.Convolve
/-! # Independent draws -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q α β γ : Type} {R : Q → Type} {n : ℕ}

theorem each_succ' (p : Fin (n + 1) → PMF β) :
    each (n + 1) p = (p 0).bind fun a => (each n fun i => p i.succ).map (Fin.cons a) := rfl
theorem each_apply' (p : Fin n → PMF β) (v : Fin n → β) : each n p v = ∏ i, p i (v i) := by
  induction n with
  | zero =>
    have : v = Fin.elim0 := funext fun i => i.elim0
    subst this; simp [each, pmf_pure]
  | succ n ih =>
    rw [each_succ', PMF.bind_apply, tsum_eq_single (v 0), Fin.prod_univ_succ, PMF.map_apply,
      tsum_eq_single (Fin.tail v), if_pos (Fin.cons_self_tail v).symm, ih]
    · rfl
    · intro w hw; rw [if_neg]; intro e; apply hw; rw [e]; rfl
    · intro a ha; rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
      intro w; rw [if_neg]; intro e; apply ha; rw [e]; rfl
theorem each_support {p : Fin n → PMF β} {v : Fin n → β} (hv : v ∈ (each n p).support) (i : Fin n) : v i ∈ (p i).support := by
  rw [PMF.mem_support_iff, each_apply'] at hv
  exact fun e => hv (prod_eq_zero (mem_univ i) e)
/-- One coordinate may be drawn apart from the others. -/
theorem each_update (p : Fin n → PMF β) (g : Fin n) (κ : PMF β) :
    each n (update p g κ) = κ.bind fun x => (each n p).map (update · g x) := by
  induction n with
  | zero => exact g.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) g
    · rw [each_succ', update_self]
      refine congrArg _ (funext fun x => ?_)
      rw [each_succ', PMF.map_bind]
      simp only [PMF.map_comp]
      have : ∀ a : β, (fun v : Fin (n + 1) → β => update v 0 x) ∘ Fin.cons (α := fun _ => β) a =
          Fin.cons (α := fun _ => β) x := fun a => by
        funext v; exact Fin.update_cons_zero (α := fun _ => β) a v x
      simp only [this, PMF.bind_const]
      simp only [update_of_ne (Fin.succ_ne_zero _)]
    · rw [each_succ', update_of_ne (Fin.succ_ne_zero j).symm]
      have : (fun i => update p j.succ κ i.succ) = update (fun i => p i.succ) j κ := by
        funext i; by_cases h : i = j
        · subst h; simp
        · rw [update_of_ne h, update_of_ne (by simpa using h)]
      rw [this, ih]
      simp only [each_succ', PMF.map_bind, PMF.map_comp]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun x => congrArg _ (funext fun a => ?_))
      congr 1; funext v; exact (Fin.cons_update _ _ _ _)
theorem each_update_pure (p : Fin n → PMF β) (g : Fin n) (x : β) :
    each n (update p g (pure x)) = (each n p).map (update · g x) := by
  rw [each_update, pmf_pure, PMF.pure_bind]
theorem each_resample (p : Fin n → PMF β) (g : Fin n) : each n p = (p g).bind fun x => (each n p).map (update · g x) := by
  rw [← each_update, update_eq_self]
/-- Drawing a coordinate first and then fixing it is drawing it in its place. -/
theorem bind_each_update (p : Fin n → PMF β) (g : Fin n) (κ : PMF β) :
    (κ.bind fun x => each n (update p g (pure x))) = each n (update p g κ) := by
  simp only [each_update_pure]; rw [each_update]
theorem each_same {p : Fin n → Prog Q R β} {κ : Fin n → PMF β} (e : ∀ i, Same (p i) (sample (κ i))) :
    Same (each n p) (sample (each n κ)) := by
  induction n with
  | zero => intro σ h s; rw [lawWith_sample]; exact (PMF.pure_map (·, s) _).symm
  | succ n ih =>
    intro σ h s
    show lawWith h (p 0 >>= fun a => each n (fun i => p i.succ) >>= fun v => pure (Fin.cons (α := fun _ => β) a v)) s = _
    rw [(Same.bind (e 0) fun a => Same.left (ih fun i => e i.succ) _) σ h s, lawWith_sample_bind, lawWith_sample, each_succ',
      PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [lawWith_sample_bind, PMF.map_comp]; rfl
theorem unif_fst [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.fst = unif α := by
  rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]
  have : ∀ a : α, (unif β).map (Prod.fst ∘ fun b => (a, b)) = PMF.pure a := fun a => PMF.map_const _ _
  simp only [this, PMF.bind_pure]
theorem unif_snd [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] : (unif (α × β)).map Prod.snd = unif β := by
  rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]
  have : ∀ a : α, (unif β).map (Prod.snd ∘ fun b => (a, b)) = unif β := fun a => PMF.map_id _
  simp only [this, PMF.bind_const]
theorem unif_add_left [Fintype α] [AddGroup α] (t : α) : (unif α).map (t + ·) = unif α := unif_map_equiv (Equiv.addLeft t)
end Common.Ladder
