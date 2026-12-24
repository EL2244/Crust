import Seed.Proof.Tree
import Common.Laws
/-! # Two more lemmas on adversaries as trees: a coupling up to a first event, and hosts that call an oracle -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω Ω' Q α β St C K : Type} {R : Q → Type}

/-- Two games give the same answers while a path is live. When it stops being live, the event bad holds for good or the
event hit never will. -/
theorem val_couple (rep rep' : List Q → (x : Q) → R x) (hit bad live : List Q → Prop)
    (hend : ∀ xs, live xs → hit xs → bad xs)
    (hstep : ∀ xs x, live xs → (live (x :: xs) ∧ rep xs x = rep' xs x) ∨ (∀ zs, x :: xs <:+ zs → bad zs) ∨
      ∀ zs, x :: xs <:+ zs → ¬ hit zs) (p : Prog Q R α) (xs : List Q) (h : live xs) :
    val rep (fun _ zs => if hit zs then 1 else 0) p xs ≤ val rep' (fun _ zs => if bad zs then 1 else 0) p xs := by
  have tail : ∀ (r : List Q → (x : Q) → R x) (E : List Q → Prop) (c : ℝ≥0∞) (q : Prog Q R α) (ys : List Q),
      (∀ zs, ys <:+ zs → (if E zs then (1 : ℝ≥0∞) else 0) = c) → val r (fun _ zs => if E zs then 1 else 0) q ys = c := by
    intro r E c q
    induction q with
    | ret a => exact fun ys h => h ys List.suffix_rfl
    | draw d k ih => intro ys h; simp only [val, ih _ ys h, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    | ask x k ih => exact fun ys h => ih _ _ fun zs hz => h zs ((List.suffix_cons x ys).trans hz)
  induction p generalizing xs with
  | ret a =>
    simp only [val]
    by_cases hh : hit xs
    · simp [hh, hend xs h hh]
    · simp [hh]
  | draw d k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b xs h
  | ask x k ih =>
    simp only [val]
    rcases hstep xs x h with ⟨h1, h2⟩ | h1 | h1
    · rw [h2]; exact ih _ _ h1
    · rw [tail rep' bad 1 _ _ fun zs hz => if_pos (h1 zs hz)]
      exact (val_mono _ (g' := fun _ _ => 1) (fun a ys => by split_ifs <;> simp) _ _).trans_eq (val_const _ _ _ _)
    · rw [tail rep hit 0 _ _ fun zs hz => if_neg (h1 zs hz)]
      exact zero_le

/-- A bound draw by draw along a bijection of the draws bounds the chances. -/
theorem prob_le_of_equiv [Fintype Ω] [Nonempty Ω] [Fintype Ω'] [Nonempty Ω'] (e : Ω ≃ Ω') (rep : Rep Ω Q R)
    (rep' : Rep Ω' Q R) (𝒜 : Prog Q R α) (E : Ω → List Q → Prop) (E' : Ω' → List Q → Prop)
    (h : ∀ ω, val (rep ω) (fun _ zs => if E ω zs then 1 else 0) 𝒜 [] ≤
      val (rep' (e ω)) (fun _ zs => if E' (e ω) zs then 1 else 0) 𝒜 []) :
    prob rep 𝒜 (fun _ ω xs => E ω xs) ≤ prob rep' 𝒜 fun _ ω xs => E' ω xs := by
  unfold prob
  rw [Fintype.card_congr e, ← Fintype.sum_equiv e _ (fun ω' => val (rep' ω')
    (fun _ zs => if E' ω' zs then 1 else 0) 𝒜 []) fun _ => rfl]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun ω _ => h ω) _

theorem prob_exists_le [Fintype Ω] [Nonempty Ω] {I : Type} (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (s : Finset I)
    (E : I → α → Ω → List Q → Prop) :
    prob rep 𝒜 (fun a ω xs => ∃ i ∈ s, E i a ω xs) ≤ ∑ i ∈ s, prob rep 𝒜 (E i) := by
  induction s using Finset.induction_on with
  | empty =>
    unfold prob
    simp [val_const]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (prob_mono rep 𝒜 (E' := fun a ω xs => E i a ω xs ∨ ∃ i ∈ s, E i a ω xs) fun a ω xs h => ?_).trans
      ((prob_or_le rep 𝒜 _ _).trans (add_le_add le_rfl ih))
    obtain ⟨j, hj, h⟩ := h
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact .inl h
    · exact .inr ⟨j, hj, h⟩

/-- An event on the draws alone. -/
theorem prob_draws [Fintype Ω] [Nonempty Ω] (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E : Ω → Prop) :
    prob rep 𝒜 (fun _ ω _ => E ω) = (#{ω | E ω} : ℝ≥0∞) / Fintype.card Ω := by
  unfold prob
  simp only [val_const, Finset.sum_boole]

/-! ## Hosts that call an oracle and draw nothing -/
/-- The oracle O as a host. -/
abbrev host (O : C → K) : (x : C) → Unit → PMF (K × Unit) := fun x _ => .pure (O x, ())
/-- With its calls answered by O the program returns b. -/
def Gives (O : C → K) (q : Prog C (fun _ => K) β) (b : β) : Prop := lawWith (host O) q () = .pure (b, ())

theorem lawWith_bind {σ : Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    lawWith h (p.bind f) s = (lawWith h p s).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => simp [Prog.bind, lawWith]
  | draw d k ih => simp only [Prog.bind, lawWith, ih, PMF.bind_bind]
  | ask x k ih => simp only [Prog.bind, lawWith, ih, PMF.bind_bind]

variable {O : C → K}
theorem Gives.pure (b : β) : Gives O (pure b) b := rfl
theorem Gives.call (c : C) : Gives O (call c) (O c) := by simp [Gives, Common.call, lawWith]
theorem Gives.bind {q : Prog C (fun _ => K) α} {f : α → Prog C (fun _ => K) β} {a : α} {b : β} (h : Gives O q a)
    (h' : Gives O (f a) b) : Gives O (q >>= f) b := by
  show lawWith _ (q.bind f) () = _
  rw [lawWith_bind, h, PMF.pure_bind]; exact h'
theorem Gives.map {q : Prog C (fun _ => K) α} {a : α} (f : α → β) (h : Gives O q a) : Gives O (f <$> q) (f a) :=
  Gives.bind (f := fun a => Pure.pure (f a)) h (.pure _)
theorem Gives.mapM (f : α → Prog C (fun _ => K) β) (g : α → β) (h : ∀ a, Gives O (f a) (g a)) (l : List α) :
    Gives O (l.mapM f) (l.map g) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind (ih.bind (.pure _))

/-- A program served by such a host is a tree against the host's answers. -/
theorem law_served (h : (x : Q) → St → Prog C (fun _ => K) (R x × St)) (h' : (x : Q) → St → R x × St)
    (hh : ∀ x s, Gives O (h x s) (h' x s)) (init : St) (E : St → Prop) (p : Prog Q R α) (xs : List Q) :
    ((lawWith (host O) (p.serve h (xs.foldr (fun x s => (h' x s).2) init)) ()).map fun r => E r.1.2) True =
      val (fun xs x => (h' x (xs.foldr (fun x s => (h' x s).2) init)).1)
        (fun _ ys => if E (ys.foldr (fun x s => (h' x s).2) init) then 1 else 0) p xs := by
  induction p generalizing xs with
  | ret a =>
    simp only [Prog.serve, lawWith, val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E (xs.foldr (fun x s => (h' x s).2) init) <;> simp [hE]
  | draw q k ih => simp only [Prog.serve, lawWith, val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    simp only [Prog.serve, val]
    rw [lawWith_bind, hh, PMF.pure_bind]
    exact ih _ (x :: xs)

/-- A reduction that draws once, serves the adversary by such a host and reads a flag of the last state. -/
theorem odds_served {D Rd : Type} [Fintype D] [Nonempty D] [Fintype Rd] [Nonempty Rd] (O : D → C → K)
    (h : D → Rd → (x : Q) → St → Prog C (fun _ => K) (R x × St)) (h' : D × Rd → (x : Q) → St → R x × St)
    (hh : ∀ d r x s, Gives (O d) (h d r x s) (h' (d, r) x s)) (init : St) (f : St → Bool) (𝒜 : Prog Q R α) :
    odds O (fun d => sample (unif Rd) >>= fun r => 𝒜.serve (h d r) init >>= fun o => pure (f o.2)) (fun b _ => b) =
      (prob (fun z xs x => (h' z x (xs.foldr (fun x s => (h' z x s).2) init)).1) 𝒜
        fun _ z xs => f (xs.foldr (fun x s => (h' z x s).2) init) = true).toReal := by
  unfold odds prob
  congr 1
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [PMF.uniformOfFintype_apply, mul_comm, ← mul_assoc, mul_right_comm]
  congr 1
  show ((lawWith (host (O d)) (.draw (unif Rd) fun r => (𝒜.serve (h d r) init).bind fun o => .ret (f o.2)) ()).map
    fun r => r.1 = true) True = _
  simp only [lawWith, PMF.map_bind, PMF.bind_apply, tsum_fintype, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [PMF.uniformOfFintype_apply, mul_comm]
  congr 1
  rw [← law_served (h d r) (h' (d, r)) (hh d r) init (fun s => f s = true) 𝒜 [], lawWith_bind]
  simp only [lawWith, PMF.map_bind, PMF.pure_map]
  rfl

/-- Equal answers and equal events give equal values. -/
theorem val_stop (rep rep' : List Q → (x : Q) → R x) (g g' : List Q → Prop) (h : ∀ xs x, rep xs x = rep' xs x)
    (hg : ∀ xs, g xs ↔ g' xs) (p : Prog Q R α) :
    val rep (fun _ zs => if g zs then 1 else 0) p [] = val rep' (fun _ zs => if g' zs then 1 else 0) p [] := by
  rw [show rep = rep' from funext fun xs => funext (h xs), show g = g' from funext fun xs => propext (hg xs)]
end Seed.Tree
