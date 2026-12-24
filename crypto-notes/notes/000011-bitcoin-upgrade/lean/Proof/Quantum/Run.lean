import Sylvanite.Spec.Lemmas.Math.Quantum.Den
/-! Runs of a quantum program in a deterministic world, as sums over branches of unnormalised vectors. -/
open ENNReal Matrix Sylvanite Sylvanite.Quantum
namespace Upgrade.Run
variable {Q Y σ α : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q}

/-- The oracle that answers superposition queries in each state, and the answers to classical calls. -/
structure World (R : Q → Type) (RY : Y → Type) (σ : Type) where
  O : σ → ∀ q, R q
  g : ∀ y, σ → RY y × σ

/-- The mean of `f` at the input that a query reads. -/
noncomputable def mass (q : Query R M) (f : Q → ℝ≥0∞) (ψ : Vec M.W) : ℝ≥0∞ :=
  ∑ w, (q.at' w).elim 0 f * ‖ψ w‖ₑ ^ 2

/-- The mean total charge: `fd` at the end, `fq` at each superposition query and `fc` at each classical call. -/
noncomputable def tot (X : World R RY σ) (fd : α → σ → ℝ≥0∞) (fq : σ → Q → ℝ≥0∞) (fc : σ → Y → ℝ≥0∞) :
    Prog R M Y RY α → σ → Vec M.W → ℝ≥0∞
  | .pure a, s, ψ => fd a s * nsq ψ
  | .sample p k, s, ψ => Ex p fun b => tot X fd fq fc (k b) s ψ
  | .query (.inl (.act I)) k, s, ψ => ∑ i, tot X fd fq fc (k i) s (I.K i *ᵥ ψ)
  | .query (.inl (.query q)) k, s, ψ => mass q (fq s) ψ + tot X fd fq fc (k ()) s (permLin (q.σ (X.O s)) ψ)
  | .query (.inr y) k, s, ψ => fc s y * nsq ψ + tot X fd fq fc (k (X.g y s).1) (X.g y s).2 ψ

/-- The mean of `f` at the end. -/
noncomputable abbrev fin (X : World R RY σ) (f : α → σ → ℝ≥0∞) : Prog R M Y RY α → σ → Vec M.W → ℝ≥0∞ :=
  tot X f 0 0
/-- The mean charge for queries. -/
noncomputable abbrev hits (X : World R RY σ) (fq : σ → Q → ℝ≥0∞) (fc : σ → Y → ℝ≥0∞) :
    Prog R M Y RY α → σ → Vec M.W → ℝ≥0∞ := tot X 0 fq fc

variable {X X' : World R RY σ} {fd fd' : α → σ → ℝ≥0∞} {fq fq' : σ → Q → ℝ≥0∞} {fc fc' : σ → Y → ℝ≥0∞}

theorem nsq_perm (e : Equiv.Perm M.W) (ψ : Vec M.W) : nsq (permLin e ψ) = nsq ψ :=
  Equiv.sum_comp e.symm fun w => ‖ψ w‖ₑ ^ 2

theorem nsq_act (I : Instr M.W) (ψ : Vec M.W) : ∑ i, nsq (I.K i *ᵥ ψ) = nsq ψ := by
  simp only [nsq_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, I.sum_sq]

theorem mass_mono (q : Query R M) {f g : Q → ℝ≥0∞} (h : ∀ x, f x ≤ g x) (ψ) : mass q f ψ ≤ mass q g ψ :=
  Finset.sum_le_sum fun w _ => by
    gcongr; cases q.at' w <;> simp [h]

theorem mass_le (q : Query R M) {f : Q → ℝ≥0∞} {b} (h : ∀ x, f x ≤ b) (ψ) : mass q f ψ ≤ b * nsq ψ := by
  rw [nsq, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => by gcongr; cases q.at' w <;> simp [h]

theorem mass_zero (q : Query R M) (ψ) : mass q 0 ψ = 0 :=
  le_antisymm ((mass_le q (b := 0) (fun _ => le_rfl) ψ).trans (by simp)) zero_le

theorem tot_mono (I : σ → Prop) (hI : ∀ y s, I s → I (X.g y s).2) (hd : ∀ a s, I s → fd a s ≤ fd' a s)
    (hq : ∀ s x, I s → fq s x ≤ fq' s x) (hc : ∀ s y, I s → fc s y ≤ fc' s y) (A : Prog R M Y RY α) {s} (h : I s) (ψ) :
    tot X fd fq fc A s ψ ≤ tot X fd' fq' fc' A s ψ := by
  induction A generalizing s ψ with
  | pure a => exact mul_le_mul_left (hd a s h) _
  | sample p k ih => exact ex_mono p fun b _ => ih b h ψ
  | query x k ih =>
    rcases x with (J | q) | y
    · exact Finset.sum_le_sum fun i _ => ih i h _
    · exact add_le_add (mass_mono q (fun x => hq s x h) ψ) (ih _ h _)
    · exact add_le_add (mul_le_mul_left (hc s y h) _) (ih _ (hI y s h) _)

theorem tot_mono' (hd : ∀ a s, fd a s ≤ fd' a s) (hq : ∀ s x, fq s x ≤ fq' s x) (hc : ∀ s y, fc s y ≤ fc' s y)
    (A : Prog R M Y RY α) (s ψ) : tot X fd fq fc A s ψ ≤ tot X fd' fq' fc' A s ψ :=
  tot_mono (fun _ => True) (by simp) (fun a s _ => hd a s) (fun s x _ => hq s x) (fun s y _ => hc s y) A trivial ψ

theorem tot_tsum {ι : Type} (c : ι → ℝ≥0∞) (fd : ι → α → σ → ℝ≥0∞) (fq : ι → σ → Q → ℝ≥0∞) (fc : ι → σ → Y → ℝ≥0∞)
    (A : Prog R M Y RY α) (s ψ) :
    tot X (fun a s => ∑' i, c i * fd i a s) (fun s x => ∑' i, c i * fq i s x) (fun s y => ∑' i, c i * fc i s y) A s ψ
      = ∑' i, c i * tot X (fd i) (fq i) (fc i) A s ψ := by
  induction A generalizing s ψ with
  | pure a => simp only [tot, ← ENNReal.tsum_mul_right, mul_assoc]
  | sample p k ih =>
    simp only [tot, ih, Ex, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]; simp only [mul_left_comm]
  | query x k ih =>
    rcases x with (J | q) | y
    · simp only [tot, ih, Finset.mul_sum]
      exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    · simp only [tot, ih, mul_add, ENNReal.tsum_add, mass, Finset.mul_sum]
      congr 1
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine Finset.sum_congr rfl fun w _ => ?_
      cases q.at' w <;> simp [← ENNReal.tsum_mul_right, mul_assoc]
    · simp only [tot, ih, mul_add, ENNReal.tsum_add, ← ENNReal.tsum_mul_right, mul_assoc]

theorem tot_sum {ι : Type} [Fintype ι] (fd : ι → α → σ → ℝ≥0∞) (fq : ι → σ → Q → ℝ≥0∞) (fc : ι → σ → Y → ℝ≥0∞)
    (A : Prog R M Y RY α) (s ψ) :
    tot X (fun a s => ∑ i, fd i a s) (fun s x => ∑ i, fq i s x) (fun s y => ∑ i, fc i s y) A s ψ
      = ∑ i, tot X (fd i) (fq i) (fc i) A s ψ := by
  simpa [tsum_fintype] using tot_tsum (X := X) (fun _ => 1) fd fq fc A s ψ

theorem tot_add (A : Prog R M Y RY α) (s ψ) :
    tot X (fun a s => fd a s + fd' a s) (fun s x => fq s x + fq' s x) (fun s y => fc s y + fc' s y) A s ψ
      = tot X fd fq fc A s ψ + tot X fd' fq' fc' A s ψ := by
  simpa using tot_sum (X := X) (fun b : Bool => if b then fd else fd') (fun b : Bool => if b then fq else fq')
    (fun b : Bool => if b then fc else fc') A s ψ

theorem tot_mul (c : ℝ≥0∞) (A : Prog R M Y RY α) (s ψ) :
    tot X (fun a s => c * fd a s) (fun s x => c * fq s x) (fun s y => c * fc s y) A s ψ
      = c * tot X fd fq fc A s ψ := by
  simpa using tot_tsum (X := X) (fun _ : Unit => c) (fun _ => fd) (fun _ => fq) (fun _ => fc) A s ψ

theorem tot_ex {ι : Type} (p : PMF ι) (fd : ι → α → σ → ℝ≥0∞) (fq : ι → σ → Q → ℝ≥0∞) (fc : ι → σ → Y → ℝ≥0∞)
    (A : Prog R M Y RY α) (s ψ) :
    tot X (fun a s => Ex p fun i => fd i a s) (fun s x => Ex p fun i => fq i s x) (fun s y => Ex p fun i => fc i s y) A s ψ
      = Ex p fun i => tot X (fd i) (fq i) (fc i) A s ψ := tot_tsum p fd fq fc A s ψ

theorem fin_mul (c : ℝ≥0∞) (A : Prog R M Y RY α) (s ψ) : fin X (fun a s => c * fd a s) A s ψ = c * fin X fd A s ψ := by
  rw [← tot_mul]; simp only [Pi.zero_apply, mul_zero]; rfl

theorem fin_sum {ι : Type} [Fintype ι] (fd : ι → α → σ → ℝ≥0∞) (A : Prog R M Y RY α) (s ψ) :
    fin X (fun a s => ∑ i, fd i a s) A s ψ = ∑ i, fin X (fd i) A s ψ := by
  rw [← tot_sum]; simp only [Pi.zero_apply, Finset.sum_const_zero]; rfl

/-- A budget of `a` at the end and `b` for each query. -/
theorem tot_le {w : Y → ℕ} {a b : ℝ≥0∞} (hd : ∀ x s, fd x s ≤ a) (hq : ∀ s x, fq s x ≤ b)
    (hc : ∀ s y, fc s y ≤ w y * b) {A : Prog R M Y RY α} {n : ℕ} (h : A.Cost (weight 1 w) n) (s ψ) :
    tot X fd fq fc A s ψ ≤ (a + n * b) * nsq ψ := by
  induction h generalizing s ψ with
  | pure x n => exact mul_le_mul_left ((hd x s).trans le_self_add) _
  | sample p k n _ ih => exact ex_le_of_le p fun x _ => ih x s ψ
  | query x k n _ ih =>
    rcases x with (J | q) | y
    · refine (Finset.sum_le_sum fun i _ => ih i s _).trans ?_
      simp [← Finset.mul_sum, nsq_act, weight]
    · refine (add_le_add (mass_le q (hq s) ψ) (ih _ s _)).trans_eq ?_
      simp only [nsq_perm, weight]; push_cast; ring
    · refine (add_le_add (mul_le_mul_left (hc s y) _) (ih _ _ _)).trans_eq ?_
      simp only [weight]; push_cast; ring

theorem fin_le {a : ℝ≥0∞} (hd : ∀ x s, fd x s ≤ a) (A : Prog R M Y RY α) (s ψ) : fin X fd A s ψ ≤ a * nsq ψ := by
  induction A generalizing s ψ with
  | pure x => exact mul_le_mul_left (hd x s) _
  | sample p k ih => exact ex_le_of_le p fun x _ => ih x s ψ
  | query x k ih =>
    rcases x with (J | q) | y
    · refine (Finset.sum_le_sum fun i _ => ih i s _).trans ?_
      simp [← Finset.mul_sum, nsq_act]
    · simpa only [tot, Pi.zero_apply, mass_zero, zero_add, nsq_perm] using ih () s (permLin (q.σ (X.O s)) ψ)
    · simpa only [tot, Pi.zero_apply, zero_mul, zero_add] using ih _ _ ψ

theorem fin_zero (A : Prog R M Y RY α) (s ψ) : fin X 0 A s ψ = 0 :=
  le_antisymm ((fin_le (a := 0) (by simp) ..).trans (by simp)) zero_le

/-- Worlds that differ only on the way to states where nothing more is charged. -/
theorem tot_congr (I dead : σ → Prop) (hI : ∀ y s, I s → I (X.g y s).2)
    (hX : ∀ y s, dead s → dead (X.g y s).2) (hX' : ∀ y s, dead s → dead (X'.g y s).2)
    (hd : ∀ a s, dead s → fd a s = 0) (hq : ∀ s x, dead s → fq s x = 0) (hc : ∀ s y, dead s → fc s y = 0)
    (hO : ∀ s, I s → ¬ dead s → X.O s = X'.O s)
    (hg : ∀ y s, I s → ¬ dead s → X.g y s = X'.g y s ∨ dead (X.g y s).2 ∧ dead (X'.g y s).2)
    (A : Prog R M Y RY α) {s} (h : I s) (ψ) : tot X fd fq fc A s ψ = tot X' fd fq fc A s ψ := by
  have z : ∀ Z : World R RY σ, (∀ y s, dead s → dead (Z.g y s).2) → ∀ (B : Prog R M Y RY α) s, dead s → ∀ φ,
      tot Z fd fq fc B s φ = 0 := fun Z hZ B s hs φ => le_antisymm
    ((tot_mono dead hZ (fd' := 0) (fq' := 0) (fc' := 0) (fun a s h => (hd a s h).le) (fun a s h => (hq a s h).le)
      (fun a s h => (hc a s h).le) B hs φ).trans (fin_zero B s φ).le) zero_le
  induction A generalizing s ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr p fun b _ => ih b h ψ
  | query x k ih =>
    by_cases e : dead s
    · rw [z X hX _ _ e, z X' hX' _ _ e]
    rcases x with (J | q) | y
    · exact Finset.sum_congr rfl fun i _ => ih i h _
    · simp only [tot, ih _ h, hO s h e]
    · rcases hg y s h e with k' | k'
      · simp only [tot, ih _ (hI y s h)]; rw [k']
      · simp only [tot]; rw [z X hX _ _ k'.1, z X' hX' _ _ k'.2]

section
variable [DecidableEq Q] [∀ q, Nonempty (R q)] (hash : ∀ q, Comp Y RY (R q))

theorem readAll_run (h : ∀ x s, (hash x).run (fun y s => PMF.pure (X.g y s)) s = PMF.pure (X.O s x, s)) (l : List Q) (s) :
    ∃ H, (readAll hash l).run (fun y s => PMF.pure (X.g y s)) s = PMF.pure (H, s) ∧ ∀ x ∈ l, H x = X.O s x := by
  induction l with
  | nil => exact ⟨_, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨H, e, k⟩ := ih
    refine ⟨Function.update H x (X.O s x), by simp [readAll, h, e], fun y hy => ?_⟩
    by_cases c : y = x
    · subst c; simp
    · simp [c, k y ((List.mem_cons.1 hy).resolve_left c)]

/-- The law of the output and the state of the game, from note 000005's semantics. -/
theorem ex_den_eq (h : ∀ x s, (hash x).run (fun y s => PMF.pure (X.g y s)) s = PMF.pure (X.O s x, s))
    (A : Prog R M Y RY α) (s : σ) :
    Ex ((den hash A).run (fun y s => PMF.pure (X.g y s)) s) (fun o => fd o.1 o.2) = fin X fd A s M.init.1 := by
  rw [ex_den]
  generalize M.init.1 = ψ
  induction A generalizing s ψ with
  | pure a => rfl
  | sample p k ih => exact ex_congr p fun b _ => ih b s ψ
  | query x k ih =>
    rw [wp_sim_query]
    rcases x with (J | q) | y
    · simp only [kstep, wp_map, Instr.kraus, wp_query, ih, tot]; rfl
    · obtain ⟨H, e, hH⟩ := readAll_run hash h M.D.toList s
      have : q.σ H = q.σ (X.O s) := Equiv.ext fun w =>
        q.reads _ _ w fun x hx => hH x (Finset.mem_toList.2 (q.dom w x hx))
      simp only [kstep, wp_sample, e, ex_pure, wp_map, wp_apply, ih, tot, this, Pi.zero_apply, mass_zero, zero_add]
    · simp only [kstep, wp_coin, ex_pure, ih, tot, Pi.zero_apply, zero_mul, zero_add]
end
end Upgrade.Run
