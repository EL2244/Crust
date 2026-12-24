import Quantum.Proof.RangeDeg
import Common.Prog
import Common.Oracle
/-! # The degree of a tree's chance in a fixed table

Each slot of a layer multiplies the vector's entries by a function of J cells, and the chance reads entries twice. Each
classical call adds one cell. -/
noncomputable section
namespace Quantum.Range
open Classical Common Matrix
open scoped ENNReal
variable {Q C α : Type} {R : Q → Type} {V : C → Type} {S : Regs}

/-- A routine with no draw has one value on a fixed table. -/
theorem lawWith_plain {β : Type} [Zero β] {a : Q → Bool} (g : (x : Q) → R x) (f : Prog Q R β) (J : ℕ)
    (hf : Law.Plain a f J) : lawWith (table g) f () = .pure (eval g f, ()) := by
  induction f generalizing J with
  | ret b => rfl
  | draw p k _ => exact hf.elim
  | ask x k ih => simp only [lawWith, table, PMF.pure_bind, eval]; exact ih _ _ (hf.2.2 _)

/-- On a fixed table the form of a tree is the real sum of squared norms. -/
theorem form_eq_real (g : (x : Q) → R x) (E : α → Prop) {F : Finset Q}
    (t : Tree S Q R α) (ψ : S.Basis → ℂ) (hW : t.Within (fun _ => Set.univ) F) :
    0 ≤ t.real g (eval g) E ψ ∧
    t.form (table g) (fun _ f => eval g f) (fun y => if E y.1 then 1 else 0) ψ () = .ofReal (t.real g (eval g) E ψ) := by
  have mass0 (φ : S.Basis → ℂ) : 0 ≤ mass φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  induction t generalizing ψ with
  | ret b => by_cases h : E b <;> simp [Tree.form, Tree.real, h, mass0]
  | draw p k ih =>
    obtain ⟨fin, hk⟩ := hW
    have z (b) (hb : b ∉ fin.toFinset) : p b = 0 := by simpa using hb
    have mem (b) (hb : b ∈ fin.toFinset) : b ∈ p.support := by simpa using hb
    simp only [Tree.form, Tree.real]
    rw [tsum_eq_sum (s := fin.toFinset) fun b hb => by simp [z b hb], tsum_eq_sum (s := fin.toFinset) fun b hb => by simp [z b hb]]
    have nn (b) (hb : b ∈ fin.toFinset) : 0 ≤ (p b).toReal * (k b).real g (eval g) E ψ :=
      mul_nonneg ENNReal.toReal_nonneg (ih b ψ (hk b (mem b hb))).1
    refine ⟨Finset.sum_nonneg nn, ?_⟩
    rw [ENNReal.ofReal_sum_of_nonneg nn]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [(ih b ψ (hk b (mem b hb))).2, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top b)]
  | ask x k ih =>
    refine ⟨(ih (g x) ψ (hW.2 _ trivial)).1, ?_⟩
    simp only [Tree.form, Tree.real, table]
    rw [tsum_eq_single (g x, ()) fun r hr => by simp [PMF.pure_apply, hr]]
    simpa using (ih (g x) ψ (hW.2 _ trivial)).2
  | act m op k ih =>
    simp only [Tree.form, Tree.real]
    refine ⟨Finset.sum_nonneg fun i _ => (ih i _ (hW i)).1, ?_⟩
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => (ih i _ (hW i)).1]
    exact Finset.sum_congr rfl fun i _ => (ih i _ (hW i)).2
  | layer l f k ih => exact ih _ hW.2

/-- The entry of a shifted vector as a sum over the values added to the slots. -/
theorem shift_sum_ind (l : Finset (Fin S.K)) (v : S.X → S.V) (ψ : S.Basis → ℂ) (z : S.Basis) :
    shift l v ψ z = ∑ w : Fin S.K → S.V, (if ∀ i, i ∉ l → w i = 0 then 1 else 0) *
      ((∏ i ∈ l, if v (z.1 i) = w i then (1 : ℂ) else 0) * ψ (z.1, fun i => z.2.1 i - w i, z.2.2)) := by
  rw [Finset.sum_eq_single fun i => if i ∈ l then v (z.1 i) else 0]
  · rw [if_pos fun i hi => if_neg hi, Finset.prod_eq_one fun i hi => by simp [hi], one_mul, one_mul]
    unfold shift
    congr 3
    funext i
    by_cases hi : i ∈ l <;> simp [hi]
  · intro w _ hw
    by_cases h : ∀ i, i ∉ l → w i = 0
    · have : ∃ i ∈ l, v (z.1 i) ≠ w i := by
        by_contra hn
        push Not at hn
        exact hw (funext fun i => by
          by_cases hi : i ∈ l
          · simp [hi, hn i hi]
          · simp [hi, h i hi])
      obtain ⟨i, hi, ne⟩ := this
      rw [Finset.prod_eq_zero hi (if_neg ne)]
      simp
    · simp [h]
  · simp

/-- If the entries of the vector have degree b, the tree's real form has degree 2 b + 2 J q + N. -/
theorem deg_real [∀ x, Finite (R x)] {F : Finset Q} {a : Q → Bool} {J : ℕ} (g : ((c : C) → V c) → (x : Q) → R x)
    (hg : ∀ x ∈ F, ∃ c, ∀ u u', u c = u' c → g u x = g u' x) (E : α → Prop) (t : Tree S Q R α) (q d N b : ℕ)
    (Ψ : ((c : C) → V c) → S.Basis → ℂ) (hW : t.Within (fun _ => Set.univ) F)
    (hC : t.Caps (fun _ => true) (Law.Plain a · J) q d N) (hΨ : ∀ z, Deg b fun u => Ψ u z) :
    Deg (b + b + 2 * J * q + N) fun u => t.real (g u) (eval (g u)) E (Ψ u) := by
  induction t generalizing q d N b Ψ with
  | ret y =>
    by_cases h : E y
    · simp only [Tree.real, h, if_true, mass]
      exact Deg.mono (by omega) (Deg.sum _ fun z _ => (hΨ z).normSq)
    · simp only [Tree.real, h, if_false]
      exact Deg.const _ (0 : ℝ)
  | draw p k ih =>
    obtain ⟨fin, hk⟩ := hW
    have z (y) (hy : y ∉ fin.toFinset) : p y = 0 := by simpa using hy
    have e : (fun u => (Tree.draw p k).real (g u) (eval (g u)) E (Ψ u)) =
        fun u => ∑ y ∈ fin.toFinset, (p y).toReal * (k y).real (g u) (eval (g u)) E (Ψ u) := by
      funext u
      exact tsum_eq_sum fun y hy => by simp [z y hy]
    rw [e]
    refine Deg.sum _ fun y hy => Deg.smul _ ?_
    have m : y ∈ p.support := by simpa using hy
    exact ih y q d N b Ψ (hk y m) (hC y m) hΨ
  | ask x k ih =>
    obtain ⟨hN, hk⟩ := hC
    obtain ⟨c, hc⟩ := hg x hW.1
    have := Fintype.ofFinite (R x)
    have e : (fun u => (Tree.ask x k).real (g u) (eval (g u)) E (Ψ u)) =
        fun u => ∑ r : R x, (if g u x = r then 1 else 0) * (k r).real (g u) (eval (g u)) E (Ψ u) := by
      funext u; simp [Tree.real]
    rw [e]
    simp only [Bool.toNat_true] at hN hk
    refine Deg.sum _ fun r _ => Deg.mono (show 1 + (b + b + 2 * J * q + (N - 1)) ≤ _ by omega) ?_
    exact (Deg.of_cell c (fun u => g u x) hc fun y => if y = r then (1 : ℝ) else 0).mul
      (ih r q d (N - 1) b Ψ (hW.2 r trivial) (hk r) hΨ)
  | act m op k ih =>
    refine Deg.sum (f := fun o u => (k o).real (g u) (eval (g u)) E (op o *ᵥ Ψ u)) _ fun o _ =>
      ih o q d N b (fun u => op o *ᵥ Ψ u) (hW o) (hC.2 o) fun z => ?_
    exact Deg.sum (f := fun z' u => op o z z' * Ψ u z') _ fun z' _ => (hΨ z').smul _
  | layer l f k ih =>
    obtain ⟨hf, hl, _, hk⟩ := hC
    have key := ih (q - l.card) (d - 1) N (J * l.card + b) (fun u => shift l (fun x => eval (g u) (f x)) (Ψ u)) hW.2 hk
      fun z => by
        simp only [shift_sum_ind]
        refine Deg.sum _ fun w _ => Deg.smul _ (Deg.mul ?_ (hΨ _))
        have := Deg.prod l (D := fun _ => J) (f := fun i u => if eval (g u) (f (z.1 i)) = w i then (1 : ℂ) else 0)
          fun i _ => Deg.routine g hg (fun y => if y = w i then (1 : ℂ) else 0) (f (z.1 i)) J (hW.1 _) (hf _)
        simpa [mul_comm] using this
    refine Deg.mono (le_of_eq ?_) key
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_sub_cancel_left]
    ring

theorem degree (formed : Formed) : Degree := by
  intro Q C α R _ V S t F a J q d N g ψ E hg hW hC hψ
  have e (u) : (mean (table (g u)) (t.shadow ψ) () fun y => if E y.1 then 1 else 0).toReal =
      t.real (g u) (eval (g u)) E ψ := by
    have h := formed Q α Unit R S t _ _ q d N (table (g u)) (fun _ f => eval (g u) f) (fun y => if E y.1 then 1 else 0) ψ ()
      hC fun f _ hf => lawWith_plain (g u) f J hf
    have r := form_eq_real (g u) E t ψ hW
    rw [hψ, ENNReal.ofReal_one, mul_one, r.2] at h
    rw [h, ENNReal.toReal_ofReal r.1]
  simp only [e]
  simpa using deg_real g hg E t q d N 0 (fun _ => ψ) hW hC fun z => Deg.const 0 (ψ z)
end Quantum.Range
