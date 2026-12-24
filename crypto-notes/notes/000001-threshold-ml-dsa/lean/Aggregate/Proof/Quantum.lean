import Aggregate.Statement.Quantum
import Aggregate.Proof.Bounds

/-! # Quantum adversaries: the compressed oracle changes no chance, and the extraction term -/

set_option linter.unusedSectionVars false

noncomputable section
namespace Aggregate.Quantum
open Classical Common Function _root_.Quantum Matrix
open scoped ENNReal

variable {C V W : Type} {K : ℕ} {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {α β γ σ : Type}

/-! ## Masses and draws by weights -/
section Mass
variable {S : Regs}
theorem mass_nonneg (ψ : S.Basis → ℂ) : 0 ≤ mass ψ := Finset.sum_nonneg fun _ _ => by positivity
theorem mass_zero : mass (0 : S.Basis → ℂ) = 0 := by simp [mass]
theorem mass_smul (a : ℂ) (φ : S.Basis → ℂ) : mass (a • φ) = ‖a‖ ^ 2 * mass φ := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
theorem mass_shift (l : Finset (Fin S.K)) (g : S.X → S.V) (ψ : S.Basis → ℂ) : mass (shift l g ψ) = mass ψ := by
  let e : S.Basis ≃ S.Basis :=
    { toFun := fun z => (z.1, fun i => if i ∈ l then z.2.1 i - g (z.1 i) else z.2.1 i, z.2.2)
      invFun := fun z => (z.1, fun i => if i ∈ l then z.2.1 i + g (z.1 i) else z.2.1 i, z.2.2)
      left_inv := fun ⟨x, y, w⟩ => by
        simp only [Prod.mk.injEq, true_and, and_true]
        funext i; split_ifs <;> simp
      right_inv := fun ⟨x, y, w⟩ => by
        simp only [Prod.mk.injEq, true_and, and_true]
        funext i; split_ifs <;> simp }
  exact Equiv.sum_comp e fun z => ‖ψ z‖ ^ 2
theorem mass_eq_re (ψ : S.Basis → ℂ) : mass ψ = (star ψ ⬝ᵥ ψ).re := by
  unfold mass dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  norm_cast
theorem sum_mass_act {m : ℕ} {op : Fin m → Matrix S.Basis S.Basis ℂ} (hop : ∑ o, (op o)ᴴ * op o = 1)
    (ψ : S.Basis → ℂ) : ∑ o, mass (op o *ᵥ ψ) = mass ψ := by
  have h : ∀ o, mass (op o *ᵥ ψ) = (star ψ ⬝ᵥ ((op o)ᴴ * op o) *ᵥ ψ).re := fun o => by
    rw [mass_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  simp only [h]
  rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hop, Matrix.one_mulVec, mass_eq_re]
theorem born_mass {m : ℕ} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (hop : ∑ o, (op o)ᴴ * op o = 1)
    (ψ : S.Basis → ℂ) (o : Fin (m + 1)) : ENNReal.ofReal (mass ψ) * born op ψ o = ENNReal.ofReal (mass (op o *ᵥ ψ)) := by
  have hs := sum_mass_act hop ψ
  rcases (mass_nonneg ψ).eq_or_lt with h0 | h0
  · have := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => mass_nonneg (op o *ᵥ ψ)).1 (hs.trans h0.symm) o (Finset.mem_univ _)
    rw [this, ← h0, ENNReal.ofReal_zero, zero_mul]
  · have h1 : ∑ o, ENNReal.ofReal (mass (op o *ᵥ ψ) / mass ψ) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => div_nonneg (mass_nonneg _) h0.le, ← Finset.sum_div, hs,
        div_self h0.ne', ENNReal.ofReal_one]
    simp only [born, h1, dif_pos, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_mul h0.le, mul_div_cancel₀ _ h0.ne']
theorem born_smul {m : ℕ} (op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ) {a : ℂ} (ha : a ≠ 0) (ψ : S.Basis → ℂ) :
    born op (a • ψ) = born op ψ := by
  have h0 : ‖a‖ ^ 2 ≠ 0 := by simpa using ha
  simp only [born, Matrix.mulVec_smul, mass_smul, mul_div_mul_left _ _ h0]
/-- A shadow reads its state up to a factor. -/
theorem shadow_smul {R : Q → Type} (t : Tree S Q R α) {a : ℂ} (ha : a ≠ 0) (ψ : S.Basis → ℂ) :
    t.shadow (a • ψ) = t.shadow ψ := by
  induction t generalizing ψ with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b ψ)
  | ask q k ih => exact congrArg (Prog.ask q) (funext fun b => ih b ψ)
  | act m op k ih => simp only [Tree.shadow, born_smul op ha, Matrix.mulVec_smul, ih]
  | layer l f k ih => exact congrArg (Prog.bind (every f)) (funext fun v => ih (shift l v ψ))
theorem shadow_after {R : Q → Type} (p : Prog Q R β) (k : β → Tree S Q R α) (ψ : S.Basis → ℂ) :
    (after p k).shadow ψ = p.bind fun b => (k b).shadow ψ := by
  induction p with
  | ret a => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask q f ih => exact congrArg (Prog.ask q) (funext ih)
end Mass

theorem weighted_mul {β : Type} [Fintype β] [Nonempty β] (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (b : β) :
    ENNReal.ofReal (∑ b, w b) * weighted w b = ENNReal.ofReal (w b) := by
  have hs : ∑' b, ENNReal.ofReal (w b) = ENNReal.ofReal (∑ b, w b) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun b _ => hw b]
  unfold weighted
  split_ifs with h
  · rw [PMF.normalize_apply, hs, mul_comm, mul_assoc, ENNReal.inv_mul_cancel (hs ▸ h) ENNReal.ofReal_ne_top, mul_one]
  · push Not at h
    rw [ENNReal.tsum_eq_zero.1 h b, ← hs, h, zero_mul]
/-- A draw by weights, at the scale of their sum. -/
theorem weighted_tsum {β : Type} [Fintype β] [Nonempty β] (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (X : β → ℝ≥0∞) :
    ENNReal.ofReal (∑ b, w b) * ∑' b, weighted w b * X b = ∑ b, ENNReal.ofReal (w b) * X b := by
  rw [tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, weighted_mul w hw]
theorem wp_const_mul (p : Closed α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) : wp p (fun a => c * f a) = c * wp p f := by
  induction p with
  | ret a => rfl
  | draw μ k ih => simp only [wp_draw, ih, ← ENNReal.tsum_mul_left]; exact tsum_congr fun b => by ring
  | ask x k ih => exact x.elim
theorem via_bind {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α)
    (f : α → Prog Q R β) : (p.bind f).via h = (p.via h).bind fun a => (f a).via h := by
  induction p with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask x k ih => simp only [ask_bind, Prog.via, ih, bind_assoc']

/-! ## A lazily drawn oracle is a uniform function -/
/-- The hash is the function g, and other calls pass on. -/
def ans (g : C → V) : (x : Q ⊕ C) → Prog Q A (Two A (fun _ => V) x)
  | .inl x => call x
  | .inr c => .ret (g c)
/-- The function with the values of D, and those of g elsewhere. -/
def fill (D : C → Option V) (g : C → V) : C → V := fun c => (D c).getD (g c)

variable [Fintype C] [Fintype V] [Nonempty V]

theorem unif_update (G : (C → V) → ℝ≥0∞) (c : C) :
    ∑' v, unif V v * ∑' g, unif (C → V) g * G (update g c v) = ∑' g, unif (C → V) g * G g := by
  let e : (C → V) × V → (C → V) × V := fun z => (update z.1 c z.2, z.1 c)
  have he : Involutive e := fun z => by simp [e]
  have := Equiv.sum_comp (he.toPerm e) fun z : (C → V) × V => G z.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm] at this
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, ← Finset.mul_sum]
  rw [show ∑ v, ∑ g, G (update g c v) = _ from this, mul_left_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [← mul_assoc ((Fintype.card V : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem lazy_mean (h : (x : Q) → σ → Closed (A x × σ)) (f : α × σ → ℝ≥0∞) (p : Prog (Q ⊕ C) (Two A fun _ => V) α) :
    ∀ (D : C → Option V) (s : σ), wp ((p.serve (keeps fun _ => unif V) D).serve h s) (fun x => f (x.1.1, x.2)) =
      ∑' g, unif (C → V) g * wp ((p.via (ans (fill D g))).serve h s) f := by
  induction p with
  | ret a => intro D s; simp only [Prog.via, serve_ret, wp_ret, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | draw μ k ih =>
    intro D s
    simp only [Prog.via, serve_draw, wp_draw, ih, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun g => tsum_congr fun b => mul_left_comm _ _ _
  | ask x k ih =>
    intro D s
    cases x with
    | inl q =>
      simp only [Prog.via, ans, keeps, serve_ask, map_eq, call_bind, ask_bind, ret_bind, wp_bind, ih, wp_tsum]
    | inr c =>
      cases hc : D c with
      | some v => simp only [Prog.via, ans, keeps, serve_ask, hc, pure_eq, ret_bind, ih, fill, Option.getD_some]
      | none =>
        simp only [Prog.via, ans, keeps, serve_ask, hc, map_eq, sample_bind, draw_bind, ret_bind, serve_draw, wp_draw, ih]
        rw [← unif_update (fun g => wp (((k (fill D g c)).via (ans (fill D g))).serve h s) f) c]
        refine tsum_congr fun v => congrArg _ (tsum_congr fun g => ?_)
        have e : fill D (update g c v) = fill (update D c (some v)) g := funext fun c' => by
          by_cases hc' : c' = c
          · subst hc'; simp [fill, hc]
          · simp [fill, update_of_ne hc']
        rw [e, show fill (update D c (some v)) g c = v by simp [fill]]

theorem serve_query (p : Prog C (fun _ => V) α) (D : C → Option V) :
    (p.via (query (Q := Q) (A := A))).serve (keeps fun _ => unif V) D =
      p.serve (fun c log => keeps (V := A) (fun _ => unif V) (.inr c) log) D := by
  induction p generalizing D with
  | ret a => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b D)
  | ask c k ih => exact congrArg (Prog.bind _) (funext fun r => ih r.1 r.2)

/-! ## The recorded run has the law of the runs on fixed functions -/
variable [AddCommGroup V] [Fintype W]

theorem every_via (g : C → V) {f : C → Prog (Q ⊕ C) (Two A fun _ => V) V} (hf : ∀ c, f c = query c) :
    (every (S := regs C V W K) f).via (ans g) = .ret g := by
  have (n : ℕ) (c : Fin n → C) : (each n fun i => query (Q := Q) (A := A) (c i)).via (ans g) = .ret fun i => g (c i) := by
    induction n with
    | zero => exact congrArg Prog.ret (Subsingleton.elim _ _)
    | succ n ih =>
      simp only [each, bind_eq, pure_eq, via_bind, ih, ret_bind]
      exact congrArg Prog.ret (Fin.cons_self_tail fun i => g (c i))
  simp only [every, hf, map_eq, via_bind, this, ret_bind, Prog.via, Equiv.symm_apply_apply]

/-- Layers are plain, and operations keep the norm. -/
def Good : Program C V W K Q A α → Prop
  | .ret _ => True
  | .draw p k => ∀ b ∈ p.support, Good (k b)
  | .ask _ k => ∀ r, Good (k r)
  | .act _ op k => ∑ o, (op o)ᴴ * op o = 1 ∧ ∀ o, Good (k o)
  | .layer _ f k => (∀ c, f c = query c) ∧ Good k
theorem Counts.good {t : Program C V W K Q A α} {q d n : ℕ} (h : Counts t q d n) : Good t := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b ⟨h.1 b, h.2 b hb⟩
  | ask x k ih => exact fun r => ih r ⟨h.1 r, h.2.2 r⟩
  | act m op k ih => exact ⟨h.2.1, fun o => ih o ⟨h.1 o, h.2.2 o⟩⟩
  | layer l f k ih => exact ⟨h.1.1, ih ⟨h.1.2, h.2.2.2.2⟩⟩
theorem good_after (p : Prog (Q ⊕ C) (Two A fun _ => V) β) {k : β → Program C V W K Q A α} (hk : ∀ b, Good (k b)) :
    Good (after p k) := by
  induction p with
  | ret a => exact hk a
  | draw μ f ih => exact fun b _ => ih b
  | ask x f ih => exact ih
theorem Good.andThen (fin : α → Prog C (fun _ => V) β) {t : Program C V W K Q A α} (h : Good t) :
    Good (andThen fin t) := by
  induction t with
  | ret a => exact good_after _ fun _ => trivial
  | draw μ k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact fun r => ih r (h r)
  | act m op k ih => exact ⟨h.1, fun o => ih o (h.2 o)⟩
  | layer l f k ih => exact ⟨h.1, ih h.2⟩
theorem shadow_andThen (fin : α → Prog C (fun _ => V) β) (t : Program C V W K Q A α) (ψ) :
    (andThen fin t).shadow ψ = (t.shadow ψ).bind fun a => ((fin a).via query).bind fun b => .ret (a, b) := by
  induction t generalizing ψ with
  | ret a => exact shadow_after _ _ _
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b ψ)
  | ask q k ih => exact congrArg (Prog.ask q) (funext fun b => ih b ψ)
  | act m op k ih => exact congrArg (Prog.draw _) (funext fun o => ih o _)
  | layer l f k ih => simp only [andThen, Tree.shadow, bind_eq, bind_assoc', ih]

/-- Each recorded value is one that the function beside a nonzero state takes. -/
def Held (R : C → Option V) (Ψ : Joint C V W K) : Prop := ∀ g, Ψ g ≠ 0 → ∀ c v, R c = some v → g c = v
theorem held_put {R : C → Option V} {Ψ : Joint C V W K} (hH : Held R Ψ) (c : C) (v : V) :
    Held (update R c (some v)) (fun g => if g c = v then Ψ g else 0 : Joint C V W K) := by
  intro g hg c' u hu
  have hv : g c = v := by by_contra hn; exact hg (if_neg hn)
  by_cases e : c' = c
  · subst e; rw [update_self] at hu; cases hu; exact hv
  · rw [update_of_ne e] at hu; exact hH g (fun h0 => hg (by simp [h0])) c' u hu
theorem held_shift {R : C → Option V} {Ψ : Joint C V W K} (hH : Held R Ψ) (l : Finset (Fin K)) :
    Held R (fun g => shift (S := regs C V W K) l g (Ψ g)) := fun g hg => hH g fun h0 => hg (by simp only [h0]; rfl)
theorem held_act {R : C → Option V} {Ψ : Joint C V W K} (hH : Held R Ψ)
    (M : Matrix (regs C V W K).Basis (regs C V W K).Basis ℂ) : Held R (fun g => M *ᵥ Ψ g : Joint C V W K) :=
  fun g hg => hH g fun h0 => hg (by simp [h0])
theorem held_empty (Ψ : Joint C V W K) : Held (fun _ => none) Ψ := fun _ _ _ _ h => by cases h
theorem total_nonneg (Ψ : Joint C V W K) : 0 ≤ total Ψ := Finset.sum_nonneg fun _ _ => mass_nonneg _
theorem total_split (Ψ : Joint C V W K) (c : C) :
    ∑ v, total (fun g => if g c = v then Ψ g else 0 : Joint C V W K) = total Ψ := by
  unfold total
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (g c) (fun v _ hv => by simp [Ne.symm hv, mass_zero]) (by simp)]
  simp
theorem total_shift (Ψ : Joint C V W K) (l : Finset (Fin K)) :
    total (fun g => shift (S := regs C V W K) l g (Ψ g)) = total Ψ :=
  Finset.sum_congr rfl fun g _ => mass_shift (S := regs C V W K) l g (Ψ g)
theorem total_act {m : ℕ} {op : Fin m → Matrix (regs C V W K).Basis (regs C V W K).Basis ℂ}
    (hop : ∑ o, (op o)ᴴ * op o = 1) (Ψ : Joint C V W K) :
    ∑ o, total (fun g => op o *ᵥ Ψ g : Joint C V W K) = total Ψ := by
  unfold total
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => sum_mass_act hop _

theorem recorded_real (h : (x : Q) → σ → Closed (A x × σ)) (f : α × σ → ℝ≥0∞) (t : Program C V W K Q A α) :
    Good t → ∀ (Ψ : Joint C V W K) (R : C → Option V) (s : σ), Held R Ψ →
    ENNReal.ofReal (total Ψ) * wp ((recorded t Ψ R).serve h s) (fun x => f (x.1.1, x.2)) =
      ∑ g, ENNReal.ofReal (mass (Ψ g)) * wp (((t.shadow (Ψ g)).via (ans g)).serve h s) f := by
  induction t with
  | ret a =>
    intro _ Ψ R s _
    simp only [recorded, Tree.shadow, Prog.via, serve_draw, serve_ret, wp_draw, wp_ret, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul, total, ENNReal.ofReal_sum_of_nonneg fun g _ => mass_nonneg (Ψ g), Finset.sum_mul]
  | draw μ k ih =>
    intro hk Ψ R s hH
    simp only [recorded, Tree.shadow, Prog.via, serve_draw, wp_draw, ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    refine tsum_congr fun b => ?_
    by_cases hb : μ b = 0
    · simp [hb]
    rw [mul_left_comm, ih b (hk b hb) Ψ R s hH, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => mul_left_comm _ _ _
  | ask x k ih =>
    intro hk Ψ R s hH
    cases x with
    | inl q =>
      simp only [recorded, Tree.shadow, Prog.via, ans, call_bind, serve_ask, wp_bind]
      rw [← wp_const_mul, Finset.sum_congr rfl fun g _ => (wp_const_mul (h q s) _ _).symm, ← wp_sum]
      exact congrArg _ (funext fun r => ih r.1 (hk r.1) Ψ R r.2 hH)
    | inr c =>
      cases hc : R c with
      | some v =>
        simp only [recorded, Tree.shadow, Prog.via, ans, ret_bind, hc, Option.elim_some]
        rw [ih v (hk v) Ψ R s hH]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases h0 : Ψ g = 0
        · simp [h0, mass_zero]
        · rw [hH g h0 c v hc]
      | none =>
        simp only [recorded, Tree.shadow, Prog.via, ans, ret_bind, hc, Option.elim_none, serve_draw, wp_draw]
        rw [← total_split Ψ c, weighted_tsum _ fun _ => total_nonneg _,
          Finset.sum_congr rfl fun v _ => ih v (hk v) _ _ s (held_put hH c v), Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single (g c) (fun v _ hv => by rw [if_neg (Ne.symm hv), mass_zero]; simp) (by simp), if_pos rfl]
  | act m op k ih =>
    intro hk Ψ R s hH
    simp only [recorded, Tree.shadow, Prog.via, serve_draw, wp_draw]
    rw [← total_act hk.1 Ψ, weighted_tsum _ fun _ => total_nonneg _,
      Finset.sum_congr rfl fun o _ => ih o (hk.2 o) _ R s (held_act hH (op o)), Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [tsum_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => by rw [← mul_assoc, born_mass hk.1]
  | layer l f k ih =>
    intro hk Ψ R s hH
    simp only [recorded, Tree.shadow, bind_eq, via_bind, every_via _ hk.1, ret_bind]
    rw [← total_shift Ψ l, ih hk.2 _ R s (held_shift hH l)]
    simp only [mass_shift]

/-- The first joint state. -/
def start (ψ : (regs C V W K).Basis → ℂ) : Joint C V W K := fun _ z => ψ z / (√(Fintype.card (C → V)) : ℝ)
theorem mass_start (ψ : (regs C V W K).Basis → ℂ) (g : C → V) : mass (start ψ g) = mass ψ / Fintype.card (C → V) := by
  unfold mass start
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]
theorem total_start {ψ : (regs C V W K).Basis → ℂ} (hψ : mass ψ = 1) : total (start ψ) = 1 := by
  have hN : (Fintype.card (C → V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [total, mass_start, hψ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The recorded run has the law of the shadow against a lazily drawn oracle. -/
theorem record_lazy (h : (x : Q) → σ → Closed (A x × σ)) (f : α × σ → ℝ≥0∞) {t : Program C V W K Q A α} (hk : Good t)
    {ψ : (regs C V W K).Basis → ℂ} (hψ : mass ψ = 1) (s : σ) :
    wp (((t.shadow ψ).serve (keeps fun _ => unif V) fun _ => none).serve h s) (fun x => f (x.1.1, x.2)) =
      wp ((record t ψ).serve h s) (fun x => f (x.1.1, x.2)) := by
  have hN : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  have := recorded_real h f t hk (start ψ) (fun _ => none) s (held_empty _)
  rw [total_start hψ, ENNReal.ofReal_one, one_mul] at this
  rw [lazy_mean, tsum_fintype]
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) this.symm
  have e : start ψ g = ((√(Fintype.card (C → V)) : ℝ) : ℂ)⁻¹ • ψ := funext fun z => by
    simp [start, div_eq_inv_mul]
  rw [mass_start, hψ, one_div, ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast, PMF.uniformOfFintype_apply, e,
    shadow_smul t (inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 hN).ne'))]
  rfl

/-! ## Serving the honest parties inside the recorded run -/
/-- A classical program with no call of the hash. -/
def outer (p : Prog Q A α) : Prog (Q ⊕ C) (Two A fun _ => V) α := p.via fun x => call (Sum.inl x)
/-- The program with its calls Q served by a host, and its result read by φ. -/
def served (h : (x : Q) → σ → Prog Q' A' (A x × σ)) (φ : α → β) : Program C V W K Q A α → σ → Program C V W K Q' A' β
  | .ret a, _ => .ret (φ a)
  | .draw μ k, s => .draw μ fun b => served h φ (k b) s
  | .ask (.inl x) k, s => after (outer (h x s)) fun r => served h φ (k r.1) r.2
  | .ask (.inr c) k, s => .ask (.inr c) fun v => served h φ (k v) s
  | .act m op k, s => .act m op fun o => served h φ (k o) s
  | .layer l _ k, s => .layer l query (served h φ k s)

theorem recorded_outer (fin : α → Prog C (fun _ => V) γ) (p : Prog Q A β) (k : β → Program C V W K Q A α) (Ψ R) :
    recorded (andThen fin (after (outer p) k)) Ψ R = p.bind fun b => recorded (andThen fin (k b)) Ψ R := by
  induction p with
  | ret a => rfl
  | draw μ f ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask q f ih => exact congrArg (Prog.ask q) (funext ih)
theorem counts_outer (p : Prog Q A β) {k : β → Program C V W K Q A α} {q d n : ℕ} (hk : ∀ b, Counts (k b) q d n) :
    Counts (after (outer p) k) q d n := by
  induction p with
  | ret a => exact hk a
  | draw μ f ih => exact ⟨fun b => (ih b).1, fun b _ => (ih b).2⟩
  | ask x f ih => exact ⟨fun b => (ih b).1, Nat.zero_le _, fun b => (ih b).2⟩
theorem plain_served (h : (x : Q) → σ → Prog Q' A' (A x × σ)) (φ : α → β) (t : Program C V W K Q A α) (s : σ) :
    Plain (served h φ t s) := by
  have aft {β' : Type} (p : Prog (Q' ⊕ C) (Two A' fun _ => V) β') {k : β' → Program C V W K Q' A' β}
      (hk : ∀ b, Plain (k b)) : Plain (after p k) := by
    induction p with
    | ret a => exact hk a
    | draw μ f ih => exact ih
    | ask x f ih => exact ih
  induction t generalizing s with
  | ret a => trivial
  | draw μ k ih => exact fun b => ih b s
  | ask x k ih => cases x with
    | inl q => exact aft _ fun r => ih r.1 r.2
    | inr c => exact fun v => ih v s
  | act m op k ih => exact fun o => ih o s
  | layer l f k ih => exact ⟨fun _ => rfl, ih s⟩
theorem counts_served (h : (x : Q) → σ → Prog Q' A' (A x × σ)) (φ : α → β) {t : Program C V W K Q A α} {q d n : ℕ}
    (ht : t.Caps (·.isRight) ⊤ q d n) (s : σ) : Counts (served h φ t s) q d n := by
  refine ⟨plain_served h φ t s, ?_⟩
  induction t generalizing q d n s with
  | ret a => trivial
  | draw μ k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih => cases x with
    | inl y => exact (counts_outer (h y s) fun r => ⟨plain_served h φ (k r.1) r.2, ih r.1 (ht.2 r.1) r.2⟩).2
    | inr c => exact ⟨ht.1, fun v => ih v (ht.2 v) s⟩
  | act m op k ih => exact ⟨ht.1, fun o => ih o (ht.2 o) s⟩
  | layer l f k ih => exact ⟨fun _ => trivial, ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩

theorem recorded_served (h : (x : Q) → σ → Prog Q' A' (A x × σ)) (φ : α → β) (fin : β → Prog C (fun _ => V) γ)
    (t : Program C V W K Q A α) (s : σ) (Ψ R) : recorded (andThen fin (served h φ t s)) Ψ R =
      ((recorded (andThen (fun a => fin (φ a)) t) Ψ R).serve h s).bind fun x => .ret ((φ x.1.1.1, x.1.1.2), x.1.2) := by
  induction t generalizing s Ψ R with
  | ret a =>
    simp only [served, andThen]
    generalize fin (φ a) = p
    induction p generalizing Ψ R with
    | ret b => rfl
    | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b Ψ R)
    | ask c k ih =>
      simp only [Prog.via, query, call_bind, after, recorded] at ih ⊢
      cases R c <;> simp only [Option.elim_none, Option.elim_some, ih, serve_draw, draw_bind]
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext fun b => ih b s Ψ R)
  | ask x k ih => cases x with
    | inl q => simp only [served, recorded_outer, andThen, recorded, serve_ask, bind_assoc', ih]
    | inr c =>
      simp only [served, andThen, recorded]
      cases R c <;> simp only [Option.elim_none, Option.elim_some, ih, serve_draw, draw_bind]
  | act m op k ih => simp only [served, andThen, recorded, ih, serve_draw, draw_bind]
  | layer l f k ih => exact ih s _ R

/-! ## The claims -/
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  [Fintype F.proof.In] [AddCommGroup F.proof.Out]

/-- One run among the honest parties has the same law in both machines, apart from the witness. -/
theorem play_eq {B : Adversary F U W K} {q d n : ℕ} (hB : B.Meets q d n) (ext) (keys T s₀)
    (E : F.Sub → Prop → F.View U → Prop) :
    wp (Form.play B.shadow.machine keys T s₀) (fun r => ind (E r.sub r.accepted r.view)) =
      wp (Form.play (B.machine ext) keys T s₀) fun r => ind (E r.sub r.accepted r.view) := by
  have := record_lazy (Form.host (fun u => (keys u).2) (fun u m => inside (Γ.sign (keys u).2 m))
    fun _ => sample (unif F.Salt)) (fun x => ind (E x.1.1.1 (x.1.2 ∧ F.admitted T x.2.lists x.1.1.1) x.2))
    ((hB.2 (Form.pub keys) T s₀).good.andThen fun y => F.proof.verify (F.stmt T s₀ y.1) y.2) hB.1 ⟨[], [], []⟩
  simp only [shadow_andThen, serve_bind, serve_query, serve_ret, wp_bind, wp_ret] at this
  simp only [Form.play, Form.Adversary.machine, Adversary.shadow, Adversary.machine, bind_eq, pure_eq, serve_bind,
    wp_bind, serve_ret, wp_ret]
  exact this

theorem recorded_claim : Recorded F U W K := by
  intro B ext q d n hB
  unfold Form.advantage
  rw [chance_eq, chance_eq]
  congr 1
  simp only [bind_eq, wp_bind, pure_eq, wp_ret]
  exact congrArg _ (funext fun keys => congrArg _ (funext fun T => congrArg _ (funext fun s₀ => play_eq hB ext keys T s₀
    fun o ok v => ∃ u e, ok ∧ e ∈ F.asserts o ∧ e.1 = Form.pub keys u ∧ u ∉ v.corrupt ∧ (u, e.2) ∉ v.signed)))

theorem failure_le {B : Adversary F U W K} {ext ε q d n} (hE : QExtracts F.proof ext ε) (hB : B.Meets q d n) (table)
    {bad : F.Stmt → F.proof.Wit → Prop} (hb : ∀ x w, bad x w → ¬ F.proof.rel x w) :
    Form.failure (B.machine ext) table bad ≤ ε q d n := by
  let P : Program F.proof.In F.proof.Out W K Empty (fun _ => Unit) (F.Stmt × F.proof.Pf) :=
    after (outer (each U fun _ => Γ.keygen)) fun keys => .draw (table (Form.pub keys)) fun T =>
      .draw (unif F.Salt) fun s₀ => served (Form.host (fun u => (keys u).2) (fun u m => inside (Γ.sign (keys u).2 m))
        fun _ => sample (unif F.Salt)) (fun y => (F.stmt T s₀ y.1, y.2)) (B.tree (Form.pub keys) T s₀) ⟨[], [], []⟩
  have hP : Counts P q d n := counts_outer _ fun keys =>
    ⟨fun T s₀ => plain_served _ _ _ _, fun T _ s₀ _ => (counts_served _ _ (hB.2 _ T s₀).2 _).2⟩
  refine le_trans ?_ (hE W K P B.start q d n hP hB.1)
  unfold Form.failure
  rw [chance_eq, chance_eq]
  refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
  simp only [P, record, recorded_outer, bind_eq, wp_bind, pure_eq, wp_ret, wp_sample]
  refine wp_mono _ fun keys => ?_
  simp only [andThen, recorded, wp_draw, recorded_served, wp_bind, wp_ret]
  refine ENNReal.tsum_le_tsum fun T => mul_le_mul_right (ENNReal.tsum_le_tsum fun s₀ => mul_le_mul_right ?_ _) _
  simp only [Form.play, Adversary.machine, record, bind_eq, pure_eq, serve_bind, wp_bind, serve_ret, wp_ret]
  exact wp_mono _ fun x => ind_mono fun h => ⟨h.1.1, hb _ _ h.2⟩

theorem extraction_claim : Extraction F U W K := fun _ _ _ _ _ _ hE hB => failure_le hE hB _ fun _ _ h => h

theorem soundness_claim : Soundness F U W K := by
  intro B ext ε q d n aim hE hB
  refine le_trans (le_of_eq ?_) (failure_le hE hB (fun pk => D.world.map fun z => D.shift (aim pk) z.2)
    (bad := fun x _ => ∀ w, ¬ F.proof.rel x w) fun _ w h => h w)
  unfold Form.unsound Form.failure
  rw [chance_eq, chance_eq]
  congr 1
  simp only [bind_eq, wp_bind, pure_eq, wp_ret]
  exact congrArg _ (funext fun keys => congrArg _ (funext fun T => congrArg _ (funext fun s₀ => play_eq hB ext keys T s₀
    fun o ok _ => ok ∧ ∀ w, ¬ F.proof.rel (F.stmt T s₀ o) w)))

variable [Inhabited Γ.Sig]
theorem twoLayer_claim : TwoLayer F U W K := by
  intro B ext ε q d n addr ha hE hB M aim
  rw [recorded_claim B ext q d n hB]
  exact (Proof.twoLayer M addr ha).trans (add_le_add_left (extraction_claim B ext ε q d n hE hB) _)

theorem byPosition_claim : ByPosition F U W K := by
  intro B ext ε q d n hE hB M
  rw [recorded_claim B ext q d n hB]
  exact (Proof.byPosition M).trans (add_le_add_left (extraction_claim B ext ε q d n hE hB) _)

theorem flatDigest_claim : FlatDigest F U W K := by
  intro B ext ε q d n addr h1 h2 narrow h3 h4 hE hB M aim
  refine (Proof.flatDigest M addr h1 h2 narrow h3 h4).trans ?_
  rw [show (U : ℝ) * ε q d n = ∑ _u : Fin U, ε q d n by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  have := soundness_claim B ext ε q d n (aim u) hE hB
  linarith

theorem flat_claim {F : Form Γ (noDigest Γ.Sig)} [Fintype F.proof.In] [AddCommGroup F.proof.Out] : Flat F U W K := by
  intro B ext ε q d n h hE hB
  rw [recorded_claim B ext q d n hB]
  exact (Proof.flat _ h).trans (add_le_add_left (extraction_claim B ext ε q d n hE hB) _)

end Aggregate.Quantum
