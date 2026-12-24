import Seed.Proof.Tree
/-! # Means over finite types, and the values of programs that run an adversary -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω T Q Q' α β St G : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Means -/
def mean (T : Type) [Fintype T] (f : T → ℝ) : ℝ := (∑ t, f t) / Fintype.card T
section Mean
variable [Fintype Ω] [Fintype T]
theorem mean_inst (i j : Fintype T) (f : T → ℝ) : @mean T i f = @mean T j f := by rw [Subsingleton.elim i j]
theorem mean_prod (f : Ω × T → ℝ) : mean (Ω × T) f = mean Ω fun a => mean T fun b => f (a, b) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div, mul_comm]
theorem mean_comm (f : Ω → T → ℝ) : (mean Ω fun a => mean T fun b => f a b) = mean T fun b => mean Ω fun a => f a b := by
  simp only [mean, ← Finset.sum_div]
  rw [Finset.sum_comm, div_div, div_div, mul_comm]
theorem mean_mono {f g : T → ℝ} (h : ∀ t, f t ≤ g t) : mean T f ≤ mean T g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ => h t) (Nat.cast_nonneg _)
theorem mean_sub (f g : T → ℝ) : mean T (fun t => f t - g t) = mean T f - mean T g := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]
theorem mean_add (f g : T → ℝ) : mean T (fun t => f t + g t) = mean T f + mean T g := by
  simp only [mean, Finset.sum_add_distrib, add_div]
theorem mean_const [Nonempty T] (c : ℝ) : mean T (fun _ => c) = c := by
  have : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
theorem mean_congr {f g : T → ℝ} (h : ∀ t, f t = g t) : mean T f = mean T g := by rw [funext h]
theorem mean_abs_le {f g d : T → ℝ} (h : ∀ t, |f t - g t| ≤ d t) : |mean T f - mean T g| ≤ mean T d := by
  rw [← mean_sub, mean, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => h t))
    (Nat.cast_nonneg _)
theorem mean_close [Nonempty T] {f : T → ℝ} {c d : ℝ} (h : ∀ t, |f t - c| ≤ d) : |mean T f - c| ≤ d := by
  have := mean_abs_le (g := fun _ => c) (d := fun _ => d) h
  rwa [mean_const, mean_const] at this
theorem mean_unit [Nonempty T] {f : T → ℝ} (h : ∀ t, 0 ≤ f t ∧ f t ≤ 1) : 0 ≤ mean T f ∧ mean T f ≤ 1 :=
  ⟨(mean_const (T := T) 0).symm.trans_le (mean_mono fun t => (h t).1),
    (mean_mono fun t => (h t).2).trans_eq (mean_const 1)⟩
theorem mean_ind (E : T → Prop) [DecidablePred E] : mean T (fun t => if E t then 1 else 0) = share E := by
  simp only [mean, share, Finset.sum_boole]
  congr
/-- A mean of a function of f z is a sum over the values of f. -/
theorem mean_fibre {X : Type} [Fintype X] (f : T → X) (g : X → ℝ) :
    mean T (fun t => g (f t)) = ∑ x, g x * share fun t => f t = x := by
  simp only [← mean_ind, mean, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp
theorem share_fibre {X : Type} [Fintype X] (f : T → X) (D : X → Prop) :
    share (fun t => D (f t)) = ∑ x, (if D x then 1 else 0) * share fun t => f t = x := by
  rw [← mean_ind, ← mean_fibre f fun x => if D x then 1 else 0]
/-- Two maps whose values are close on each event are close on each function into [0, 1]. -/
theorem mean_near {X : Type} [Finite X] (f : T → X) (f' : Ω → X) {δ : ℝ}
    (h : ∀ D : X → Prop, |share (fun t => D (f t)) - share fun t => D (f' t)| ≤ δ) (g : X → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) : |mean T (fun t => g (f t)) - mean Ω fun t => g (f' t)| ≤ δ := by
  have := Fintype.ofFinite X
  obtain ⟨p, hp⟩ : ∃ p : X → ℝ, p = fun x => share fun t => f t = x := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p : X → ℝ, p = fun x => share fun t => f' t = x := ⟨_, rfl⟩
  have e : ∀ D : X → Prop, share (fun t => D (f t)) - share (fun t => D (f' t)) =
      ∑ x, (if D x then 1 else 0) * (p x - p' x) := fun D => by
    rw [share_fibre f, share_fibre f', ← Finset.sum_sub_distrib, hp, hp']
    exact Finset.sum_congr rfl fun x _ => by ring
  have h1 := (abs_le.1 (h fun x => p' x < p x)).2
  have h2 := (abs_le.1 (h fun x => p x < p' x)).1
  rw [e fun x => p' x < p x] at h1
  rw [e fun x => p x < p' x] at h2
  rw [mean_fibre, mean_fibre, ← Finset.sum_sub_distrib, abs_le]
  simp only [show ∀ x, (share fun t => f t = x) = p x from fun x => by rw [hp],
    show ∀ x, (share fun t => f' t = x) = p' x from fun x => by rw [hp'], ← mul_sub]
  refine ⟨h2.trans (Finset.sum_le_sum fun x _ => ?_), (Finset.sum_le_sum fun x _ => ?_).trans h1⟩
  · split_ifs with hx <;> nlinarith [hg x]
  · split_ifs with hx <;> nlinarith [hg x]
end Mean

/-- A uniform draw followed by a test is a mean. -/
theorem toReal_unif [Fintype T] [Nonempty T] (f : T → ℝ≥0∞) (hf : ∀ t, f t ≠ ∞) :
    (∑' t, unif T t * f t).toReal = mean T fun t => (f t).toReal := by
  rw [tsum_fintype, ENNReal.toReal_sum fun t _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hf t)]
  simp only [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, mean]
  rw [← Finset.mul_sum, div_eq_inv_mul]
theorem val_le_one (rep : List Q → (x : Q) → R x) (E : α → List Q → Prop) (p : Prog Q R α) (xs : List Q) :
    val rep (fun a ys => if E a ys then 1 else 0) p xs ≤ 1 :=
  (val_mono _ (g' := fun _ _ => 1) (fun a ys => by split_ifs <;> simp) _ _).trans_eq (val_const _ _ _ _)
theorem prob_toReal [Fintype Ω] [Nonempty Ω] (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E : α → Ω → List Q → Prop) :
    (prob rep 𝒜 E).toReal = mean Ω fun ω => (val (rep ω) (fun a xs => if E a ω xs then 1 else 0) 𝒜 []).toReal := by
  rw [prob, ENNReal.toReal_div, ENNReal.toReal_sum fun ω _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (val_le_one _ _ _ _), ENNReal.toReal_natCast, mean]

/-! ## Games whose answers read the state before the call -/
theorem law_before (step : Q → St → St) (init : St) (reply : St → (x : Q) → R x) (E : α → St → Prop)
    (p : Prog Q R α) (xs : List Q) :
    ((lawWith (fun x s => .pure (reply s x, step x s)) p (xs.foldr step init)).map fun r => E r.1 r.2) True =
      val (fun xs x => reply (xs.foldr step init) x) (fun a ys => if E a (ys.foldr step init) then 1 else 0) p xs := by
  induction p generalizing xs with
  | ret a =>
    simp only [lawWith, val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a (xs.foldr step init) <;> simp [hE]
  | draw q k ih => simp only [lawWith, val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    simp only [lawWith, val, PMF.pure_bind]
    exact ih _ (x :: xs)
theorem chance_mean [Fintype Ω] [Nonempty Ω] (step : Q → St → St) (init : St) (reply : Ω → St → (x : Q) → R x)
    (𝒜 : Prog Q R α) (E : α → Ω → St → Prop) :
    chance (fun ω x σ => (reply ω σ x, step x σ)) init 𝒜 E = mean Ω fun ω =>
      (val (fun xs x => reply ω (after step init xs) x) (fun a ys => if E a ω (after step init ys) then 1 else 0)
        𝒜 []).toReal := by
  unfold chance
  rw [PMF.bind_apply, ← toReal_unif _ fun ω => ne_top_of_le_ne_top ENNReal.one_ne_top (val_le_one _ _ _ _)]
  congr 2
  funext ω
  congr 1
  exact law_before step init (reply ω) (fun a s => E a ω s) 𝒜 []

/-! ## Programs with a fixed oracle -/
/-- The mean pay of a program whose calls the function O answers. -/
def sv (O : (x : Q) → R x) (g : α → ℝ≥0∞) : Prog Q R α → ℝ≥0∞
  | .ret a => g a
  | .draw p k => ∑' b, p b * sv O g (k b)
  | .ask x k => sv O g (k (O x))
theorem sv_pure (O : (x : Q) → R x) (g : α → ℝ≥0∞) (a : α) : sv O g (pure a) = g a := rfl
theorem sv_call (O : (x : Q) → R x) (x : Q) (g : R x → ℝ≥0∞) : sv O g (call x) = g (O x) := rfl
theorem sv_bind (O : (x : Q) → R x) (g : β → ℝ≥0∞) (p : Prog Q R α) (f : α → Prog Q R β) :
    sv O g (p >>= f) = sv O (fun a => sv O g (f a)) p := by
  show sv O g (p.bind f) = _
  induction p with
  | ret a => rfl
  | draw q k ih => simp only [Prog.bind, sv, ih]
  | ask x k ih => exact ih _
theorem sv_map (O : (x : Q) → R x) (g : β → ℝ≥0∞) (p : Prog Q R α) (f : α → β) :
    sv O g (f <$> p) = sv O (fun a => g (f a)) p := sv_bind O g p fun a => pure (f a)
theorem sv_sample (O : (x : Q) → R x) (g : α → ℝ≥0∞) (p : PMF β) (f : β → Prog Q R α) :
    sv O g (sample p >>= f) = ∑' b, p b * sv O g (f b) := rfl
theorem sv_via (O : (x : Q) → R x) (O' : (x : Q') → R' x) (g : α → ℝ≥0∞) (p : Prog Q R α) :
    sv O' g (p.via fun x => pure (O x)) = sv O g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => simp only [Prog.via, sv, ih]
  | ask x k ih => exact ih _
theorem sv_serve (O : (x : Q') → R' x) (an : (x : Q) → St → Prog Q' R' (R x × St)) (step : Q → St → St) (init : St)
    (reply : St → (x : Q) → R x) (h : ∀ x s g, sv O g (an x s) = g (reply s x, step x s)) (g : α × St → ℝ≥0∞)
    (p : Prog Q R α) (xs : List Q) :
    sv O g (p.serve an (after step init xs)) =
      val (fun xs x => reply (after step init xs) x) (fun a ys => g (a, after step init ys)) p xs := by
  induction p generalizing xs with
  | ret a => rfl
  | draw q k ih => simp only [Prog.serve, sv, val, ih]
  | ask x k ih =>
    simp only [Prog.serve, val]
    exact (sv_bind O g _ _).trans ((h x _ _).trans (ih _ (x :: xs)))
theorem sv_le_one (O : (x : Q) → R x) (E : α → Prop) (p : Prog Q R α) : sv O (fun a => if E a then 1 else 0) p ≤ 1 := by
  induction p with
  | ret a => simp only [sv]; split_ifs <;> simp
  | draw q k ih =>
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b) _).trans (le_of_eq ?_)
    simp [PMF.tsum_coe]
  | ask x k ih => exact ih _
theorem law_sv (O : (x : Q) → R x) (E : α → Prop) (p : Prog Q R α) :
    ((lawWith (fun x (_ : Unit) => .pure (O x, ())) p ()).map fun r => E r.1) True =
      sv O (fun a => if E a then 1 else 0) p := by
  induction p with
  | ret a =>
    simp only [lawWith, sv, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a <;> simp [hE]
  | draw q k ih => simp only [lawWith, sv, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    simp only [lawWith, sv, PMF.pure_bind]
    exact ih _
theorem odds_mean [Fintype T] [Nonempty T] (O : T → (x : Q) → R x) (B : T → Prog Q R α) (E : α → T → Prop) :
    odds O B E = mean T fun d => (sv (O d) (fun a => if E a d then 1 else 0) (B d)).toReal := by
  unfold odds
  rw [PMF.bind_apply, ← toReal_unif _ fun d => ne_top_of_le_ne_top ENNReal.one_ne_top (sv_le_one _ _ _)]
  congr 2
  funext d
  congr 1
  exact law_sv (O d) (fun a => E a d) (B d)

/-! ## A game that follows an ideal one, with events that the map carries -/
theorem sum_le_on {rep ideal : Rep Ω Q R} {good : Ω → List Q → Prop} (Φ : List Q → Ω → Ω)
    (hΦ : ∀ xs, Function.Injective (Φ xs))
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep (Φ xs ω) ys x = ideal ω ys x)
    {E₁ E₂ : α → Ω → List Q → Prop} (hE : ∀ a xs ω, E₂ a ω xs → E₁ a (Φ xs ω) xs)
    (p : Prog Q R α) (xs : List Q) (A B : Finset Ω) (hAB : ∀ zs, xs <:+ zs → ∀ ω ∈ A, good ω zs → Φ zs ω ∈ B) :
    ∑ ω ∈ A, val (ideal ω) (fun a ys => if E₂ a ω ys ∧ good ω ys then 1 else 0) p xs ≤
      ∑ ω ∈ B, val (rep ω) (fun a ys => if E₁ a ω ys then 1 else 0) p xs := by
  induction p generalizing xs A B with
  | ret a =>
    simp only [val, Finset.sum_boole, Nat.cast_le]
    refine Finset.card_le_card_of_injOn (Φ xs) (fun ω hω => ?_) (hΦ xs).injOn
    have hω := Finset.mem_filter.1 (Finset.mem_coe.1 hω)
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hAB xs List.suffix_rfl ω hω.1 hω.2.2, hE a xs ω hω.2.1⟩)
  | draw q k ih =>
    simp only [val]
    rw [sum_draw, sum_draw]
    exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b xs A B hAB
  | ask x k ih =>
    simp only [val]
    let t := A.image (fun ω => ideal ω xs x) ∪ B.image fun ω => rep ω xs x
    rw [sum_by_reply A (fun ω => ideal ω xs x) t (fun ω hω => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hω))
        fun ω y => val (ideal ω) (fun a ys => if E₂ a ω ys ∧ good ω ys then 1 else 0) (k y) (x :: xs),
      sum_by_reply B (fun ω => rep ω xs x) t (fun ω hω => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hω))
        fun ω y => val (rep ω) (fun a ys => if E₁ a ω ys then 1 else 0) (k y) (x :: xs)]
    refine Finset.sum_le_sum fun y _ => ih y (x :: xs) _ _ fun zs hzs ω hω hg => ?_
    have hω := Finset.mem_filter.1 hω
    exact Finset.mem_filter.2 ⟨hAB zs ((List.suffix_cons x xs).trans hzs) ω hω.1 hg, (h zs ω hg x xs hzs).trans hω.2⟩
variable [Fintype Ω] [Nonempty Ω]
theorem and_le_on {rep ideal : Rep Ω Q R} {good : Ω → List Q → Prop} (Φ : List Q → Ω → Ω)
    (hΦ : ∀ xs, Function.Injective (Φ xs))
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep (Φ xs ω) ys x = ideal ω ys x)
    {E₁ E₂ : α → Ω → List Q → Prop} (hE : ∀ a xs ω, E₂ a ω xs → E₁ a (Φ xs ω) xs) (𝒜 : Prog Q R α) :
    prob ideal 𝒜 (fun a ω xs => E₂ a ω xs ∧ good ω xs) ≤ prob rep 𝒜 E₁ := by
  have := sum_le_on Φ hΦ h hE 𝒜 [] univ univ fun _ _ _ _ _ => Finset.mem_univ _
  refine ENNReal.div_le_div_right (le_of_eq_of_le ?_ this) _
  exact Finset.sum_congr rfl fun ω _ => val_congr _ (fun a ys => by congr) _ _
/-- If each good run of the ideal game avoids F, then F is no likelier than a bad run of the ideal game. -/
theorem bad_le_on {rep ideal : Rep Ω Q R} {good F : Ω → List Q → Prop} (Φ : List Q → Ω → Ω)
    (hΦ : ∀ xs, Function.Injective (Φ xs))
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep (Φ xs ω) ys x = ideal ω ys x)
    (hF : ∀ xs ω, good ω xs → ¬ F (Φ xs ω) xs) (𝒜 : Prog Q R α) :
    (prob rep 𝒜 fun _ ω xs => F ω xs).toReal ≤ (prob ideal 𝒜 fun _ ω xs => ¬ good ω xs).toReal := by
  have h1 := ENNReal.toReal_mono (prob_ne_top _ _ _) ((prob_mono ideal 𝒜 fun _ _ _ hg => ⟨hg, hg⟩).trans
    (and_le_on Φ hΦ h (E₁ := fun _ ω xs => ¬ F ω xs) (E₂ := fun _ ω xs => good ω xs) (fun _ xs ω => hF xs ω) 𝒜))
  rw [toReal_not rep 𝒜 fun _ ω xs => F ω xs] at h1
  rw [toReal_not ideal 𝒜 fun _ ω xs => good ω xs]
  linarith
theorem le_on {rep ideal : Rep Ω Q R} {good : Ω → List Q → Prop} (Φ : List Q → Ω → Ω)
    (hΦ : ∀ xs, Function.Injective (Φ xs))
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep (Φ xs ω) ys x = ideal ω ys x)
    {E₁ E₂ : α → Ω → List Q → Prop} (hE : ∀ a xs ω, E₂ a ω xs → E₁ a (Φ xs ω) xs) (𝒜 : Prog Q R α) :
    (prob ideal 𝒜 E₂).toReal ≤ (prob rep 𝒜 E₁).toReal + (prob ideal 𝒜 fun _ ω xs => ¬ good ω xs).toReal := by
  have h1 := and_le_on Φ hΦ h hE 𝒜
  rw [← ENNReal.toReal_add (prob_ne_top _ _ _) (prob_ne_top _ _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨prob_ne_top _ _ _, prob_ne_top _ _ _⟩) ?_
  exact ((prob_mono ideal 𝒜 fun a ω xs hE => (Classical.em (good ω xs)).imp (⟨hE, ·⟩) id).trans
    (prob_or_le ideal 𝒜 _ _)).trans (add_le_add h1 le_rfl)
theorem close_on {rep ideal : Rep Ω Q R} {good : Ω → List Q → Prop} (Φ : List Q → Ω → Ω)
    (hΦ : ∀ xs, Function.Injective (Φ xs))
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep (Φ xs ω) ys x = ideal ω ys x)
    {E₁ E₂ : α → Ω → List Q → Prop} (hE : ∀ a xs ω, E₁ a (Φ xs ω) xs ↔ E₂ a ω xs) (𝒜 : Prog Q R α) :
    |(prob rep 𝒜 E₁).toReal - (prob ideal 𝒜 E₂).toReal| ≤ (prob ideal 𝒜 fun _ ω xs => ¬ good ω xs).toReal := by
  have h1 := le_on Φ hΦ h (E₁ := E₁) (E₂ := E₂) (fun a xs ω => (hE a xs ω).2) 𝒜
  have h2 := le_on Φ hΦ h (E₁ := fun a ω xs => ¬ E₁ a ω xs) (E₂ := fun a ω xs => ¬ E₂ a ω xs)
    (fun a xs ω => mt (hE a xs ω).1) 𝒜
  rw [toReal_not rep 𝒜 E₁, toReal_not ideal 𝒜 E₂] at h2
  rw [abs_le]
  constructor <;> linarith
/-- On the part of A where S holds, which writes keep, the place meets the value b on a share 1 over the size of G. -/
theorem meets_one [Fintype G] [Nonempty G] (get : Ω → G) (set : Ω → G → Ω) (get_set : ∀ ω g, get (set ω g) = g)
    (set_get : ∀ ω, set ω (get ω) = ω) (set_set : ∀ ω g g', set (set ω g) g' = set ω g') (A : Finset Ω) (S : Ω → Prop)
    (hA : ∀ ω ∈ A, S ω → ∀ g, set ω g ∈ A ∧ S (set ω g)) (b : G) :
    (#{ω ∈ A | S ω ∧ get ω = b} : ℝ≥0∞) ≤ (Fintype.card G : ℝ≥0∞)⁻¹ * #A := by
  have h := card_meets_le get set get_set set_get set_set {ω ∈ A | S ω}
    (fun ω hω g => mem_filter.2 (hA ω (mem_filter.1 hω).1 (mem_filter.1 hω).2 g)) (fun _ => {b}) (fun _ _ _ => rfl) 1
    fun _ _ => (card_singleton b).le
  have h2 : (#{ω ∈ A | S ω} : ℝ≥0∞) ≤ #A := Nat.cast_le.2 (card_filter_le _ _)
  simp only [filter_filter, mem_singleton, Nat.cast_one, one_mul] at h
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    (.inl (ENNReal.natCast_ne_top _))]
  convert h.trans h2
end Seed.Tree
