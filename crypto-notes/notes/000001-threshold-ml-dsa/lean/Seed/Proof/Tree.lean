import Seed.Statement.Prob
/-! # Adversaries as trees against draws made ahead

Each answer of a game is a function of the draws ω, the earlier calls (newest first) and the call. Two general lemmas
bound such games path by path, so that what the adversary chooses on a path is a constant: close_of_maps compares two
games with an ideal one, and hits_le adds up the chances of bad events. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω Q α G St : Type} {R : Q → Type}

/-- The answers of a game. -/
abbrev Rep (Ω Q : Type) (R : Q → Type) := Ω → List Q → (x : Q) → R x
/-- The mean, over the adversary's draws, of the pay g on its result and its calls. -/
def val (rep : List Q → (x : Q) → R x) (g : α → List Q → ℝ≥0∞) : Prog Q R α → List Q → ℝ≥0∞
  | .ret a, xs => g a xs
  | .draw p k, xs => ∑' b, p b * val rep g (k b) xs
  | .ask x k, xs => val rep g (k (rep xs x)) (x :: xs)

section Val
variable (rep : List Q → (x : Q) → R x)
theorem val_add (g g' : α → List Q → ℝ≥0∞) (p : Prog Q R α) (xs : List Q) :
    val rep (fun a ys => g a ys + g' a ys) p xs = val rep g p xs + val rep g' p xs := by
  induction p generalizing xs with
  | ret a => rfl
  | draw q k ih => simp only [val, ih, mul_add, ENNReal.tsum_add]
  | ask x k ih => exact ih _ _
theorem val_const (c : ℝ≥0∞) (p : Prog Q R α) (xs : List Q) : val rep (fun _ _ => c) p xs = c := by
  induction p generalizing xs with
  | ret a => rfl
  | draw q k ih => simp only [val, ih, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih => exact ih _ _
theorem val_mono {g g' : α → List Q → ℝ≥0∞} (h : ∀ a ys, g a ys ≤ g' a ys) (p : Prog Q R α) (xs : List Q) :
    val rep g p xs ≤ val rep g' p xs := by
  induction p generalizing xs with
  | ret a => exact h a xs
  | draw q k ih => exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b xs
  | ask x k ih => exact ih _ _
theorem val_congr {g g' : α → List Q → ℝ≥0∞} (h : ∀ a ys, g a ys = g' a ys) (p : Prog Q R α) (xs : List Q) :
    val rep g p xs = val rep g' p xs := by
  rw [show g = g' from funext fun a => funext fun ys => h a ys]
end Val

/-- A sum over draws of a term that reads an answer splits by the answer. -/
theorem sum_by_reply {Y : Type} (A : Finset Ω) (r : Ω → Y) (t : Finset Y) (ht : ∀ ω ∈ A, r ω ∈ t)
    (g : Ω → Y → ℝ≥0∞) : ∑ ω ∈ A, g ω (r ω) = ∑ y ∈ t, ∑ ω ∈ A with r ω = y, g ω y := by
  rw [← Finset.sum_fiberwise_of_maps_to ht]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.1 hω).2]

/-- A sum over draws of a mean over the adversary's draw is the mean of the sums. -/
theorem sum_draw {B : Type} (A : Finset Ω) (q : PMF B) (g : Ω → B → ℝ≥0∞) :
    ∑ ω ∈ A, ∑' b, q b * g ω b = ∑' b, q b * ∑ ω ∈ A, g ω b := by
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [Finset.mul_sum]

theorem law_serve (step : Q → St → St) (init : St) (reply : St → (x : Q) → R x) (E : α → St → Prop)
    (p : Prog Q R α) (xs : List Q) :
    ((lawWith (fun x s => .pure (reply (step x s) x, step x s)) p (xs.foldr step init)).map fun r => E r.1 r.2) True =
      val (fun xs x => reply ((x :: xs).foldr step init) x)
        (fun a ys => if E a (ys.foldr step init) then 1 else 0) p xs := by
  induction p generalizing xs with
  | ret a =>
    simp only [lawWith, val, PMF.pure_map, PMF.pure_apply]
    by_cases hE : E a (xs.foldr step init) <;> simp [hE]
  | draw q k ih => simp only [lawWith, val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih =>
    simp only [lawWith, val, PMF.pure_bind]
    exact ih _ (x :: xs)

variable [Fintype Ω] [Nonempty Ω]
/-- The chance of the event E for uniform draws. -/
def prob (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E : α → Ω → List Q → Prop) : ℝ≥0∞ :=
  (∑ ω, val (rep ω) (fun a xs => if E a ω xs then 1 else 0) 𝒜 []) / Fintype.card Ω
/-- The state that the calls xs leave. -/
def after (step : Q → St → St) (init : St) (xs : List Q) : St := xs.foldr step init

/-- A game of the form of Seed.chance is such a chance. -/
theorem chance_eq (step : Q → St → St) (init : St) (reply : Ω → St → (x : Q) → R x) (𝒜 : Prog Q R α)
    (E : α → Ω → St → Prop) :
    chance (fun ω x σ => (reply ω (step x σ) x, step x σ)) init 𝒜 E =
      (prob (fun ω xs x => reply ω (after step init (x :: xs)) x) 𝒜 fun a ω xs => E a ω (after step init xs)).toReal := by
  unfold chance prob after
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply]
  congr 1
  exact law_serve step init (reply ω) (fun a s => E a ω s) 𝒜 []

theorem prob_le_one (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E : α → Ω → List Q → Prop) : prob rep 𝒜 E ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  calc _ ≤ ∑ _ω : Ω, (1 : ℝ≥0∞) := Finset.sum_le_sum fun ω _ =>
        (val_mono _ (g' := fun _ _ => 1) (fun a ys => by split_ifs <;> simp) _ _).trans_eq (val_const _ _ _ _)
    _ = _ := by simp
theorem prob_mono (rep : Rep Ω Q R) (𝒜 : Prog Q R α) {E E' : α → Ω → List Q → Prop}
    (h : ∀ a ω xs, E a ω xs → E' a ω xs) : prob rep 𝒜 E ≤ prob rep 𝒜 E' := by
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun ω _ => val_mono _ (fun a ys => ?_) _ _) _
  by_cases hE : E a ω ys
  · simp [hE, h a ω ys hE]
  · simp [hE]
theorem prob_or_le (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E E' : α → Ω → List Q → Prop) :
    prob rep 𝒜 (fun a ω xs => E a ω xs ∨ E' a ω xs) ≤ prob rep 𝒜 E + prob rep 𝒜 E' := by
  unfold prob
  rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun ω _ => ?_) _
  rw [← val_add]
  refine val_mono _ (fun a ys => ?_) _ _
  by_cases hE : E a ω ys <;> by_cases hE' : E' a ω ys <;> simp [hE, hE']
omit [Nonempty Ω] in
theorem prob_add (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E E' : α → Ω → List Q → Prop)
    (h : ∀ a ω xs, ¬ (E a ω xs ∧ E' a ω xs)) :
    prob rep 𝒜 (fun a ω xs => E a ω xs ∨ E' a ω xs) = prob rep 𝒜 E + prob rep 𝒜 E' := by
  unfold prob
  rw [← ENNReal.add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← val_add]
  refine val_congr _ (fun a ys => ?_) _ _
  have := h a ω ys
  by_cases hE : E a ω ys <;> by_cases hE' : E' a ω ys <;> simp_all
theorem prob_ne_top (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E : α → Ω → List Q → Prop) : prob rep 𝒜 E ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one rep 𝒜 E)
theorem prob_add_not (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E : α → Ω → List Q → Prop) :
    prob rep 𝒜 E + prob rep 𝒜 (fun a ω xs => ¬ E a ω xs) = 1 := by
  rw [← prob_add rep 𝒜 E (fun a ω xs => ¬ E a ω xs) fun a ω xs h => h.2 h.1]
  unfold prob
  simp only [_root_.em, if_true, val_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
theorem toReal_not (rep : Rep Ω Q R) (𝒜 : Prog Q R α) (E : α → Ω → List Q → Prop) :
    (prob rep 𝒜 fun a ω xs => ¬ E a ω xs).toReal = 1 - (prob rep 𝒜 E).toReal := by
  have := congrArg ENNReal.toReal (prob_add_not rep 𝒜 E)
  rw [ENNReal.toReal_add (prob_ne_top _ _ _) (prob_ne_top _ _ _), ENNReal.toReal_one] at this
  linarith
/-- Draws that a game does not read change no chance. -/
theorem prob_comp {Ω' Y : Type} [Fintype Ω'] [Nonempty Ω'] (e : Ω' ≃ Ω × Y) (rep : Rep Ω Q R) (𝒜 : Prog Q R α)
    (E : α → Ω → List Q → Prop) :
    prob (fun z => rep (e z).1) 𝒜 (fun a z xs => E a (e z).1 xs) = prob rep 𝒜 E := by
  have : Nonempty Y := ⟨(e (Classical.arbitrary Ω')).2⟩
  have : Finite Y := .of_surjective (fun z => (e z).2) fun y => ⟨e.symm (Classical.arbitrary Ω, y), by simp⟩
  have : Fintype Y := Fintype.ofFinite _
  obtain ⟨G, hG⟩ : ∃ G : Ω → ℝ≥0∞, G = fun ω => val (rep ω) (fun a xs => if E a ω xs then 1 else 0) 𝒜 [] := ⟨_, rfl⟩
  have h1 : prob rep 𝒜 E = (∑ ω, G ω) / Fintype.card Ω := by rw [hG]; rfl
  have h2 : prob (fun z => rep (e z).1) 𝒜 (fun a z xs => E a (e z).1 xs) = (∑ z, G (e z).1) / Fintype.card Ω' := by
    rw [hG]; rfl
  rw [h1, h2, Fintype.sum_equiv e _ (fun y => G y.1) fun _ => rfl, Fintype.sum_prod_type, Fintype.card_congr e,
    Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Nat.cast_mul, mul_comm (Fintype.card Ω : ℝ≥0∞)]
  exact ENNReal.mul_div_mul_left _ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- On each path xs a one-to-one map sends the good draws of the game ideal to draws on which rep gives the same
answers along xs. -/
def Follows (rep ideal : Rep Ω Q R) (good : Ω → List Q → Prop) : Prop := ∀ xs, ∃ Φ : Ω → Ω, Function.Injective Φ ∧
  ∀ ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep (Φ ω) ys x = ideal ω ys x

omit [Fintype Ω] [Nonempty Ω] in
theorem sum_le_of_maps {rep ideal : Rep Ω Q R} {good : Ω → List Q → Prop} (Φ : List Q → Ω → Ω)
    (hΦ : ∀ xs, Function.Injective (Φ xs))
    (h : ∀ xs ω, good ω xs → ∀ x ys, x :: ys <:+ xs → rep (Φ xs ω) ys x = ideal ω ys x) (D : α → List Q → Prop)
    (p : Prog Q R α) (xs : List Q) (A B : Finset Ω) (hAB : ∀ zs, xs <:+ zs → ∀ ω ∈ A, good ω zs → Φ zs ω ∈ B) :
    ∑ ω ∈ A, val (ideal ω) (fun a ys => if D a ys ∧ good ω ys then 1 else 0) p xs ≤
      ∑ ω ∈ B, val (rep ω) (fun a ys => if D a ys then 1 else 0) p xs := by
  induction p generalizing xs A B with
  | ret a =>
    simp only [val]
    by_cases hD : D a xs
    · simp only [hD, true_and, if_true, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
      refine Finset.card_le_card_of_injOn (Φ xs) (fun ω hω => ?_) (hΦ xs).injOn
      have hω := Finset.mem_filter.1 (Finset.mem_coe.1 hω)
      exact Finset.mem_coe.2 (hAB xs List.suffix_rfl ω hω.1 hω.2)
    · simp [hD]
  | draw q k ih =>
    simp only [val]
    rw [sum_draw, sum_draw]
    exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b xs A B hAB
  | ask x k ih =>
    simp only [val]
    let t := A.image (fun ω => ideal ω xs x) ∪ B.image fun ω => rep ω xs x
    rw [sum_by_reply A (fun ω => ideal ω xs x) t (fun ω hω => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hω))
        fun ω y => val (ideal ω) (fun a ys => if D a ys ∧ good ω ys then 1 else 0) (k y) (x :: xs),
      sum_by_reply B (fun ω => rep ω xs x) t (fun ω hω => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hω))
        fun ω y => val (rep ω) (fun a ys => if D a ys then 1 else 0) (k y) (x :: xs)]
    refine Finset.sum_le_sum fun y _ => ih y (x :: xs) _ _ fun zs hzs ω hω hg => ?_
    have hω := Finset.mem_filter.1 hω
    exact Finset.mem_filter.2 ⟨hAB zs ((List.suffix_cons x xs).trans hzs) ω hω.1 hg, (h zs ω hg x xs hzs).trans hω.2⟩

theorem le_of_maps {rep ideal : Rep Ω Q R} {good : Ω → List Q → Prop} (h : Follows rep ideal good)
    (𝒜 : Prog Q R α) (D : α → List Q → Prop) :
    prob ideal 𝒜 (fun a ω xs => D a xs ∧ good ω xs) ≤ prob rep 𝒜 fun a _ xs => D a xs := by
  choose Φ hΦ h using h
  have := sum_le_of_maps Φ hΦ h D 𝒜 [] univ univ fun _ _ _ _ _ => Finset.mem_univ _
  refine ENNReal.div_le_div_right (le_of_eq_of_le ?_ this) _
  exact Finset.sum_congr rfl fun ω _ => val_congr _ (fun a ys => by congr) _ _
/-- Two games that follow one ideal game differ by the chance of a bad run of the ideal game at most. -/
theorem close_of_maps {rep rep' ideal : Rep Ω Q R} {good : Ω → List Q → Prop} (h : Follows rep ideal good)
    (h' : Follows rep' ideal good) (𝒜 : Prog Q R α) (D : α → List Q → Prop) :
    |(prob rep 𝒜 fun a _ xs => D a xs).toReal - (prob rep' 𝒜 fun a _ xs => D a xs).toReal| ≤
      (prob ideal 𝒜 fun _ ω xs => ¬ good ω xs).toReal := by
  have r := fun {a b : ℝ≥0∞} (hb : b ≠ ∞) (h : a ≤ b) => ENNReal.toReal_mono hb h
  have h1 := r (prob_ne_top _ _ _) (le_of_maps h 𝒜 D)
  have h2 := r (prob_ne_top _ _ _) (le_of_maps h' 𝒜 D)
  have h3 := r (prob_ne_top _ _ _) (le_of_maps h 𝒜 fun a xs => ¬ D a xs)
  have h4 := r (prob_ne_top _ _ _) (le_of_maps h' 𝒜 fun a xs => ¬ D a xs)
  rw [toReal_not rep 𝒜 fun a _ xs => D a xs] at h3
  rw [toReal_not rep' 𝒜 fun a _ xs => D a xs] at h4
  have h6 := r (ENNReal.add_ne_top.2 ⟨prob_ne_top _ _ _, prob_ne_top _ _ _⟩)
    ((prob_mono ideal 𝒜 (E := fun _ ω xs => good ω xs)
      (E' := fun a ω xs => (D a xs ∧ good ω xs) ∨ (¬ D a xs ∧ good ω xs)) fun a ω xs hg => by
        by_cases hD : D a xs
        · exact .inl ⟨hD, hg⟩
        · exact .inr ⟨hD, hg⟩).trans (prob_or_le ideal 𝒜 _ _))
  rw [ENNReal.toReal_add (prob_ne_top _ _ _) (prob_ne_top _ _ _)] at h6
  rw [toReal_not ideal 𝒜 fun _ ω xs => good ω xs, abs_le]
  constructor <;> linarith

/-- The set A holds, with each ω, all draws that give the same answers along xs. -/
def Whole (rep : Rep Ω Q R) (xs : List Q) (A : Finset Ω) : Prop :=
  ∀ ω ∈ A, ∀ ω', (∀ x ys, x :: ys <:+ xs → rep ω' ys x = rep ω ys x) → ω' ∈ A

omit [Fintype Ω] [Nonempty Ω] in
theorem sum_hits_le (rep : Rep Ω Q R) (hit : Ω → List Q → Q → Prop) (last : Ω → List Q → Prop)
    (φ : List Q → ℝ≥0∞) (cost : Q → Bool) (ε : ℝ≥0∞)
    (hstep : ∀ xs x A, Whole rep xs A →
      (#{ω ∈ A | hit ω xs x} : ℝ≥0∞) + φ (x :: xs) * #A ≤ (φ xs + (cost x).toNat * ε) * #A)
    (hlast : ∀ xs A, Whole rep xs A → (#{ω ∈ A | last ω xs} : ℝ≥0∞) ≤ φ xs * #A)
    (p : Prog Q R α) (n : ℕ) (hn : p.Calls cost n) (xs : List Q) (A : Finset Ω) (hA : Whole rep xs A) :
    ∑ ω ∈ A, val (rep ω) (fun _ zs => if last ω zs ∨ ∃ x ys, x :: ys <:+ zs ∧ hit ω ys x then 1 else 0) p xs ≤
      (#{ω ∈ A | ∃ x ys, x :: ys <:+ xs ∧ hit ω ys x} : ℝ≥0∞) + (φ xs + n * ε) * #A := by
  induction p generalizing n xs A with
  | ret a =>
    simp only [val, Finset.sum_boole]
    have h2 : (#{ω ∈ A | last ω xs ∨ ∃ x ys, x :: ys <:+ xs ∧ hit ω ys x} : ℝ≥0∞) ≤
        #{ω ∈ A | ∃ x ys, x :: ys <:+ xs ∧ hit ω ys x} + #{ω ∈ A | last ω xs} := by
      rw [Finset.filter_or, add_comm]
      exact_mod_cast Finset.card_union_le _ _
    refine (le_of_eq_of_le (by congr) h2).trans (add_le_add le_rfl ((hlast xs A hA).trans ?_))
    gcongr
    exact le_self_add
  | draw q k ih =>
    simp only [val]
    rw [sum_draw]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b n (hn b) xs A hA) _).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    simp only [val]
    let t := A.image fun ω => rep ω xs x
    have ht : ∀ ω ∈ A, rep ω xs x ∈ t := fun ω hω => Finset.mem_image_of_mem _ hω
    rw [sum_by_reply A (fun ω => rep ω xs x) t ht fun ω y => val (rep ω)
      (fun _ zs => if last ω zs ∨ ∃ x ys, x :: ys <:+ zs ∧ hit ω ys x then 1 else 0) (k y) (x :: xs)]
    have hW : ∀ y, Whole rep (x :: xs) {ω ∈ A | rep ω xs x = y} := fun y ω hω ω' he => by
      have hω := Finset.mem_filter.1 hω
      exact Finset.mem_filter.2 ⟨hA ω hω.1 ω' fun z ys hz => he z ys (hz.trans (List.suffix_cons x xs)),
        (he x xs List.suffix_rfl).trans hω.2⟩
    refine (Finset.sum_le_sum fun y _ => ih y _ (hn.2 y) (x :: xs) _ (hW y)).trans ?_
    have c1 : ∑ y ∈ t, (#{ω ∈ A | rep ω xs x = y} : ℝ≥0∞) = #A := by
      exact_mod_cast (Finset.card_eq_sum_card_fiberwise ht).symm
    have c2 : ∑ y ∈ t, (#{ω ∈ {ω ∈ A | rep ω xs x = y} | ∃ z ys, z :: ys <:+ x :: xs ∧ hit ω ys z} : ℝ≥0∞) =
        #{ω ∈ A | ∃ z ys, z :: ys <:+ x :: xs ∧ hit ω ys z} := by
      have := Finset.card_eq_sum_card_fiberwise (s := {ω ∈ A | ∃ z ys, z :: ys <:+ x :: xs ∧ hit ω ys z}) (t := t)
        (f := fun ω => rep ω xs x) fun ω hω => ht ω (Finset.mem_filter.1 hω).1
      rw [this, Nat.cast_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [Finset.filter_comm]
    have c3 : (#{ω ∈ A | ∃ z ys, z :: ys <:+ x :: xs ∧ hit ω ys z} : ℝ≥0∞) ≤
        #{ω ∈ A | ∃ z ys, z :: ys <:+ xs ∧ hit ω ys z} + #{ω ∈ A | hit ω xs x} := by
      have : {ω ∈ A | ∃ z ys, z :: ys <:+ x :: xs ∧ hit ω ys z} ⊆
          {ω ∈ A | ∃ z ys, z :: ys <:+ xs ∧ hit ω ys z} ∪ {ω ∈ A | hit ω xs x} := fun ω hω => by
        obtain ⟨hω, z, ys, hz, hh⟩ := Finset.mem_filter.1 hω
        rcases List.suffix_cons_iff.1 hz with he | hz
        · cases he
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hω, hh⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hω, z, ys, hz, hh⟩)
      exact_mod_cast (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, c1, c2]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn.1
    have e : n - (cost x).toNat = m := by omega
    rw [e, hm, Nat.cast_add]
    calc _ ≤ (#{ω ∈ A | ∃ z ys, z :: ys <:+ xs ∧ hit ω ys z} : ℝ≥0∞) +
          ((#{ω ∈ A | hit ω xs x} + φ (x :: xs) * #A) + m * ε * #A) := by
          rw [add_mul, ← add_assoc, ← add_assoc, ← add_assoc]
          gcongr
      _ ≤ _ := by
          gcongr
          refine (add_le_add (hstep xs x A hA) le_rfl).trans (le_of_eq ?_)
          ring

/-- hit is a bad event at a call, last a bad event at the end, and φ the chance that earlier calls have set aside for
events that are still to come. Each call that cost marks pays ε. -/
theorem hits_le (rep : Rep Ω Q R) (hit : Ω → List Q → Q → Prop) (last : Ω → List Q → Prop) (φ : List Q → ℝ≥0∞)
    (cost : Q → Bool) (ε : ℝ≥0∞)
    (hstep : ∀ xs x A, Whole rep xs A →
      (#{ω ∈ A | hit ω xs x} : ℝ≥0∞) + φ (x :: xs) * #A ≤ (φ xs + (cost x).toNat * ε) * #A)
    (hlast : ∀ xs A, Whole rep xs A → (#{ω ∈ A | last ω xs} : ℝ≥0∞) ≤ φ xs * #A)
    (𝒜 : Prog Q R α) (n : ℕ) (hn : 𝒜.Calls cost n) :
    prob rep 𝒜 (fun _ ω xs => last ω xs ∨ ∃ x ys, x :: ys <:+ xs ∧ hit ω ys x) ≤ φ [] + n * ε := by
  have := sum_hits_le rep hit last φ cost ε hstep hlast 𝒜 n hn [] univ fun _ _ _ _ => Finset.mem_univ _
  simp only [List.suffix_nil, reduceCtorEq, false_and, exists_false, Finset.filter_false, Finset.card_empty,
    Nat.cast_zero, zero_add, Finset.card_univ] at this
  refine ENNReal.div_le_of_le_mul (le_of_eq_of_le ?_ this)
  exact Finset.sum_congr rfl fun ω _ => val_congr _ (fun a ys => by congr) _ _

omit [Nonempty Ω] in
/-- One place of the draws, read by get and written by set. If A is closed under writes and B ω, which writes do not
move, has at most m values, then the place meets B on a share m over the size of G of A at most. -/
theorem card_meets_le [Fintype G] (get : Ω → G) (set : Ω → G → Ω) (get_set : ∀ ω g, get (set ω g) = g)
    (set_get : ∀ ω, set ω (get ω) = ω) (set_set : ∀ ω g g', set (set ω g) g' = set ω g') (A : Finset Ω)
    (hA : ∀ ω ∈ A, ∀ g, set ω g ∈ A) (B : Ω → Finset G) (hB : ∀ ω ∈ A, ∀ g, B (set ω g) = B ω) (m : ℕ)
    (hm : ∀ ω ∈ A, #(B ω) ≤ m) : (#{ω ∈ A | get ω ∈ B ω} : ℝ≥0∞) * Fintype.card G ≤ m * #A := by
  have h1 : #({ω ∈ A | get ω ∈ B ω} ×ˢ (univ : Finset G)) ≤ #(A.sigma fun ω => B ω) := by
    refine Finset.card_le_card_of_injOn (fun y => ⟨set y.1 y.2, get y.1⟩) (fun y hy => ?_) fun y _ y' _ he => ?_
    · have hy := Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hy)).1
      exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hA _ hy.1 _, by rw [hB _ hy.1]; exact hy.2⟩)
    · obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 he
      have e2 := eq_of_heq e2
      refine Prod.ext ?_ (by rw [← get_set y.1 y.2, e1, get_set])
      rw [← set_get y.1, ← set_set y.1 y.2, e1, set_set, e2, set_get]
  rw [Finset.card_product, Finset.card_univ, Finset.card_sigma] at h1
  have h2 := h1.trans (Finset.sum_le_card_nsmul A _ m hm)
  rw [smul_eq_mul, mul_comm #A] at h2
  exact_mod_cast h2
end Seed.Tree
