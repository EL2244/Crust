import Quantum.Textbook.Proof.Core
import Quantum.Proof.ReprogramGlueReal
/-! # One-way to hiding: the extractors, and the mean over the joint draw -/
noncomputable section
namespace Quantum.Textbook
open Classical Common Matrix Reset
open scoped ENNReal
variable {I X Y α : Type} {V : X → Type} {S : Regs}

theorem measure_keeps : ∑ o, (measure S o)ᴴ * measure S o = 1 := by
  simp only [measure, diagonal_conjTranspose, diagonal_mul_diagonal]
  ext z z'
  rw [Matrix.sum_apply]
  by_cases e : z = z'
  · subst e; simp [apply_ite star]
  · simp [diagonal_apply_ne _ e, one_apply_ne e]
theorem M_measure (o) (ψ : S.Basis → ℂ) :
    M (measure S o *ᵥ ψ) = part (fun z => (Fintype.equivFin S.Basis z).castSucc = o) ψ := by
  rw [part_eq, M, mass]
  refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
  rw [measure, mulVec_diagonal]; split_ifs <;> simp
theorem fits_atLayer {t : Tree S X V α} {q d h} (c : Fits t q d h) (i) : Fits (atLayer t i) q d h := by
  induction t generalizing q d h i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb) i
  | ask x k ih => exact ⟨c.1, fun y => ih y (c.2 y) i⟩
  | act m op k ih => exact ⟨c.1, fun o => ih o (c.2 o) i⟩
  | layer l f k ih =>
    cases i with
    | zero => exact ⟨measure_keeps, fun _ => trivial⟩
    | succ i => exact ⟨c.1, c.2.1, c.2.2.1, ih c.2.2.2 i⟩
theorem fits_atCall {t : Tree S X V α} {q d h} (c : Fits t q d h) (i) : Fits (atCall t i) q d h := by
  induction t generalizing q d h i with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb) i
  | ask x k ih =>
    cases i with
    | zero => trivial
    | succ i => exact ⟨c.1, fun y => ih y (c.2 y) i⟩
  | act m op k ih => exact ⟨c.1, fun o => ih o (c.2 o) i⟩
  | layer l f k ih => exact ⟨c.1, c.2.1, c.2.2.1, ih c.2.2.2 i⟩
/-- The output set meets B. -/
abbrev meets (B : Set X) : Set X → ℝ≥0∞ := ind fun T => (T ∩ B).Nonempty
theorem wsum_sum {ι : Type} (w : ι → ℝ≥0∞) (n : ℕ) (F : ℕ → ι → ℝ≥0∞) :
    ∑' b, w b * ∑ i ∈ Finset.range n, F i b = ∑ i ∈ Finset.range n, ∑' b, w b * F i b := by
  simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem hits_le (g : (x : X) → V x) (B : Set X) {t : Tree S X V α} {q d h} (c : Fits t q d h) (ψ) :
    hits g B t ψ ≤ ∑ i ∈ Finset.range d, frm g (meets B) (atLayer t i) ψ := by
  induction t generalizing q d h ψ with
  | ret a => exact zero_le
  | draw p k ih => simp only [hits, atLayer, frm, ← wsum_sum]; exact wsum_le fun b hb => ih b (c b hb) ψ
  | ask x k ih => exact ih _ (c.2 _) ψ
  | act m op k ih =>
    simp only [hits, atLayer, frm]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o (c.2 o) _
  | layer l f k ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' c.2.2.1
    rw [Finset.sum_range_succ', hits, add_comm]
    refine add_le_add (ih c.2.2.2 _) ?_
    simp only [atLayer, frm, M_measure, part, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ (Fintype.equivFin S.Basis z).castSucc))
    by_cases hz : ∃ u ∈ l, Hit B (f (z.1 u))
    · obtain ⟨u, hu, x, hx, k, e⟩ := id hz
      rw [meets, ind, if_pos hz, ind, if_pos ⟨x, ⟨z, rfl, u, hu, k, e⟩, hx⟩, ind, if_pos rfl, one_mul, one_mul]
    · rw [ind, if_neg hz, zero_mul]; exact zero_le
theorem lost_le (g : (x : X) → V x) (B : Set X) {t : Tree S X V α} {q d h} (c : Fits t q d h) (ψ) :
    lost g B t ψ ≤ ∑ i ∈ Finset.range h, frm g (meets B) (atCall t i) ψ := by
  induction t generalizing q d h ψ with
  | ret a => exact zero_le
  | draw p k ih => simp only [lost, atCall, frm, ← wsum_sum]; exact wsum_le fun b hb => ih b (c b hb) ψ
  | ask x k ih =>
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h from c.1)
    rw [Finset.sum_range_succ', lost, add_comm]
    exact add_le_add (ih _ (c.2 _) _) (le_of_eq (by simp [atCall, frm, meets, ind]))
  | act m op k ih =>
    simp only [lost, atCall, frm]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o (c.2 o) _
  | layer l f k ih => exact ih c.2.2.2 _

theorem meets_empty (B : Set X) : meets B ∅ = 0 := by simp [meets, ind]
theorem le_hits (g : (x : X) → V x) (B : Set X) (t : Tree S X V α) (n ψ) :
    ∑ i ∈ Finset.range n, frm g (meets B) (atLayer t i) ψ ≤ hits g B t ψ := by
  induction t generalizing n ψ with
  | ret a => simp [atLayer, frm, meets_empty]
  | draw p k ih => simp only [hits, atLayer, frm, ← wsum_sum]; exact wsum_le fun b _ => ih b n ψ
  | ask x k ih => exact ih _ n ψ
  | act m op k ih =>
    simp only [hits, atLayer, frm]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o n _
  | layer l f k ih =>
    cases n with
    | zero => exact zero_le
    | succ n =>
      rw [Finset.sum_range_succ', hits, add_comm]
      refine add_le_add ?_ (ih n _)
      simp only [atLayer, frm, M_measure, part, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.sum_eq_single (Fintype.equivFin S.Basis z).castSucc (fun o _ ho => by simp [ind, ho.symm]) (by simp),
        ← mul_assoc]
      refine mul_le_mul_left ?_ _
      unfold meets ind
      rw [if_pos rfl, mul_one]
      split_ifs with a b
      exacts [le_rfl, (b (by
        obtain ⟨x, ⟨z', e, u, hu, k, hk⟩, hx⟩ := a
        obtain rfl := (Fintype.equivFin S.Basis).injective (Fin.castSucc_injective _ e)
        exact ⟨u, hu, x, hx, k, hk⟩)).elim, zero_le, le_rfl]
theorem le_lost (g : (x : X) → V x) (B : Set X) (t : Tree S X V α) (n ψ) :
    ∑ i ∈ Finset.range n, frm g (meets B) (atCall t i) ψ ≤ lost g B t ψ := by
  induction t generalizing n ψ with
  | ret a => simp [atCall, frm, meets_empty]
  | draw p k ih => simp only [lost, atCall, frm, ← wsum_sum]; exact wsum_le fun b _ => ih b n ψ
  | ask x k ih =>
    cases n with
    | zero => exact zero_le
    | succ n =>
      rw [Finset.sum_range_succ', lost, add_comm]
      exact add_le_add (le_of_eq (by simp [atCall, frm, meets, ind])) (ih _ n _)
  | act m op k ih =>
    simp only [lost, atCall, frm]; rw [Finset.sum_comm]; exact Finset.sum_le_sum fun o _ => ih o n _
  | layer l f k ih => exact ih n _

/-- Under weights ρ on sets, where each point has weight at most μ, the two weights are at most q μ and h μ. -/
theorem weights {Ω : Type} (ρ : Ω → ℝ≥0∞) (B : Ω → Set X) (μ : ℝ≥0∞) (hμ : ∀ x, ∑' w, ρ w * ind (x ∈ B ·) w ≤ μ)
    (g : (x : X) → V x) {t : Tree S X V α} {q d h} (c : Fits t q d h) (ψ) :
    ∑' w, ρ w * hits g (B w) t ψ ≤ q * μ * M ψ ∧ ∑' w, ρ w * lost g (B w) t ψ ≤ h * μ * M ψ := by
  have swap {β : Type} (p : β → ℝ≥0∞) (F : Ω → β → ℝ≥0∞) : ∑' w, ρ w * ∑' b, p b * F w b = ∑' b, p b * ∑' w, ρ w * F w b := by
    simp only [← ENNReal.tsum_mul_left, mul_left_comm (ρ _)]; exact ENNReal.tsum_comm
  have fin {β : Type} (s : Finset β) (F : Ω → β → ℝ≥0∞) : ∑' w, ρ w * ∑ b ∈ s, F w b = ∑ b ∈ s, ∑' w, ρ w * F w b := by
    simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  induction t generalizing q d h ψ with
  | ret a => simp [hits, lost]
  | draw p k ih =>
    simp only [hits, lost, swap]
    exact ⟨(wsum_le fun b hb => (ih b (c b hb) ψ).1).trans (psum_const p _).le,
      (wsum_le fun b hb => (ih b (c b hb) ψ).2).trans (psum_const p _).le⟩
  | ask x k ih =>
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ h from c.1)
    refine ⟨(ih _ (c.2 _) ψ).1, ?_⟩
    simp only [lost, wsum_add, ← mul_assoc, ENNReal.tsum_mul_right]
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, add_comm]
    exact add_le_add (ih _ (c.2 _) ψ).2 (mul_le_mul_left (hμ x) _)
  | act m op k ih =>
    simp only [hits, lost, fin]; simp only [← M_op c.1 ψ, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun o _ => (ih o (c.2 o) _).1, Finset.sum_le_sum fun o _ => (ih o (c.2 o) _).2⟩
  | layer l f k ih =>
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le c.2.1
    have r := ih c.2.2.2 (shift l (fun x => val g (f x)) ψ)
    rw [M_shift, Nat.add_sub_cancel_left] at r
    refine ⟨?_, r.2⟩
    simp only [hits, wsum_add]
    rw [Nat.cast_add, add_mul, add_mul]
    refine add_le_add ?_ r.1
    have one (y : S.X) : ∑' w, ρ w * ind (fun w => Hit (B w) (f y)) w ≤ μ := by
      cases e : f y with
      | ask x k => exact le_trans (wsum_le fun w _ => by
          unfold ind; split_ifs with a b
          exacts [le_rfl, (b (by obtain ⟨_, hx, _, e⟩ := a; cases e; exact hx)).elim, zero_le, le_rfl]) (hμ x)
      | _ => simp [ind, Hit]
    have e : M ψ = ∑ z, .ofReal (‖ψ z‖ ^ 2) := ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _
    simp only [part, fin]; simp only [e, Finset.mul_sum, ← mul_assoc, ENNReal.tsum_mul_right]
    refine Finset.sum_le_sum fun z _ => mul_le_mul_left ?_ _
    refine (wsum_le (B := fun w => ∑ u ∈ l, ind (fun w => Hit (B w) (f (z.1 u))) w) fun w _ => ?_).trans ?_
    · unfold ind; split_ifs with a
      · obtain ⟨u, hu, a⟩ := a
        exact le_trans (by rw [if_pos a]) (Finset.single_le_sum (f := fun u => if Hit (B w) (f (z.1 u)) then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) hu)
      · exact zero_le
    · rw [fin]; exact (Finset.sum_le_sum fun u _ => one _).trans (by simp)

variable (D : Pair I X Y)
/-- The probability as a sum over the draw. -/
def Pair.sum (b : Bool) (A : Alg I X Y α) (E : D.Ω → α → Prop) : ℝ≥0∞ :=
  ∑' w, D.ω w * frm (V := fun _ => Y) (D.F b w) (ind (E w)) (A.tree (D.z w)) A.start
theorem M_start {A : Alg I X Y α} {q d h} (c : Queries A q d h) : M A.start = 1 := by rw [M, c.1, ENNReal.ofReal_one]
theorem Pair.pr_eq {A : Alg I X Y α} {q d h} (c : Queries A q d h) (b E) : D.pr b A.shadow E = (D.sum b A E).toReal := by
  rw [Pair.pr, Textbook.pr_eq, avg_bind]
  refine congrArg _ (tsum_congr fun w => congrArg _ ?_)
  rw [avg_map, ← frm_eq _ _ (c.2 _), M_start c, mul_one]; rfl
theorem Pair.sum_ne_top {A : Alg I X Y α} {q d h} (c : Queries A q d h) (b E) : D.sum b A E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((wsum_le fun _ _ => (frm_le _ (ind_le _) (c.2 _) _).trans (M_start c).le).trans
    (psum_const _ _).le)
theorem limit {x y z d : ℝ} (hz : 0 ≤ z) (h : ∀ c > 0, x ≤ y + (c + d) * z) : x ≤ y + d * z :=
  le_of_forall_pos_le_add fun η hη => by
    have := h (η / (z + 1)) (by positivity)
    have e : η / (z + 1) * z ≤ η := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
/-- Bounds on the two weights give both forms of closeness. -/
theorem close_of {A : Alg I X Y α} {q d h} (c : Queries A q d h) (E) {W e : ℝ} (hW : 0 ≤ W) (he : 0 ≤ e)
    (h1 : ∑' w, D.ω w * hits (V := fun _ => Y) (D.F false w) (D.S w) (A.tree (D.z w)) A.start ≤ .ofReal W)
    (h2 : ∑' w, D.ω w * lost (V := fun _ => Y) (D.F false w) (D.S w) (A.tree (D.z w)) A.start ≤ .ofReal e) :
    Close (D.pr true A.shadow E) (D.pr false A.shadow E) (2 * √(d * W)) e := by
  have key {K L a b a' b' : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
      (leaf : Leaf A.S (.ofReal K) (.ofReal L) (.ofReal a) (.ofReal b) (.ofReal a') (.ofReal b')) (s : Bool) :
      D.pr s A.shadow E + (a + b) ≤ K * (D.pr (!s) A.shadow E + e) + (a' + b') + d * (4 * L * W) := by
    refine limit (by positivity) fun x hx => ?_
    have all := wsum_le (w := D.ω) fun w _ =>
      core (V := fun _ => Y) leaf (D.F · w) (D.agree w) (ind_le (E w)) s (A.tree (D.z w)) A.start A.start x hx (c.2 _)
    simp only [Bool.cond_self, sub_self, mass_zero, mul_zero, ENNReal.ofReal_zero, zero_add, M_start c, mul_one, wsum_add,
      wsum_mul, psum_const] at all
    have p0 : 0 ≤ D.pr (!s) A.shadow E := pr_nonneg _ _
    have p1 : 0 ≤ D.pr s A.shadow E := pr_nonneg _ _
    have u (s) : D.sum s A E = .ofReal (D.pr s A.shadow E) := by rw [D.pr_eq c, ENNReal.ofReal_toReal (D.sum_ne_top c s E)]
    have all' : D.sum s A E + (.ofReal a + .ofReal b) ≤ .ofReal K * (D.sum (!s) A E + .ofReal e) + (.ofReal a' + .ofReal b') +
        .ofReal L * (.ofReal (4 * (x + d)) * .ofReal W) := all.trans (by unfold Pair.sum; gcongr)
    rw [u, u] at all'
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add] at all'
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 all').trans (le_of_eq (by ring))
  have r : √(4 * (d * W)) = 2 * √(d * W) := by
    rw [Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]
  have root (s : Bool) : √(D.pr s A.shadow E) ≤ √(D.pr (!s) A.shadow E + e) + 2 * √(d * W) := by
    rw [← r]
    refine sqrt_le_of_linear (add_nonneg (pr_nonneg _ _) he) (by positivity) fun t ht => ?_
    have := key (K := 1 + t) (L := 1 + 1 / t) (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl
      (by simpa only [ENNReal.ofReal_zero] using leaf_root ht) s
    linarith
  have add (s : Bool) : D.pr s A.shadow E - D.pr (!s) A.shadow E ≤ 2 * √(d * W) + e := by
    have := le_of_all_t (a := D.pr s A.shadow E - D.pr (!s) A.shadow E - e) (u := 1) (v := d * W) zero_le_one (by positivity)
      fun t ht => by
        have := key (K := 1) (L := 1 / (4 * t)) (b := 1 / 2) (a' := 1 / 2 + t / 2) (b' := t / 2) zero_le_one (by positivity) le_rfl (by norm_num) (by positivity) (by positivity)
          (by simpa only [ENNReal.ofReal_zero, ENNReal.ofReal_one] using leaf_add ht) s
        have e : d * (4 * (1 / (4 * t)) * W) = d * W / t := by field_simp
        linarith
    rw [one_mul] at this; linarith
  exact ⟨abs_sub_le_iff.2 ⟨add true, add false⟩, root true, root false⟩

theorem extractor_sum (A : Alg I X Y α) (stop) (n : ℕ) {q d h} (c : Queries (extractor A stop n) q d h) :
    ∑' w, D.ω w * ∑ i ∈ Finset.range n, frm (V := fun _ => Y) (D.F false w) (meets (D.S w)) (stop (A.tree (D.z w)) i) A.start =
      .ofReal (n * D.guess (extractor A stop n)) := by
  rw [Pair.guess, D.pr_eq c, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_toReal (D.sum_ne_top c _ _),
    ENNReal.ofReal_natCast, Pair.sum, ← wsum_mul]
  refine tsum_congr fun w => congrArg _ ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [extractor, frm, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.add_sub_cancel, ← Finset.mul_sum]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, Finset.sum_range]; rfl
theorem oneWayToHiding : OneWayToHiding := fun I X Y α A q d h c => by
  have cB : Queries (extractor A atLayer d) q d h := ⟨c.1, fun z i _ => fits_atLayer (c.2 z) i⟩
  have cC : Queries (extractor A atCall h) q d h := ⟨c.1, fun z i _ => fits_atCall (c.2 z) i⟩
  refine ⟨cB, cC, fun D E => ?_⟩
  have g (B) : 0 ≤ D.guess B := pr_nonneg _ _
  have := close_of D c E (mul_nonneg (Nat.cast_nonneg d) (g _)) (mul_nonneg (Nat.cast_nonneg h) (g _))
    ((wsum_le fun w _ => hits_le _ _ (c.2 _) _).trans (extractor_sum D A _ d cB).le)
    ((wsum_le fun w _ => lost_le _ _ (c.2 _) _).trans (extractor_sum D A _ h cC).le)
  rwa [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (Nat.cast_nonneg d), ← mul_assoc] at this

theorem hidden : Hiding := fun I X Y α A q d h D μ E hμ c hid => by
  let ρ (k : I × (X → Y)) (w : D.Ω) : ℝ≥0∞ := D.ω w * ind (fun w => D.z w = k.1 ∧ D.F false w = k.2) w
  have split (G : I → (X → Y) → D.Ω → ℝ≥0∞) : ∑' w, D.ω w * G (D.z w) (D.F false w) w = ∑' k, ∑' w, ρ k w * G k.1 k.2 w := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun w => ?_
    rw [tsum_eq_single (D.z w, D.F false w) fun k hk => by
      simp only [ρ, ind]; rw [if_neg fun e => hk (Prod.ext e.1.symm e.2.symm), mul_zero, zero_mul]]
    simp [ρ, ind]
  have all : ∑' k, ∑' w, ρ k w = 1 := by simpa using (split fun _ _ _ => 1).symm
  have each (k : I × (X → Y)) (x) : ∑' w, ρ k w * ind (x ∈ D.S ·) w ≤ .ofReal μ * ∑' w, ρ k w := by
    have := ENNReal.ofReal_le_ofReal (hid k.1 k.2 x)
    rw [ENNReal.ofReal_mul hμ, pr_eq, pr_eq, ENNReal.ofReal_toReal (avg_ne_top _ _), ENNReal.ofReal_toReal (avg_ne_top _ _)] at this
    refine le_trans (le_of_eq (tsum_congr fun w => ?_)) this
    by_cases a : D.z w = k.1 ∧ D.F false w = k.2 <;> by_cases b : x ∈ D.S w <;> simp [ρ, ind, a, b]
  have fin (n : ℕ) : ∑' k, n * (.ofReal μ * ∑' w, ρ k w) * M A.start ≤ .ofReal (n * μ) := by
    simp only [M_start c, mul_one, ENNReal.tsum_mul_left, all]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  have h1 := (split fun z H w => hits (V := fun _ => Y) H (D.S w) (A.tree z) A.start).trans_le
    ((ENNReal.tsum_le_tsum fun k => (weights _ _ _ (each k) _ (c.2 _) _).1).trans (fin q))
  have h2 := (split fun z H w => lost (V := fun _ => Y) H (D.S w) (A.tree z) A.start).trans_le
    ((ENNReal.tsum_le_tsum fun k => (weights _ _ _ (each k) _ (c.2 _) _).2).trans (fin h))
  obtain ⟨cB, cC, -⟩ := oneWayToHiding I X Y α A q d h c
  refine ⟨by rw [mul_assoc (d : ℝ)]; exact close_of D c E (by positivity) (by positivity) h1 h2,
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  · rw [← extractor_sum D A _ d cB]; exact (wsum_le fun w _ => le_hits _ _ _ _ _).trans h1
  · rw [← extractor_sum D A _ h cC]; exact (wsum_le fun w _ => le_lost _ _ _ _ _).trans h2
end Quantum.Textbook
