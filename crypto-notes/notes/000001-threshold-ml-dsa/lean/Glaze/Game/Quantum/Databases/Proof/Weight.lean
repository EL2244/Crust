import Glaze.Game.Quantum.Databases.Proof.Pair
/-! # The weight on bad pairs of databases

A pair is hit if the digests are bad or an entry of the challenges is unlucky for them. The second set counts only
entries that were not read classically. A classical read at most doubles the weight that enters the first set by its cell,
and that weight leaves the second set. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Glaze.Game.Quantum.Databases.Proof
open Classical Common Matrix Function _root_.Quantum _root_.Quantum.Extract Induct
variable {C C' T T' Q Q' X Y W ι : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] [Fintype C'] [LinearOrder C'] [Fintype W] [Inhabited W]
variable (B : List (T × Option C) → DB C Y → Prop) (U : X → W → DB C Y → Prop) (e : C' → X)

/-- The cell `c` of the outer database stands for the point `e c`. At `b = false` the cells in `L` do not count. -/
def Hit (b : Bool) (E : List (T × Option C)) (L : Finset C') (D : DB C Y) (D' : DB C' W) : Prop :=
  B E D ∨ ∃ c w, D' c = some w ∧ (b = false → c ∉ L) ∧ U (e c) w D
/-- The sum of the weights on the sets that `J` lists. -/
def weight (J : Finset Bool) (E : List (T × Option C)) (L : Finset C') (φ : (Nested S C Y C' W).Basis → ℂ) : ℝ :=
  ∑ b ∈ J, mass (pk (Hit B U e b E L) φ)
variable {B U e} {mark : C → Y → T} {n k l m m' : ℕ} {ρ ε : ℝ} {b : Bool} {E : List (T × Option C)} {L : Finset C'} {J : Finset Bool}
  {φ : (Nested S C Y C' W).Basis → ℂ}
theorem weight_nonneg : 0 ≤ weight B U e J E L φ := Finset.sum_nonneg fun _ _ => mass_nonneg _
theorem graded_steady (g : Graded mark B U n k l ρ ε) (hl : E.length ≤ l) {D' : DB C' W} (hD : size D' ≤ k) :
    Steady (Hit B U e b E L · D') n ρ := fun c D hc hn => by
  obtain ⟨P, hP, h⟩ := g.slow E c D ((Finset.univ.filter fun c => D' c ≠ none).image e) hl hc hn (Finset.card_image_le.trans hD)
  refine (Extract.share_mono fun y x => by_contra fun a => x ?_).trans hP
  exact or_congr (h y a).1 (exists₂_congr fun c' w => and_congr_right fun u => and_congr_right fun _ =>
    (h y a).2 _ (Finset.mem_image_of_mem _ (by simp [u])) w)
theorem Hit.of_drop {D : DB C Y} {D' : DB C' W} {c} (h : Hit B U e b E L D (update D' c none)) : Hit B U e b E L D D' :=
  h.imp id fun ⟨c', w, a, r⟩ => ⟨c', w, by
    by_cases x : c' = c
    · subst x; simp at a
    · rwa [update_of_ne x] at a, r⟩
theorem Hit.cases {D : DB C Y} {D' : DB C' W} (h : Hit B U e b E L D D') (c) : Hit B U e b E L D (update D' c none) ∨
    ∃ w, D' c = some w ∧ (b = false → c ∉ L) ∧ U (e c) w D := by
  rcases h with h | ⟨c', w, a, r⟩
  · exact .inl (.inl h)
  · by_cases x : c' = c
    · subst x; exact .inr ⟨w, a, r⟩
    · exact .inl (.inr ⟨c', w, by rwa [update_of_ne x], r⟩)
theorem graded_scarce (g : Graded mark B U n k l ρ ε) (D : DB C Y) (n' : ℕ) : Scarce (Hit B U e b E L D) n' ε := fun c D' hc => by
  have e₀ (w) : update (update D' c (some w)) c none = D' := by rw [update_idem, ← hc, update_eq_self]
  refine ⟨fun h w => Hit.of_drop (c := c) (by rwa [e₀]), fun nb _ => (Extract.share_mono fun w h => ?_).trans (g.rare (e c) D)⟩
  rcases h.cases c with h | ⟨w', a, -, r⟩
  · rw [e₀] at h; exact (nb h).elim
  · obtain rfl : w = w' := by simpa using a
    exact r
theorem hit_doors (D : DB C Y) (D' : DB C' W) (h : Hit B U e b E L D D') : doors (Hit B U e b E L D) D' ≤ 1 := by
  rcases h with h | ⟨c, w, a, r⟩
  · exact (doors_le ∅ fun j _ => .inl h).trans (by simp)
  · exact (doors_le {c} fun j x => .inr ⟨c, w, by rwa [update_of_ne fun y => x (by simp [y])], r⟩).trans (by simp)
theorem weight_gain [Fintype ι] {E' : ι → List (T × Option C)} {φ' : ι → (Nested S C Y C' W).Basis → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ b, √(∑ i, mass (pk (Hit B U e b (E' i) L) (φ' i))) ≤ √(mass (pk (Hit B U e b E L) φ)) + K * √(mass φ)) :
    √(∑ i, weight B U e J (E' i) L (φ' i)) ≤ √(weight B U e J E L φ) + √J.card * K * √(mass φ) := by
  unfold weight
  rw [Finset.sum_comm]
  refine (roots_sum J _ _ (fun _ => mass φ) hK (fun _ => mass_nonneg _) (fun _ => mass_nonneg _) fun b _ => h b).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _)]; ring

/-! ## Steps on the digests -/
variable {L₁ : Finset C} {H : List (C × Y)}
theorem weight_query (g : Graded mark B U n k l ρ ε) (hl : E.length ≤ l) (u : Kept m L₁ H φ) (u' : Within m' φ) (hk : m' ≤ k)
    (l₀) (f : S.X → Code C T Y R S.V) (hm : m + l₀.card ≤ n) :
    √(weight B U e J E L (onOwn (query L₁ l₀ f) *ᵥ φ)) ≤ √(weight B U e J E L φ) + √J.card * (l₀.card * (6 * √ρ)) * √(mass φ) := by
  have := weight_gain (ι := Unit) (B := B) (U := U) (e := e) (J := J) (E := E) (E' := fun _ => E) (L := L)
    (φ' := fun _ => onOwn (query L₁ l₀ f) *ᵥ φ) (K := l₀.card * (6 * √ρ)) (by positivity) fun b =>
    rows_gain (Z' := fun _ => Hit B U e b E L) (op := fun _ => query L₁ l₀ f) (by positivity) fun D => by
      by_cases x : size D ≤ k
      · simpa using steady_query L₁ (graded_steady g hl x) g.signs.1 (u D).1 l₀ f hm
      · simp [row_zero (u'.mono hk) x, pj]
  simpa using this
theorem weight_hash (g : Graded mark B U n k l ρ ε) (hl : E.length ≤ l) (u : Kept m L₁ H φ) (u' : Within m' φ) (hk : m' ≤ k)
    (c) (hm : m ≤ n) : √(∑ v, weight B U e J E L (onOwn (look L₁ c v) *ᵥ φ)) ≤
      √(weight B U e J E L φ) + √J.card * (6 * √ρ) * √(mass φ) :=
  weight_gain (by positivity) fun b => rows_gain (Z' := fun _ => Hit B U e b E L) (by positivity) fun D => by
    by_cases x : size D ≤ k
    · exact steady_look L₁ (graded_steady g hl x) g.signs.1 (u D).1 hm c
    · simp [row_zero (u'.mono hk) x, pj]
theorem weight_extract (g : Graded mark B U n k l ρ ε) (τ) :
    √(∑ v, weight B U e J ((τ, v) :: E) L (onOwn (onDB (part (first mark τ · = v))) *ᵥ φ)) ≤ √(weight B U e J E L φ) := by
  have := weight_gain (B := B) (U := U) (e := e) (J := J) (E := E) (E' := fun v => (τ, v) :: E) (L := L)
    (φ' := fun v => onOwn (onDB (part (first mark τ · = v))) *ᵥ φ) le_rfl fun b => rows_gain le_rfl fun D => by
      rw [zero_mul, add_zero]
      exact Real.sqrt_le_sqrt (label_le (first mark τ) (fun v => (Hit B U e b ((τ, v) :: E) L · D))
        (fun D₁ h => h.imp (g.found τ E D₁) id) _)
  simpa using this
theorem weight_act {m} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) :
    √(∑ i, weight B U e J E L (onOwn (onOwn (op i)) *ᵥ φ)) ≤ √(weight B U e J E L φ) := by
  have := weight_gain (B := B) (U := U) (e := e) (J := J) (E := E) (E' := fun _ => E) (L := L)
    (φ' := fun i => onOwn (onOwn (op i)) *ᵥ φ) le_rfl fun b => rows_gain (Z' := fun _ => Hit B U e b E L) le_rfl fun D => by
      simp only [pj_onOwn, sum_mass_onOwn h, zero_mul, add_zero, le_refl]
  simpa using this

/-! ## Steps on the challenges -/
theorem weight_layer (g : Graded mark B U n k l ρ ε) (l₀) (f : S.X → Code C' T' W R' S.V) :
    √(weight B U e J E L (query (S := regs S C Y) L l₀ f *ᵥ φ)) ≤
      √(weight B U e J E L φ) + √J.card * (Real.pi * √ε * √l₀.card) * √(mass φ) := by
  have := weight_gain (ι := Unit) (B := B) (U := U) (e := e) (J := J) (E := E) (E' := fun _ => E) (L := L)
    (φ' := fun _ => query (S := regs S C Y) L l₀ f *ᵥ φ) (K := Real.pi * √ε * √l₀.card) (by positivity) fun b =>
    cols_gain (F := fun _ χ => query (S := regs S C Y) L l₀ f *ᵥ χ) (by positivity) (fun _ D => col_query φ D L l₀ f) fun D => by
      simpa using deep_query (graded_scarce g D _) g.signs.2 (hit_doors D) (within_card (col D φ)) L l₀ f le_rfl
  simpa using this
theorem hit_true (L L' : Finset C') : Hit B U e true E L = Hit B U e true E L' := by funext D D'; simp [Hit]
theorem weight_read (g : Graded mark B U n k l ρ ε) (c) : √(∑ v, weight B U e {true} E (insert c L) (look L c v *ᵥ φ)) ≤
    √(weight B U e {true} E L φ + 0 * mass φ) + 3 * √ε * √(mass φ) := by
  simp only [weight, Finset.sum_singleton, hit_true (insert c L) L, zero_mul, add_zero]
  refine cols_gain (F := fun v χ => look L c v *ᵥ χ) (by positivity) (fun v D => col_look φ D L c v) fun D => ?_
  exact (enter_look L (graded_scarce g D _) g.signs.2 (within_card (col D φ)) c le_rfl).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (root_two ε) (Real.sqrt_nonneg _)))
/-- The count on one database: `x` are its sets before the read, and `y` those of the rest. -/
theorem count_le {k x₁ x₀ y₁ y₀ w : Prop} [Decidable k] (hw : ¬ w) (d₁ : y₁ → x₁) (d₀ : y₀ → x₀) (i : y₀ → y₁) (u : ¬ k → x₁ → ¬ y₁ → x₀) :
    let r : ℝ := if k then 1 else 2
    one y₁ + r * one (x₁ ∧ ¬ y₁) + (one y₀ + r * one w) ≤ one x₁ + one x₀ := by
  by_cases k : k <;> by_cases y₁ : y₁ <;> by_cases y₀ : y₀ <;> by_cases x₁ : x₁ <;> by_cases x₀ : x₀ <;> simp_all [Induct.one] <;> norm_num
theorem read_squares (g : Graded mark B U n k l ρ ε) (D : DB C Y) (c) (χ : (regs S C' W).Basis → ℂ) :
    ∑ v, mass (pj (Hit B U e true E L D) (look L c v *ᵥ χ)) + ∑ v, mass (pj (Hit B U e false E (insert c L) D) (look L c v *ᵥ χ)) ≤
      mass (pj (Hit B U e true E L D) χ) + mass (pj (Hit B U e false E L D) χ) + 5 * ε * mass χ := by
  have s₀ (D') (h : Hit B U e false E (insert c L) D D') : Hit B U e false E L D (update D' c none) := by
    rcases h.cases c with h | ⟨_, _, x, _⟩
    · exact h.imp id fun ⟨c', w, a, x, r⟩ => ⟨c', w, a, fun y z => x y (Finset.mem_insert_of_mem z), r⟩
    · exact (x rfl (Finset.mem_insert_self _ _)).elim
  have a₁ := look_squares (graded_scarce g (e := e) (b := true) (E := E) (L := L) D _) g.signs.2 (fun _ => id) (within_card χ) le_rfl L c
  have a₀ := look_squares (graded_scarce g (e := e) (b := false) (E := E) (L := L) D _) g.signs.2 (fun D' h => (s₀ D' h).of_drop)
    (within_card χ) le_rfl L c
  rw [if_pos s₀] at a₀
  have b₁ := a₁.trans (add_le_add le_rfl (show _ ≤ 5 * ε * mass χ by
    have := mul_nonneg g.signs.2 (mass_nonneg χ)
    split_ifs <;> linarith))
  refine (add_le_add b₁ a₀).trans ?_
  suffices key : ∀ D' : DB C' W, let r : ℝ := if c ∈ L then 1 else 2
      one (Hit B U e true E L D (update D' c none)) + r * one (Hit B U e true E L D D' ∧ ¬ Hit B U e true E L D (update D' c none)) +
      (one (Hit B U e false E L D (update D' c none)) +
        r * one (Hit B U e false E (insert c L) D D' ∧ ¬ Hit B U e false E L D (update D' c none))) ≤
      one (Hit B U e true E L D D') + one (Hit B U e false E L D D') by
    have := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => mul_le_mul_of_nonneg_right (key (db z)) (sq_nonneg ‖χ z‖)
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at this
    simp only [mass_pj, add_zero]
    linarith
  intro D' r
  have n₀ : ¬ (Hit B U e false E (insert c L) D D' ∧ ¬ Hit B U e false E L D (update D' c none)) := fun h => h.2 (s₀ D' h.1)
  have d₁ : Hit B U e true E L D (update D' c none) → Hit B U e true E L D D' := Hit.of_drop
  have d₀ : Hit B U e false E L D (update D' c none) → Hit B U e false E L D D' := Hit.of_drop
  have i : Hit B U e false E L D (update D' c none) → Hit B U e true E L D (update D' c none) :=
    Or.imp id fun ⟨c', w, a, _, r⟩ => ⟨c', w, a, nofun, r⟩
  have u : c ∉ L → Hit B U e true E L D D' → ¬ Hit B U e true E L D (update D' c none) → Hit B U e false E L D D' := fun x h nh => by
    rcases h.cases c with h | ⟨w, a, -, r⟩
    exacts [(nh h).elim, .inr ⟨c, w, a, fun _ => x, r⟩]
  exact count_le n₀ d₁ d₀ i u
theorem weight_squares (g : Graded mark B U n k l ρ ε) (c) : √(∑ v, weight B U e .univ E (insert c L) (look L c v *ᵥ φ)) ≤
    √(weight B U e .univ E L φ + 5 * ε * mass φ) + 0 * √(mass φ) := by
  rw [zero_mul, add_zero]
  refine Real.sqrt_le_sqrt ?_
  simp only [weight, Fintype.sum_bool, hit_true (insert c L) L, Finset.sum_add_distrib, mass_col (pk _ _), mass_col φ, col_pk, col_look,
    Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (W ⊕ W))), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun D _ => read_squares g D c _
end Glaze.Game.Quantum.Databases.Proof
