import Quantum.Extract.Proof.DeepFlow
import Quantum.Extract.Proof.PointsTop
import Quantum.Extract.Proof.PointsShape
import Quantum.Extract.Proof.UnreadCells
/-! # Bounds with depth

swap is a quarter turn after a change of sign, so a layer of k slots gains π sqrt(k μ κ) and not k times a constant. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function Textbook Reset Induct
variable {C T Q Y α σ : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]

def sign (L : Finset C) (D : DB C Y) : ℝ := ∏ c, if c ∉ L ∧ D c = none then -1 else 1
theorem norm_sign (L : Finset C) (D : DB C Y) : ‖(sign L D : ℂ)‖ = 1 := by
  rw [Complex.norm_real, sign, norm_prod]
  exact Finset.prod_eq_one fun c _ => by split_ifs <;> simp
theorem turn_entry (L : Finset C) (D E : DB C Y) :
    turn L D E = ((∏ c, Compressed.entry Lᶜ (Real.pi / 2) c (D c) (E c) : ℝ) : ℂ) * sign L E := by
  rw [turn, sign, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases h : c ∈ L
  · by_cases e : D c = E c <;> simp [Compressed.entry, h, e]
  · rcases a : D c with _ | u <;> rcases b : E c with _ | v <;> simp [Compressed.entry, h, Compressed.rot, Compressed.cell, swap]
    split_ifs <;> simp
/-- The number of cells whose removal takes D out of the set. -/
def doors (B : DB C Y → Prop) (D : DB C Y) : ℕ := (Finset.univ.filter fun j => ¬ B (update D j none)).card
theorem doors_le {B : DB C Y → Prop} {D : DB C Y} (s : Finset C) (h : ∀ j ∉ s, B (update D j none)) : doors B D ≤ s.card :=
  Finset.card_le_card fun j hj => by_contra fun n => (Finset.mem_filter.1 hj).2 (h j n)
/-- Outside the cells that turn, each database has at most m entries. -/
def Off (L : Finset C) (m : ℕ) (φ : (regs S C Y).Basis → ℂ) : Prop :=
  ∀ z, φ z ≠ 0 → (L.filter fun c => db z c ≠ none).card ≤ m
variable {B : DB C Y → Prop} {n m κ : ℕ} {μ : ℝ} {L : Finset C} {φ : (regs S C Y).Basis → ℂ}
theorem Off.turn (h : Off L m φ) : Off L m (onDB (turn L) *ᵥ φ) := fun z hz => by
  rw [onDB_mulVec] at hz
  obtain ⟨D, -, hD⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  refine le_trans (le_of_eq (congrArg _ (Finset.filter_congr fun c hc => ?_))) (h _ (right_ne_zero_of_mul hD))
  have := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hD) c (Finset.mem_univ c)
  rw [if_pos hc] at this
  rw [db_mk, by_contra (p := db z c = D c) fun n => this (if_neg n)]
theorem turn_gain (sc : Scarce B n μ) (hμ : 0 ≤ μ) (row : ∀ D, B D → doors B D ≤ κ)
    (h : Off L m φ) (hm : m + Lᶜ.card ≤ n) : √(mass (pj B (onDB (turn L) *ᵥ φ))) ≤
      √(mass (pj B φ)) + √(μ * κ) * √Lᶜ.card * (Real.pi / 2) * √(mass φ) := by
  have up : ∀ (D : DB C Y) j u, @update C (fun _ => Option Y) (fun a b => propDecidable (a = b)) D j u = update D j u :=
    fun D j u => by congr!
  have am (D : DB C Y) : Compressed.DB.AtMost D n ↔ size D ≤ n := by
    rw [Compressed.DB.AtMost, size, ← Finset.coe_filter_univ, Set.encard_coe_eq_coe_finsetCard]; norm_cast
  have bil := Compressed.bil_of B n hμ (Nat.cast_nonneg κ) (fun E j hj nb ⟨u, hu⟩ => by
      have := (sc j E hj).2 nb (by
        have e : update (update E j (some u)) j none = E := by rw [update_idem, ← hj, update_eq_self]
        rw [am, Compressed.DB.put, up] at hu
        exact e ▸ (size_drop _ j).1.trans hu)
      rw [share_eq] at this
      simpa only [Compressed.DB.put, up] using this)
    fun D b => by simp only [Compressed.DB.drop, up]; exact_mod_cast row D b
  set c := √(μ * κ) * √Lᶜ.card * (Real.pi / 2)
  have hc : 0 ≤ c := by positivity
  have one (b : S.Basis) : √(∑ D, ‖pj B (onDB (turn L) *ᵥ φ) (mk b D)‖ ^ 2) ≤
      √(∑ D, ‖pj B φ (mk b D)‖ ^ 2) + √(c ^ 2 * ∑ D, ‖φ (mk b D)‖ ^ 2) := by
    have := Compressed.spin_gain B n (Real.sqrt_nonneg _) bil (fun E j u hj a => by
      rw [Compressed.DB.put, up]; exact (sc j E hj).1 a u) Lᶜ (fun E => sign L E * φ (mk b E)) fun E hE D hD => (am D).2 (by
        refine le_trans (Finset.card_le_card (t := (L.filter fun c => E c ≠ none) ∪ Lᶜ) fun c x => ?_)
          ((Finset.card_union_le _ _).trans ((Nat.add_le_add_right (h _ (right_ne_zero_of_mul hE)) _).trans hm))
        by_cases k : c ∈ L
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨k, hD c (by simpa using k) ▸ (Finset.mem_filter.1 x).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_compl.2 k))
    simp only [norm_mul, norm_sign, one_mul] at this
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc,
      show c * √(∑ D, ‖φ (mk b D)‖ ^ 2) = √(μ * κ) * √Lᶜ.card * √(∑ D, ‖φ (mk b D)‖ ^ 2) * (Real.pi / 2) by simp only [c]; ring]
    have e1 (D : DB C Y) : ‖pj B (onDB (turn L) *ᵥ φ) (mk b D)‖ ^ 2 =
        if B D then ‖Compressed.spin Lᶜ (Real.pi / 2) (fun E => sign L E * φ (mk b E)) D‖ ^ 2 else 0 := by
      rw [pj_apply, db_mk, onDB_mulVec, Compressed.spin]
      split_ifs
      · simp only [db_mk, own_mk, turn_entry, mul_assoc]; congr!
      · simp
    have e2 (D : DB C Y) : ‖pj B φ (mk b D)‖ ^ 2 = if B D then ‖φ (mk b D)‖ ^ 2 else 0 := by
      rw [pj_apply, db_mk]; split_ifs <;> simp
    simp only [e1, e2]
    convert this
  rw [mass_eq, mass_eq, mass_eq]
  refine (sqrt_sum_le_of_sqrt_le _ _ _ _ (fun _ _ => by positivity) (fun _ _ => by positivity) fun b _ => one b).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
theorem deep_query (sc : Scarce B n μ) (hμ : 0 ≤ μ) (row : ∀ D, B D → doors B D ≤ κ)
    (u : Within m φ) (L) (l : Finset (Fin S.K)) (f : S.X → Code C T Y R S.V) (hm : m + l.card ≤ n) :
    √(mass (pj B (query L l f *ᵥ φ))) ≤ √(mass (pj B φ)) + Real.pi * √(μ * κ) * √l.card * √(mass φ) := by
  set c := Real.pi * √(μ * κ) * √l.card
  have hc : 0 ≤ c := by positivity
  have one (x : Fin S.K → S.X) : √(mass (at_ x (pj B (query L l f *ᵥ φ)))) ≤ √(mass (at_ x (pj B φ))) + √(c ^ 2 * mass (at_ x φ)) := by
    set L' := L ∪ (queried l f x)ᶜ
    have few : L'ᶜ.card ≤ l.card := by
      refine (Finset.card_le_card (t := l.biUnion fun i => Finset.univ.filter fun c => ∃ k, f (x i) = .ask (.hash c) k) fun c hc => ?_).trans
        ((Finset.card_biUnion_le_card_mul _ _ 1 fun i _ => Finset.card_le_one.2 fun a ha b hb => ?_).trans_eq (mul_one _))
      · simpa [queried] using not_not.1 fun n => Finset.mem_compl.1 hc (Finset.mem_union_right _ (Finset.mem_compl.2 n))
      · obtain ⟨k, e⟩ := (Finset.mem_filter.1 ha).2
        obtain ⟨k', e'⟩ := (Finset.mem_filter.1 hb).2
        rw [e] at e'; cases e'; rfl
    have o1 : Off L' m (at_ x φ) := fun z hz => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (u.at x z hz)
    have o2 : Off L' m (adds l f *ᵥ (onDB (turn L') *ᵥ at_ x φ)) := fun z hz => by
      rw [adds_mulVec] at hz; exact o1.turn (back l f z) hz
    have g1 := turn_gain sc hμ row o1 (by omega)
    have g2 := turn_gain sc hμ row o2 (by omega)
    rw [pj_adds, mass_adds, mass_adds, mass_turn] at g2
    rw [pj, pj, at_onDB, at_onDB, at_query, («local» C T Q Y Unit R S).1 L l f x (at_ x φ) (fun z hz => by_contra fun n => hz (if_neg n)),
      query_mulVec, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    have : √(μ * κ) * √L'ᶜ.card * √(mass (at_ x φ)) ≤ √(μ * κ) * √l.card * √(mass (at_ x φ)) := by gcongr
    have := mul_le_mul_of_nonneg_left this Real.pi_pos.le
    unfold pj at g1 g2; simp only [c]; linarith
  rw [mass_at, mass_at (pj B φ), mass_at φ]
  refine (sqrt_sum_le_of_sqrt_le _ _ _ _ (fun _ _ => mass_nonneg _) (fun _ _ => mul_nonneg (sq_nonneg _) (mass_nonneg _))
    fun x _ => one x).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
theorem root_step (q d k : ℕ) : √(k : ℝ) + √(d * q) ≤ √((d + 1 : ℕ) * (q + k : ℕ)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have a := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  have b := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  have e := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  rw [Real.sqrt_mul (Nat.cast_nonneg d)]; push_cast
  nlinarith [sq_nonneg (√(q : ℝ) - √d * √k)]
theorem deep_route {mark : C → Y → T} {B V l a Φ b a' b'} (w : Route S R mark B V n l a Φ b a' b') (hμ : 0 ≤ μ)
    (sc : ∀ E : List (T × Option C), E.length ≤ l → Scarce (B E) n μ)
    (row : ∀ E D, B E D → doors (B E) D ≤ κ) :
    Route S R mark B V n l (fun k => Real.pi * √(μ * κ) * √k) (fun q d => Real.pi * √(μ * κ) * √(d * q)) (2 * √(2 * μ)) 0 0 :=
  ⟨⟨fun _ _ => by positivity, by positivity, le_rfl, le_rfl⟩,
    fun q d k => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (root_step q d k) (by positivity), w.start, w.leaf, w.found,
    fun E L l₀ f φ m hl u hm => by rw [ite_self, mul_zero, add_zero]; exact deep_query (sc E hl) hμ (row E) u L l₀ f hm,
    fun E L c φ m hl u hm => by rw [ite_self, add_zero]; exact enter_look L (sc E hl) hμ u c (by omega)⟩
theorem avoids : Avoids := by
  intro C T Q Y α σ R S _ _ _ _ mark t ψ o j q d h l q₁ h₁ host s one fits aft still rel ε hε rare
  let B (E : List (T × Option C)) (D : DB C Y) : Prop :=
    (∃ e ∈ E, ∃ c, e.2 = some c ∧ rel c e.1) ∨ ∃ c y, D c = some y ∧ rel c (mark c y)
  have sc (E) : Scarce (B E) (q + h) ε := fun c D hD => by
    refine ⟨fun b y => b.imp id fun ⟨c', y', a, r⟩ => ⟨c', y', by rw [update_of_ne (fun e => by rw [e, hD] at a; cases a), a], r⟩,
      fun nb _ => (Extract.share_mono fun y b => ?_).trans (rare c)⟩
    · rcases b with b | ⟨c', y', a, r⟩
      · exact (nb (.inl b)).elim
      · by_cases e : c' = c
        · subst e; obtain rfl : y = y' := by simpa using a
          exact r
        · rw [update_of_ne e] at a; exact (nb (.inr ⟨c', y', a, r⟩)).elim
  have w : Route S R mark B (fun E _ => ∃ e ∈ E, ∃ c, e.2 = some c ∧ rel c e.1) (q + h) l (· * (2 * √(2 * ε))) (fun q _ => q * (2 * √(2 * ε)))
      (2 * √(2 * ε)) 0 0 :=
    ⟨⟨fun _ _ => by positivity, by positivity, le_rfl, le_rfl⟩, fun _ _ _ => le_of_eq (by push_cast; ring), by simp [B], fun E H D v _ => .inl v,
      fun τ E D b => b.elim (fun ⟨e, he, c, a, r⟩ => (List.mem_cons.1 he).elim
        (fun x => by subst x; obtain ⟨y, u, v⟩ := first_spec a; exact .inr ⟨c, y, u, v ▸ r⟩) fun x => .inl ⟨e, x, c, a, r⟩) .inr,
      fun E L l₀ f φ m _ u hm => by rw [ite_self, mul_zero, add_zero]; exact enter_query L (sc E) hε u l₀ f hm,
      fun E L c φ m _ u hm => by rw [ite_self, add_zero]; exact enter_look L (sc E) hε u c (by omega)⟩
  have row (E) (D : DB C Y) (b : B E D) : doors (B E) D ≤ 1 := by
    rcases b with b | ⟨c, y, a, r⟩
    · exact (doors_le ∅ fun j _ => .inl b).trans (by simp)
    · exact (doors_le {c} fun j n => .inr ⟨c, y, by rwa [update_of_ne fun e => n (by simp [e])], r⟩).trans (by simp)
  have w' := deep_route w hε (κ := 1) (fun E _ => sc E) row
  refine ⟨(route_le w s one fits aft still).trans (le_of_eq ?_), (route_le w' s one fits aft still).trans (le_of_eq ?_)⟩
  · have := Real.sq_sqrt (show 0 ≤ 2 * ε by linarith)
    calc _ = 4 * (q + h) ^ 2 * √(2 * ε) ^ 2 := by ring
      _ = _ := by rw [this]; ring
  · rw [Nat.cast_one, mul_one, Real.sqrt_mul zero_le_two]
    calc _ = (Real.pi * √(d * q) + 2 * √2 * h) ^ 2 * √ε ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hε]
theorem bindingDeep : BindingDeep := by
  intro C T Q Y α σ R S _ _ _ _ mark t ψ o j q d h l q₁ h₁ host s one fits aft still γ γ' rare apart
  have h1 := rare.1; have h2 := apart.1
  set μ : ℝ := ((q + h : ℕ) : ℝ) * γ' + l * γ
  have hμ : 0 ≤ μ := by positivity
  have sc (E : List (T × Option C)) (hl : E.length ≤ l) := scarce mark rare apart E (q + h) l hl
  have w : Route S R mark (Bad mark) (Missed mark) (q + h) l (· * (2 * √(2 * μ))) (fun q _ => q * (2 * √(2 * μ))) (2 * √(2 * μ)) 0 0 :=
    ⟨⟨fun _ _ => by positivity, by positivity, le_rfl, le_rfl⟩, fun _ _ _ => le_of_eq (by push_cast; ring), by simp [Bad],
      fun E H D ⟨e, he, v, hv, a, b⟩ hd => .inr ⟨e, he, v.1, v.2, hd v hv, a, b⟩, fun τ E D => bad_extract mark,
      fun E L l₀ f φ m hl u hm => by rw [ite_self, mul_zero, add_zero]; exact enter_query L (sc E hl) hμ u l₀ f hm,
      fun E L c φ m hl u hm => by rw [ite_self, add_zero]; exact enter_look L (sc E hl) hμ u c (by omega)⟩
  have row (E) (D : DB C Y) (b : Bad mark E D) : doors (Bad mark E) D ≤ 2 := by
    rcases b with ⟨c, y, c', y', n, a, a', e⟩ | ⟨e, he, c, y, a, r⟩
    · exact (doors_le {c, c'} fun j k => .inl ⟨c, y, c', y', n, by rwa [update_of_ne fun e => k (by simp [e])],
        by rwa [update_of_ne fun e => k (by simp [e])], e⟩).trans Finset.card_le_two
    · exact (doors_le {c} fun j n => .inr ⟨e, he, c, y, by rwa [update_of_ne fun e => n (by simp [e])], r⟩).trans (by simp)
  refine (route_le (deep_route w hμ sc row) s one fits aft still).trans (le_of_eq ?_)
  rw [Nat.cast_ofNat, Real.sqrt_mul hμ, Real.sqrt_mul zero_le_two, mul_assoc 2 (d : ℝ), Real.sqrt_mul zero_le_two]
  calc _ = (Real.pi * (√2 * √(d * q)) + 2 * √2 * h) ^ 2 * √μ ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hμ]; simp only [μ]; push_cast; ring
end Quantum.Extract
