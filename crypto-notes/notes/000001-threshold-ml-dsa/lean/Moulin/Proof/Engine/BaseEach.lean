import Moulin.Proof.Engine.BaseEachLaw
open Common Common.Coin Moulin.Base
noncomputable section
namespace Moulin.Engine
open Classical Finset
open scoped ENNReal
variable {Q' Q₂ ι κ β γ σ : Type} {R : Q' → Type} {R₂ : Q₂ → Type} {G : Setup} (a : (x : Q') → PMF (R x))
attribute [local irreducible] poly co In

theorem lawOf_each (n : ℕ) (f : Fin n → Coin.Prog Q' R β) (v : Fin n → β) : lawOf a (each n f) v = ∏ i, lawOf a (f i) (v i) := by
  rw [Base.lawOf_each_eq, Base.each_apply]
theorem lawOf_family [Fintype ι] (p : ι → Coin.Prog Q' R β) (v : ι → β) : lawOf a (family p) v = ∏ i, lawOf a (p i) (v i) :=
  Base.lawOf_family_apply a p v
theorem lawOf_each_congr (a' : (x : Q₂) → PMF (R₂ x)) {n : ℕ} {f : Fin n → Coin.Prog Q' R β} {f' : Fin n → Coin.Prog Q₂ R₂ β}
    (h : ∀ i, lawOf a (f i) = lawOf a' (f' i)) : lawOf a (each n f) = lawOf a' (each n f') := by
  rw [Base.lawOf_each_eq, Base.lawOf_each_eq]; simp only [h]
theorem lawOf_family_congr [Fintype ι] (a' : (x : Q₂) → PMF (R₂ x)) {p : ι → Coin.Prog Q' R β} {p' : ι → Coin.Prog Q₂ R₂ β}
    (h : ∀ i, lawOf a (p i) = lawOf a' (p' i)) : lawOf a (family p) = lawOf a' (family p') :=
  PMF.ext fun v => by rw [lawOf_family, lawOf_family]; simp only [h]
theorem lawOf_elt_congr (a' : (x : Q₂) → PMF (R₂ x)) (d : ℕ) {p : Coin.Prog Q' R ℤ} {p' : Coin.Prog Q₂ R₂ ℤ}
    (h : lawOf a p = lawOf a' p') : lawOf a (elt d p) = lawOf a' (elt d p') := by
  rw [elt, elt, lawOf_map, lawOf_map, lawOf_each_congr a a' fun _ => h]
theorem lawOf_each_family (n : ℕ) (f : Fin n → Coin.Prog Q' R β) : lawOf a (each n f) = lawOf a (family f) :=
  PMF.ext fun v => by rw [lawOf_each, lawOf_family]
theorem mem_support_family [Fintype ι] {p : ι → Coin.Prog Q' R β} {v : ι → β} :
    v ∈ (lawOf a (family p)).support ↔ ∀ i, v i ∈ (lawOf a (p i)).support := by
  simp only [PMF.mem_support_iff, lawOf_family, ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists]
theorem mean_family_prod [Fintype ι] (p : ι → Coin.Prog Q' R β) (g : ι → β → ℝ≥0∞) :
    mean (lawOf a (family p)) (fun v => ∏ i, g i (v i)) = ∏ i, mean (lawOf a (p i)) (g i) := by
  rw [Base.lawOf_family_eq, mean_map]
  have h1 : ∀ w : Fin (Fintype.card ι) → β, ∏ i, g i (w (Fintype.equivFin ι i)) =
      ∏ k, g ((Fintype.equivFin ι).symm k) (w k) := fun w => Fintype.prod_equiv (Fintype.equivFin ι) _ _ fun i => by simp
  simp only [Function.comp_apply, h1, Base.mean_each_prod]
  exact Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ fun k => rfl
theorem lawOf_family_eval [Fintype ι] (p : ι → Coin.Prog Q' R β) (i : ι) : (lawOf a (family p)).map (· i) = lawOf a (p i) := by
  refine ext_mean fun g => ?_
  rw [mean_map]
  have h1 : ∀ v : ι → β, g (v i) = ∏ j, (if j = i then g else fun _ => 1) (v j) := fun v => by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
  simp only [h1, mean_family_prod]
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
theorem lawOf_family_map [Fintype ι] (f : ι → β → γ) (p : ι → Coin.Prog Q' R β) :
    lawOf a (family fun i => f i <$> p i) = (lawOf a (family p)).map fun v i => f i (v i) := by
  rw [Base.lawOf_family_eq, Base.lawOf_family_eq]
  simp only [lawOf_map, ← PMF.monad_map_eq_map, Base.each_map, Functor.map_map]
  congr 1; funext w i; simp
theorem lawOf_family_bind [Fintype ι] (p : ι → Coin.Prog Q' R β) (f : ι → β → Coin.Prog Q' R γ) :
    lawOf a (family fun i => p i >>= f i) = lawOf a (family p >>= fun v => family fun i => f i (v i)) := by
  rw [lawOf_bind, Base.lawOf_family_eq, Base.lawOf_family_eq]
  simp only [lawOf_bind, Base.each_bind, Base.lawOf_family_eq, PMF.map_bind, PMF.bind_map]
  congr 1; funext w
  simp [Function.comp_def]
theorem lawOf_family_update [Fintype ι] (p : ι → Coin.Prog Q' R β) (i : ι) :
    lawOf a (family p) = lawOf a (do let v ← family p; let x ← p i; pure (Function.update v i x)) := by
  refine ext_mean fun g => ?_
  simp only [lawOf_bind, lawOf_pure, mean_bind, mean_pure]
  rw [Base.lawOf_family_eq, mean_map, mean_map,
    Base.mean_each_update _ (Fintype.equivFin ι i), mean_comm]
  refine congrArg _ (funext fun w => ?_)
  simp only [Equiv.symm_apply_apply]
  refine congrArg _ (funext fun x => ?_)
  rw [Function.update_comp_equiv, Equiv.symm_apply_apply]
theorem lawOf_family_equiv [Fintype ι] [Fintype κ] (e : ι ≃ κ) (p : κ → Coin.Prog Q' R β) :
    lawOf a (family p) = (lawOf a (family fun i => p (e i))).map fun v k => v (e.symm k) := by
  refine PMF.ext fun u => ?_
  have : (fun (v : ι → β) k => v (e.symm k)) = ⇑(Equiv.arrowCongr e (Equiv.refl β)) := rfl
  rw [this, Base.map_apply_equiv, lawOf_family, lawOf_family]
  exact (Fintype.prod_equiv e _ _ fun i => rfl).symm
theorem lawOf_family_sum [Fintype ι] [Fintype κ] (p : ι ⊕ κ → Coin.Prog Q' R β) : lawOf a (family p) =
    lawOf a (do let u ← family fun i => p (.inl i); let w ← family fun k => p (.inr k); pure (Sum.elim u w)) := by
  refine PMF.ext fun u => ?_
  simp only [lawOf_bind, lawOf_pure]
  rw [PMF.bind_apply, tsum_eq_single (fun i => u (.inl i)) fun u1 h1 => by
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 fun u2 => by
      rw [PMF.pure_apply, if_neg fun h => h1 (funext fun i => by rw [h]; rfl), mul_zero], mul_zero]]
  rw [PMF.bind_apply, tsum_eq_single (fun k => u (.inr k)) fun u2 h2 => by
    rw [PMF.pure_apply, if_neg fun h => h2 (funext fun k => by rw [h]; rfl), mul_zero]]
  rw [PMF.pure_apply, if_pos (funext fun x => by cases x <;> rfl), mul_one, lawOf_family, lawOf_family, lawOf_family,
    Fintype.prod_sum_type]
theorem lawOf_family_family [Fintype ι] [Fintype κ] (p : ι → κ → Coin.Prog Q' R β) :
    lawOf a (family fun i => family (p i)) = (lawOf a (family fun x : ι × κ => p x.1 x.2)).map Function.curry := by
  refine PMF.ext fun u => ?_
  have : (Function.curry : (ι × κ → β) → ι → κ → β) = ⇑(Equiv.curry ι κ β) := rfl
  rw [this, Base.map_apply_equiv, lawOf_family, lawOf_family, Fintype.prod_prod_type]
  simp only [lawOf_family]; rfl
theorem lawOf_below {N : ℕ} (hN : 0 < N) (z : ℤ) :
    lawOf a (below N : Coin.Prog Q' R ℤ) z = if 0 ≤ z ∧ z < N then (N : ℝ≥0∞)⁻¹ else 0 := by
  show (PMF.uniformOfFintype (Fin (N - 1 + 1))).map (fun i => (i.val : ℤ)) z = _
  split_ifs with hz
  · rw [Base.map_apply_inj' (fun i j h => Fin.ext (by exact_mod_cast h)) _ (b := ⟨z.toNat, by omega⟩) (by simp; omega),
      PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hN]
  · exact Base.map_apply_out (fun i h => hz (by have := i.isLt; omega)) _
theorem lawOf_below_congr (a' : (x : Q₂) → PMF (R₂ x)) (N : ℕ) :
    lawOf a (below N : Coin.Prog Q' R ℤ) = lawOf a' (below N : Coin.Prog Q₂ R₂ ℤ) := rfl
theorem lawOf_below_add {N : ℕ} (hN : 0 < N) (i : ℤ) :
    (lawOf a (below N : Coin.Prog Q' R ℤ)).map (fun z => (z + i) % N) = lawOf a (below N) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  refine PMF.ext fun w => ?_
  rw [PMF.map_apply, lawOf_below a hN]
  split_ifs with hw
  · have h0 := Int.emod_nonneg (w - i) hN'.ne'; have h1 := Int.emod_lt_of_pos (w - i) hN'
    rw [tsum_eq_single ((w - i) % N) fun z hz => ?_, lawOf_below a hN,
      if_pos (by rw [Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt hw.1 hw.2]), if_pos ⟨h0, h1⟩]
    rw [lawOf_below a hN]
    split_ifs with h2 h3
    · exact absurd (by rw [h2, Int.emod_sub_emod, add_sub_cancel_right, Int.emod_eq_of_lt h3.1 h3.2]) hz
    all_goals rfl
  · exact ENNReal.tsum_eq_zero.2 fun z => if_neg fun h : w = (z + i) % N =>
      hw (by rw [h]; exact ⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩)
theorem lawOf_cube (b : (x : Port G) → PMF x.Reply) {Λ : ℕ} (hΛ : 0 < Λ) (z : ℤ) :
    lawOf b (interval (G := G) Λ) z = if -(Λ : ℤ) ≤ z ∧ z < Λ then ((2 * Λ : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [interval, lawOf_map, Base.map_apply_inj' sub_left_injective _ (b := z + Λ) (add_sub_cancel_right _ _),
    lawOf_below b (by omega)]
  exact if_congr (by push_cast; omega) rfl rfl
theorem lawOf_elt_family (d : ℕ) (p : Coin.Prog Q' R ℤ) :
    lawOf a (elt d p) = (lawOf a (family fun _ : Fin (16384 / d) => p)).map fun v => poly d (nth v) := by
  rw [elt, lawOf_map, lawOf_each_family]
theorem Base.lawOf_elt_apply (d : ℕ) (p : Coin.Prog Q' R ℤ) (x : O) :
    lawOf a (elt d p) x = if In d x then ∏ i : Fin (16384 / d), lawOf a p (co x (d * i)) else 0 := by
  rw [lawOf_elt_family]
  split_ifs with hx
  · rw [Base.map_apply_inj' Base.poly_nth_inj _ (Base.poly_nth_co hx), lawOf_family]
  · exact Base.map_apply_out (f := fun v => poly d (nth v)) (fun v h => hx (by rw [← h]; exact Base.In_poly_nth v)) _
theorem lawOf_elt {d : ℕ} (hd : 0 < d) (p : Coin.Prog Q' R ℤ) (x : O) :
    lawOf a (elt d p) x = if In d x then ∏ i : Fin (16384 / d), lawOf a p (co x (d * i)) else 0 :=
  have _ := hd; Base.lawOf_elt_apply a d p x
theorem lawOf_elt_below {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (x : O) : lawOf a (elt d (below N) : Coin.Prog Q' R O) x =
    if In d x ∧ ∀ i < 16384 / d, 0 ≤ co x (d * i) ∧ co x (d * i) < N then ((N : ℝ≥0∞) ^ (16384 / d))⁻¹ else 0 := by
  rw [lawOf_elt a hd]
  simp only [lawOf_below a hN]
  by_cases hx : In d x
  · rw [if_pos hx]
    by_cases h : ∀ i < 16384 / d, 0 ≤ co x (d * i) ∧ co x (d * i) < N
    · rw [if_pos ⟨hx, h⟩, Finset.prod_congr rfl fun (i : Fin (16384 / d)) _ => if_pos (h i i.isLt), prod_const, card_univ,
        Fintype.card_fin, ENNReal.inv_pow]
    · rw [if_neg fun h' => h h'.2]
      obtain ⟨i, hi, h'⟩ : ∃ i < 16384 / d, ¬ (0 ≤ co x (d * i) ∧ co x (d * i) < N) := by
        by_contra hc; exact h fun i hi => by_contra fun h' => hc ⟨i, hi, h'⟩
      exact Finset.prod_eq_zero (mem_univ ⟨i, hi⟩) (if_neg h')
  · rw [if_neg hx, if_neg fun h => hx h.1]
theorem lawOf_elt_below_add {d N : ℕ} (hd : d ∣ 16384) (hN : 0 < N) {x : O} (hx : In d x) :
    (lawOf a (elt d (below N) : Coin.Prog Q' R O)).map (fun u => pos N (u + x)) = lawOf a (elt d (below N)) := by
  have h1 : (lawOf a (family fun _ : Fin (16384 / d) => below N)).map
      (fun v (i : Fin (16384 / d)) => (v i + co x (d * i)) % N) = lawOf a (family fun _ : Fin (16384 / d) => below N) := by
    rw [← lawOf_family_map a (fun i z => (z + co x (d * (i : Fin (16384 / d)))) % N)]
    exact lawOf_family_congr a a fun i => by rw [lawOf_map, lawOf_below_add a hN]
  refine ext_mean fun g => ?_
  rw [mean_map, lawOf_elt_family, mean_map, mean_map]
  conv_rhs => rw [← h1, mean_map]
  exact congrArg _ (funext fun v => congrArg g (Base.pos_poly_add hd N hx v))
theorem lawOf_string_congr (a' : (x : Q₂) → PMF (R₂ x)) :
    lawOf a (crs : Coin.Prog Q' R (Crs G)) = lawOf a' (crs : Coin.Prog Q₂ R₂ (Crs G)) := by
  have hu : ∀ d N, lawOf a (elt d (below N) : Coin.Prog Q' R O) = lawOf a' (elt d (below N)) :=
    fun d N => lawOf_elt_congr a a' d (lawOf_below_congr a a' N)
  unfold crs
  refine Base.lawOf_bind_congr2 a a' (lawOf_family_congr a a' fun _ => hu _ _) fun _ => ?_
  refine Base.lawOf_bind_congr2 a a' (lawOf_family_congr a a' fun _ => hu _ _) fun _ => ?_
  refine Base.lawOf_bind_congr2 a a' (hu _ _) fun _ => ?_
  refine Base.lawOf_bind_congr2 a a' (hu _ _) fun _ => ?_
  refine Base.lawOf_bind_congr2 a a' (hu _ _) fun _ => ?_
  refine Base.lawOf_bind_congr2 a a' (lawOf_family_congr a a' fun _ => lawOf_family_congr a a' fun _ => hu _ _) fun _ => ?_
  exact Base.lawOf_bind_congr2 a a'
    (lawOf_family_congr a a' fun _ => lawOf_family_congr a a' fun _ => lawOf_family_congr a a' fun _ => hu _ _) fun _ => rfl

variable (h : (x : Q') → σ → Coin.Prog Q₂ R₂ (R x × σ)) (s : σ)
theorem serve_unif (β : Type) [Fintype β] [Nonempty β] : (Coin.unif β : Coin.Prog Q' R β).serve h s = (·, s) <$> Coin.unif β := rfl
end Moulin.Engine
