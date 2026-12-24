import Pingo.Robust.Proof.Owner.Algebra

/-! # Lemma B: a value known to an honest owner is uniform given the corrupt points -/
noncomputable section
namespace Pingo.Robust.Proof.Owner
open Finset Function Classical Common Common.Subgaussian Seeds Robust.Owner
open scoped Polynomial ENNReal
variable {F : Type} {n d : ℕ} [Field F] (π : Places n F) {C : Finset (Fin n)} {p : Fin n}

lemma phi_ne {U : Finset (Fin n)} {j : Fin n} (h : j ∉ U) : π.phi U (π.x j) ≠ 0 :=
  prod_ne_zero_iff.2 fun u hu => div_ne_zero (sub_ne_zero.2 fun e => h (π.inj e ▸ hu)) (π.ne u)

lemma point_corrupt (known t : Sets n d → F) {j : Fin n} (hj : j ∈ C) :
    π.point (without p (mixSets C known t)) j = π.point (without p known) j :=
  Seeds.Proof.point_congr π fun U hU => by simp only [without, mixSets, if_neg (Seeds.Proof.not_hidden hj hU)]

lemma poly_add (q q' : Sets n d → F) : Seeds.poly π (q + q') = Seeds.poly π q + Seeds.poly π q' := by
  simp only [Seeds.poly, Pi.add_apply, map_add, add_mul, sum_add_distrib]

/-- The pieces of the sets in `s` reach each difference of two lists of coefficients with the same values on `C`. -/
def Spans (C : Finset (Fin n)) (p : Fin n) (s : Finset (Sets n d)) : Prop :=
  ∀ k : Fin (d + 1) → F, (∀ j ∈ C, Seeds.Passes π k j 0) →
    ∃ e : Sets n d → F, (∀ U ∉ s, e U = 0) ∧ coeffs π (without p (mixSets C 0 e)) = k

/-- Take `d + 1` places that hold `C` and miss `p`. The sets between `C` and these places span. -/
lemma exists_spans (hp : p ∉ C) (hC : #C ≤ d) (hn : d + 2 ≤ n) : ∃ s : Finset (Sets n d), #s = d + 1 - #C ∧ Spans π C p s := by
  obtain ⟨V, a, b, c⟩ := exists_subsuperset_card_eq (s := C) (t := univ.erase p) (n := d + 1)
    (fun j hj => mem_erase.2 ⟨by rintro rfl; exact hp hj, mem_univ _⟩) (by omega) (by simp; omega)
  refine ⟨univ.filter fun U : Sets n d => C ⊆ U.1 ∧ U.1 ⊆ V, ?_, fun k hk => ?_⟩
  · have h := card_filter_powersetCard_subset C V d a hC
    rw [c, show d + 1 - #C = d - #C + 1 by omega, Nat.choose_succ_self_right] at h
    rw [show d + 1 - #C = d - #C + 1 by omega, ← h]
    refine card_bij (fun U _ => U.1) (fun U hU => ?_) (fun _ _ _ _ e => Subtype.ext e) fun U hU => ?_
    · obtain ⟨-, x, y⟩ := mem_filter.1 hU
      exact mem_filter.2 ⟨mem_powersetCard.2 ⟨y, U.2⟩, x⟩
    · obtain ⟨x, y⟩ := mem_filter.1 hU
      obtain ⟨z, w⟩ := mem_powersetCard.1 x
      exact ⟨⟨U, w⟩, mem_filter.2 ⟨mem_univ _, y, z⟩, rfl⟩
  let y : Fin n → F := fun j => ∑ l, k l * π.x j ^ (l : ℕ)
  let e : Sets n d → F := fun U => if C ⊆ U.1 ∧ U.1 ⊆ V then ∑ v ∈ V \ U.1, y v / π.phi U.1 (π.x v) else 0
  refine ⟨e, fun U hU => if_neg (by simpa using hU), ?_⟩
  have key : ∀ j ∈ V, π.point (without p (mixSets C 0 e)) j = y j := fun j hj => by
    by_cases m : j ∈ C
    · rw [point_corrupt π _ _ m, Seeds.Proof.without_zero, Seeds.Proof.point_zero]
      exact (hk j m).symm
    have sub : C ⊆ V.erase j := fun i hi => mem_erase.2 ⟨by rintro rfl; exact m hi, a hi⟩
    rw [Places.point, sum_eq_single ⟨V.erase j, by rw [card_erase_of_mem hj, c]; rfl⟩]
    · have : p ∉ V.erase j := fun q => (mem_erase.1 (b (mem_of_mem_erase q))).1 rfl
      simp only [without, mixSets, Hidden, e, if_neg this, sub, erase_subset, and_self, if_true,
        sdiff_erase_self hj, sum_singleton]
      exact mul_div_cancel₀ _ (phi_ne π (notMem_erase j V))
    · intro U hU ne
      have : ¬ (C ⊆ U.1 ∧ U.1 ⊆ V) := fun q => ne (Subtype.ext (eq_of_subset_of_card_le
        (subset_erase.2 ⟨q.2, (mem_filter.1 hU).2⟩) (by rw [card_erase_of_mem hj, c, U.2]; rfl)))
      simp [without, mixSets, e, this]
    · simp
  exact ((Seeds.Proof.fixes n d F π _).2 V k c.ge fun j hj => (key j hj).symm).symm

lemma Spans.univ {s : Finset (Sets n d)} (h : Spans π C p s) : Spans (d := d) π C p univ :=
  fun k hk => (h k hk).imp fun _ e => ⟨fun _ c => absurd (mem_univ _) c, e.2⟩

variable [Fintype F]
/-- Uniform pieces on a spanning family of sets are enough, whatever the other pieces are. -/
lemma blinds_on {s : Finset (Sets n d)} (h : Spans π C p s) (known t : Sets n d → F) :
    (unif (Sets n d → F)).map (fun u => coeffs π (without p (mixSets C known (s.piecewise u t)))) =
      through π d C (π.point (without p known)) := by
  refine eq_given_of_shift (fun x hx j hj => ?_) fun x y hx hy => ?_
  · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    rw [← point_corrupt π known _ hj]
    exact (Seeds.Proof.fixes n d F π _).1 j
  obtain ⟨e, he, hk⟩ := h (y - x) fun j hj => by
    have a := hx j hj
    have b := hy j hj
    simp only [Seeds.Passes, Pi.sub_apply, sub_mul, sum_sub_distrib] at a b ⊢
    rw [a, b, sub_self]
  conv_rhs => rw [← unif_map_equiv (Equiv.addRight e)]
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext u
  have : s.piecewise (u + e) t = s.piecewise u t + e := funext fun U => by by_cases c : U ∈ s <;> simp [c, he]
  simp only [comp_apply, Equiv.coe_addRight, this, Seeds.Proof.mixSets_add, Seeds.Proof.without_add, ← hk]
  funext k
  simp only [coeffs, poly_add, Polynomial.coeff_add, Pi.add_apply]

theorem blinds : Blinds := by
  intro n d F _ _ π C p known hp hC hn
  obtain ⟨s, -, h⟩ := exists_spans π hp hC hn
  simpa only [piecewise_univ] using blinds_on π h.univ known 0

omit [Field F] [Fintype F] in
lemma strings_eq_pi {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [Nonempty B] (fe : B → F) :
    (unif (I → B)).map (fe ∘ ·) = Subgaussian.pi fun _ => piece fe := by
  rw [unif_eq_pi]
  exact (pi_map (fun _ : I => unif B) fun _ => fe).symm

theorem blindsNear : BlindsNear := by
  intro n d F B _ _ _ _ π C p known fe δ hp hC hn hδ
  obtain ⟨s, hs, h⟩ := exists_spans π hp hC hn
  let G := fun t => coeffs π (without p (mixSets C known t))
  have e : (Subgaussian.pi (s.piecewise (fun _ => unif F) fun _ => piece fe)).map G = through π d C (π.point (without p known)) := by
    rw [pi_split _ (· ∉ s), PMF.map_bind, ← PMF.bind_const _ (through ..)]
    congr 1
    funext t
    rw [← blinds_on π h known t, unif_eq_pi]
    refine .trans (congrArg (PMF.map G) (.trans ?_ (pi_map _ fun U a => if U ∈ s then a else t U)))
      (PMF.map_comp (fun u => s.piecewise u t) _ G)
    congr 1
    funext U
    by_cases c : U ∈ s
    · simp only [c, not_true, if_false, if_true, piecewise_eq_of_mem _ _ _ c]
      exact (PMF.map_id _).symm
    · simp only [c, not_false_iff, if_true, if_false]
      exact (PMF.map_const _ _).symm
  rw [← e, show (unif (Sets n d → B)).map (fun t => G (fe ∘ t)) = ((unif (Sets n d → B)).map (fe ∘ ·)).map G from
    (PMF.map_comp (fe ∘ ·) _ G).symm, strings_eq_pi, ← hs]
  refine (statDist_map ..).trans ?_
  rw [statDist_le_iff (mul_nonneg (Nat.cast_nonneg _) ((statDist_nonneg ..).trans hδ)), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]
  refine (excess_pi ..).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_right (excess_le_ofReal hδ) _

/-! ## The value at 0 first, then the other coefficients -/

lemma throughZero_passes (hC : #C ≤ d) {y : Fin n → F} {a : Fin d → F} (h : a ∈ (throughZero π d C y).support) :
    ∀ j ∈ C, zeroed π a j = y j :=
  (exists_zeroed π hC y).elim fun _ e => given_passes (unif_event_ne_zero (P := fun a => ∀ j ∈ C, zeroed π a j = y j) e) h

/-- An invertible affine map of the coefficients moves the values on `C`. -/
lemma throughZero_map (b : Fin d → F) {c : F} (hc : c ≠ 0) {y y' : Fin n → F} (h : ∀ j ∈ C, y' j = zeroed π b j + c * y j) :
    (throughZero π d C y).map (b + c • ·) = throughZero π d C y' := by
  refine given_unif_map ((MulAction.toPerm (Units.mk0 c hc)).trans (Equiv.addLeft b)) fun a => forall₂_congr fun j hj => ?_
  change _ ↔ zeroed π (b + c • a) j = y' j
  rw [h j hj, zeroed_add, zeroed_smul, add_right_inj, mul_right_inj' hc]

lemma through_eq (hC : #C ≤ d) (y : Fin n → F) :
    (unif F).bind (fun v => (throughZero π d C (y · - v)).map (Fin.cons v)) = through π d C y := by
  refine eq_given_of_shift (fun x hx j hj => ?_) fun x x' hx hx' => ?_
  · obtain ⟨v, -, hx⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    rw [passes_cons, throughZero_passes π hC ha j hj, add_sub_cancel]
  conv_rhs => rw [← unif_map_equiv (Equiv.addRight ((x' - x) 0)), PMF.bind_map]
  rw [PMF.map_bind]
  congr 1
  funext v
  rw [comp_apply, ← throughZero_map π (Fin.tail (x' - x)) one_ne_zero (y := (y · - v))
    (y' := (y · - Equiv.addRight ((x' - x) 0) v)) fun j hj => ?_, PMF.map_comp, PMF.map_comp]
  · congr 1
    funext a k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [Fin.tail, add_comm]
  · have a := (passes_cons π _ _ j _).1 ((Fin.cons_self_tail x).symm ▸ hx j hj)
    have b := (passes_cons π _ _ j _).1 ((Fin.cons_self_tail x').symm ▸ hx' j hj)
    have c := zeroed_add π (Fin.tail (x' - x)) (Fin.tail x) j
    rw [show Fin.tail (x' - x) + Fin.tail x = Fin.tail x' from funext fun k => by simp [Fin.tail]] at c
    simp only [Equiv.coe_addRight, Pi.sub_apply]
    linear_combination c + a - b

/-- **Lemma B for polynomials**: a uniform value at 0, and then uniform coefficients that fit the corrupt points. -/
lemma blinds_poly (hp : p ∉ C) (hC : #C ≤ d) (hn : d + 2 ≤ n) (known : Sets n d → F) :
    (unif (Sets n d → F)).map (fun t => Seeds.poly π (without p (mixSets C known t))) =
      (unif F).bind fun v => (throughZero π d C (π.point (without p known) · - v)).map (whole v) := by
  have := congrArg (PMF.map fun a => whole (a 0) (Fin.tail a)) ((blinds n d F π C p known hp hC hn).trans (through_eq π hC _).symm)
  simp only [PMF.map_comp, PMF.map_bind, comp_def, Fin.cons_zero, Fin.tail_cons] at this
  rw [← this]
  congr 1
  funext t
  rw [Seeds.Proof.coeffs_zero, ← Seeds.Proof.eval_poly_zero π]
  exact (whole_upper (Seeds.Proof.degree_poly π _)).symm

end Pingo.Robust.Proof.Owner
