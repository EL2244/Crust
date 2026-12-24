import Model.Smooth.Vec
import Model.Skel.First
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

open Skel (Dist Dom Close RenyiLe prodF setAt)
open Sig.Real (ofRat ofRat_le ofRat_lt ofRat_add ofRat_mul ofRat_sub ofRat_inv ofRat_div ofRat_pow)

open Classical in
noncomputable def pm {α : Type} (d : Dist α) (x : α) : ℝ := ofRat (d.pmf x)

variable {α β : Type}

theorem ofRat_nonneg {r : Rat} (h : 0 ≤ r) : (0 : ℝ) ≤ ofRat r := ofRat_le (r := 0).2 h

theorem ofRat_lsum (u : List α) (f : α → Rat) : ofRat (Skel.lsum u f) = lsum u (fun x => ofRat (f x)) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [Skel.lsum_cons, ofRat_add, ih, lsum_cons]

theorem inv_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have hy : 0 < y := by grind
  have ix := Noise.inv_pos' hx
  have iy := Noise.inv_pos' hy
  have m1 := Field.mul_inv_cancel (a := x) (by grind)
  have m2 := Field.mul_inv_cancel (a := y) (by grind)
  have k := Noise.mul_le_right (c := x⁻¹ * y⁻¹) (Std.le_of_lt (Noise.mul_pos' ix iy)) h
  have e1 : x * (x⁻¹ * y⁻¹) = y⁻¹ := by rw [← Semiring.mul_assoc, m1, Semiring.one_mul]
  have e2 : y * (x⁻¹ * y⁻¹) = x⁻¹ := by
    rw [CommSemiring.mul_comm x⁻¹, ← Semiring.mul_assoc, m2, Semiring.one_mul]
  rwa [e1, e2] at k

theorem pm_eq [DecidableEq α] (d : Dist α) (x : α) : pm d x = ofRat (d.pmf x) := by
  unfold pm Dist.pmf
  exact congrArg ofRat (d.E_congr (fun y => by by_cases h : y = x <;> simp [h]))

theorem pm_nonneg (d : Dist α) (x : α) : 0 ≤ pm d x := by
  classical
  rw [pm_eq]; exact ofRat_nonneg (d.pmf_nonneg x)

theorem pm_eq_zero {d : Dist α} {x : α} (h : ¬ d.Supp x) : pm d x = 0 := by
  classical
  have : d.pmf x = 0 := by
    unfold Dist.pmf
    rw [Dist.E_congr_supp (g := fun _ => 0) (fun y hy => if_neg (fun e : y = x => h (e ▸ hy))), Dist.E_zero]
  rw [pm_eq, this]; rfl

theorem pm_pos {d : Dist α} {x : α} (h : d.Supp x) : 0 < pm d x := by
  classical
  rw [pm_eq]
  refine (ofRat_lt (r := 0)).2 (Rat.not_le.1 (fun h0 => ?_))
  have := d.eq_zero_of_E_le_zero (f := fun y => if y = x then 1 else 0) (fun y => by split <;> decide) h0 x h
  simp at this

theorem supp_of_pm_pos {d : Dist α} {x : α} (h : 0 < pm d x) : d.Supp x :=
  Classical.byContradiction (fun hn => by rw [pm_eq_zero hn] at h; grind)

theorem E_hasSum (d : Dist α) {g : α → Rat} (hg : ∀ x, 0 ≤ g x) :
    HasSum All (fun x => pm d x * ofRat (g x)) (ofRat (d.E g)) := by
  classical
  obtain ⟨u, hn, hu, -, -⟩ := Skel.exists_cover3 d d d
  rw [d.E_eq_sum_pmf hn hu g, ofRat_lsum,
    lsum_congr (g := fun x => pm d x * ofRat (g x)) (fun x _ => by rw [ofRat_mul, pm_eq])]
  refine (hasSum_list (S := fun x => x ∈ u) hn (fun _ => Iff.rfl)
    (fun x _ => Noise.mul_nonneg' (pm_nonneg d x) (ofRat_nonneg (hg x)))).of_supp
    (fun _ _ => Or.inl trivial) (fun x _ => ?_)
  by_cases h : x ∈ u
  · exact Or.inl h
  · right; rw [pm_eq_zero (fun hs => h (hu x hs)), Semiring.zero_mul]

theorem E_ite_hasSum (d : Dist α) (P : α → Prop) [DecidablePred P] :
    HasSum P (pm d) (ofRat (d.E (fun x => if P x then 1 else 0))) := by
  refine ((E_hasSum d (g := fun x => if P x then 1 else 0) (fun x => by split <;> decide)).of_supp (S' := P)
    (fun x _ => ?_) (fun _ _ => Or.inl trivial)).congr (fun _ => Iff.rfl) (fun x hx => ?_)
  · by_cases h : P x
    · exact Or.inl h
    · right; rw [if_neg h]; exact Semiring.mul_zero _
  · rw [if_pos hx]; exact Semiring.mul_one _

theorem Pr_hasSum (d : Dist α) (p : α → Bool) : HasSum (fun x => p x = true) (pm d) (ofRat (d.Pr p)) :=
  E_ite_hasSum d (fun x => p x = true)

theorem pm_map (d : Dist α) (f : α → β) (y : β) : HasSum (fun x => f x = y) (pm d) (pm (d.map f) y) := by
  classical
  rw [pm_eq]; unfold Dist.pmf; rw [Dist.E_map]
  exact E_ite_hasSum d (fun x => f x = y)

theorem pm_bind (d : Dist α) (k : α → Dist β) (y : β) :
    HasSum All (fun x => pm d x * pm (k x) y) (pm (d.bind k) y) := by
  classical
  have h := E_hasSum d (g := fun x => (k x).pmf y) (fun x => (k x).pmf_nonneg y)
  rw [pm_eq (d.bind k)]; unfold Dist.pmf; rw [Dist.E_bind]
  exact h.congr (fun _ => Iff.rfl) (fun x _ => by rw [pm_eq (k x)])

theorem pm_pure_self (x : α) : pm (Dist.pure x) x = 1 := by
  classical
  rw [pm_eq]; unfold Dist.pmf; rw [Dist.E_pure, if_pos rfl]; rfl

theorem pm_unif {u : List α} (hn : u.Nodup) {x : α} (hx : x ∈ u) : pm (Dist.unif u) x = ((u.length : Nat) : ℝ)⁻¹ := by
  classical
  rw [pm_eq]; unfold Dist.pmf
  rw [Dist.E_unif, Skel.lsum_congr (g := fun y => if x = y then 1 else 0)
    (fun y _ => by by_cases h : y = x; simp [h]; rw [if_neg h, if_neg (fun e => h e.symm)]),
    Skel.lsum_ite_eq hn hx (fun _ => 1), Rat.mul_one, ofRat_inv]
  rfl

theorem pm_unif_zero {u : List α} {x : α} (hx : x ∉ u) : pm (Dist.unif u) x = 0 := by
  refine pm_eq_zero (fun ⟨w, hw, _⟩ => hx ?_)
  obtain ⟨y, hy, e⟩ := List.mem_map.mp hw
  cases e; exact hy

theorem prodF_snoc (k : Nat → Dist α) (e₀ : Nat → α) (u : List Nat) {j : Nat} (hj : j ∉ u) (G : (Nat → α) → Rat) :
    (prodF k e₀ (u ++ [j])).E G = (prodF k e₀ u).E (fun e => (k j).E (fun x => G (setAt e j x))) := by
  induction u generalizing G with
  | nil => simp [prodF]
  | cons i u ih =>
    have hij : j ≠ i := fun e => hj (by simp [e])
    simp only [List.cons_append, prodF, Dist.E_bind, Dist.E_map]
    refine Dist.E_congr _ (fun y => (ih (fun h => hj (by simp [h])) _).trans ?_)
    exact Dist.E_congr _ (fun e => Dist.E_congr _ (fun x => by rw [Skel.setAt_comm _ hij]))

theorem prodF_range_succ (k : Nat → Dist α) (e₀ : Nat → α) (n : Nat) (G : (Nat → α) → Rat) :
    (prodF k e₀ (List.range (n + 1))).E G
      = (prodF k e₀ (List.range n)).E (fun e => (k n).E (fun x => G (setAt e n x))) := by
  rw [List.range_succ]; exact prodF_snoc k e₀ _ (by simp) G

theorem prodF_off {k : Nat → Dist α} {e₀ : Nat → α} {u : List Nat} {e : Nat → α} (h : (prodF k e₀ u).Supp e) :
    ∀ j, j ∉ u → e j = e₀ j := by
  induction u generalizing e with
  | nil => intro j _; rw [Dist.supp_pure h]
  | cons i u ih =>
    obtain ⟨x, _, h⟩ := Dist.supp_bind h
    obtain ⟨e', he', rfl⟩ := Dist.supp_map h
    intro j hj
    rw [Skel.setAt_ne _ _ (fun a => hj (by simp [a]))]
    exact ih he' j (fun a => hj (by simp [a]))

theorem prodF_range_off {k : Nat → Dist α} {a₀ : α} {n : Nat} {e : Nat → α}
    (h : (prodF k (fun _ => a₀) (List.range n)).Supp e) : ∀ i, n ≤ i → e i = a₀ :=
  fun i hi => prodF_off h i (by simp; omega)

theorem pm_prodF (k : Nat → Dist α) (a₀ : α) (n : Nat) {y : Nat → α} (hy : ∀ i, n ≤ i → y i = a₀) :
    pm (prodF k (fun _ => a₀) (List.range n)) y = prodTo n (fun i => pm (k i) (y i)) := by
  classical
  induction n generalizing y with
  | zero =>
    have : y = fun _ => a₀ := funext (fun i => hy i (Nat.zero_le i))
    rw [this]; exact pm_pure_self _
  | succ n ih =>
    have h1 : (prodF k (fun _ => a₀) (List.range (n + 1))).pmf y
        = (prodF k (fun _ => a₀) (List.range n)).pmf (setAt y n a₀) * (k n).pmf (y n) := by
      unfold Dist.pmf
      rw [prodF_range_succ, ← Dist.E_mul_right]
      refine Dist.E_congr_supp (fun e he => ?_)
      rw [← Dist.E_mul_left]
      refine Dist.E_congr _ (fun x => ?_)
      have en := prodF_range_off he n (Nat.le_refl n)
      by_cases h : setAt e n x = y
      · have a : e = setAt y n a₀ := by
          rw [← h, Skel.setAt_setAt]; funext i; unfold setAt; split
          · next c => rw [c, en]
          · rfl
        have b : x = y n := by rw [← h, Skel.setAt_self]
        rw [if_pos h, if_pos a, if_pos b, Rat.mul_one]
      · rw [if_neg h]
        by_cases a : e = setAt y n a₀
        · by_cases b : x = y n
          · exfalso; apply h; rw [a, b, Skel.setAt_setAt]; funext i; unfold setAt; split
            · next c => rw [c]
            · rfl
          · rw [if_neg b, Rat.mul_zero]
        · rw [if_neg a, Rat.zero_mul]
    rw [pm_eq, h1, ofRat_mul, ← pm_eq, ← pm_eq, prodTo_succ, ih (fun i hi => by
      unfold setAt; split
      · rfl
      · exact hy i (by omega))]
    congr 1
    exact prodTo_congr (fun i hi => by rw [Skel.setAt_ne _ _ (by omega)])

theorem pm_prodF_zero (k : Nat → Dist α) (a₀ : α) (n : Nat) {y : Nat → α} (hy : ¬ ∀ i, n ≤ i → y i = a₀) :
    pm (prodF k (fun _ => a₀) (List.range n)) y = 0 :=
  pm_eq_zero (fun h => hy (prodF_range_off h))

theorem avgVec_snoc (N m : Nat) (F : (Nat → Nat) → ℝ) :
    Noise.avgVec N (m + 1) F = Noise.avgVec N m (fun U => Noise.avg N (fun x => F (setAt U m x))) := by
  induction m generalizing F with
  | zero =>
    show Noise.avg N (fun u => F (Noise.vcons u (fun _ => 0))) = Noise.avg N (fun x => F (setAt (fun _ => 0) 0 x))
    refine Noise.avg_congr (fun u _ => congrArg F (funext fun i => ?_))
    cases i <;> rfl
  | succ m ih =>
    show Noise.avg N (fun u => Noise.avgVec N (m + 1) (fun U => F (Noise.vcons u U)))
      = Noise.avg N (fun u => Noise.avgVec N m (fun U => Noise.avg N (fun x => F (setAt (Noise.vcons u U) (m + 1) x))))
    refine Noise.avg_congr (fun u _ => (ih _).trans (congrArg _ (funext fun U => ?_)))
    refine Noise.avg_congr (fun x _ => congrArg F (funext fun i => ?_))
    cases i with
    | zero => rfl
    | succ i => show setAt U m x i = _; unfold setAt; simp only [Nat.add_right_cancel_iff]; rfl

theorem E_unif_range (N : Nat) (g : Nat → Rat) :
    ofRat ((Dist.unif (List.range N)).E g) = Noise.avg N (fun u => ofRat (g u)) := by
  rw [Dist.E_unif, ofRat_mul, ofRat_inv, ofRat_lsum, lsum_range, Noise.avg_eq, List.length_range,
    CommSemiring.mul_comm]
  rfl

set_option linter.unusedVariables false in
theorem E_prodF_unif {N : Nat} (hN : 0 < N) (m : Nat) (g : (Nat → Nat) → Rat) :
    ofRat ((prodF (fun _ => Dist.unif (List.range N)) (fun _ => 0) (List.range m)).E g)
      = Noise.avgVec N m (fun U => ofRat (g U)) := by
  induction m generalizing g with
  | zero => exact congrArg ofRat (Dist.E_pure _ _)
  | succ m ih =>
    rw [prodF_range_succ, ih, avgVec_snoc]
    exact congrArg _ (funext fun U => E_unif_range N _)

theorem dom_of_pm {P Q : Dist α} {F : Rat} (h : ∀ x, pm P x ≤ ofRat F * pm Q x) : Dom F P Q := by
  classical
  refine Skel.dom_iff.mpr (fun x => ofRat_le.1 ?_)
  rw [ofRat_mul, ← pm_eq, ← pm_eq]; exact h x

theorem renyi_of_pm {P Q : Dist α} {b : Nat} {R : Rat} {p q : α → ℝ}
    (hp : ∀ x, pm P x ≤ p x) (hq : ∀ x, P.Supp x → 0 < q x ∧ q x ≤ pm Q x)
    (h : SumLe P.Supp (fun x => p x ^ (b + 1) / q x ^ b) (ofRat R)) : RenyiLe b P Q R := by
  classical
  obtain ⟨u, hn, hP, hQ, -⟩ := Skel.exists_cover3 P Q Q
  refine (Skel.renyiLe_iff hn hP hQ).mpr ⟨fun x h0 => ?_, ofRat_le.1 ?_⟩
  · apply Real.ofRat_inj
    rw [← pm_eq]
    refine pm_eq_zero (fun hs => ?_)
    have := hq x hs
    rw [pm_eq, h0, Real.ofRat_zero] at this; grind
  · have h1 : SumLe P.Supp (fun x => pm P x ^ (b + 1) / pm Q x ^ b) (ofRat R) := h.mono (fun _ a => a) (fun x hx => by
      have a := hq x hx
      have p1 := pow_le_pow_left' (pm_nonneg P x) (hp x) (b + 1)
      have p2 := inv_anti (Noise.pow_pos' a.1 b) (pow_le_pow_left' (Std.le_of_lt a.1) a.2 b)
      rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
      exact Noise.mul_le_mul4 (pow_nonneg' (pm_nonneg P x) _) p1 (Noise.inv_nonneg' (pow_nonneg' (pm_nonneg Q x) _)) p2)
    have h2 : SumLe All (fun x => pm P x ^ (b + 1) / pm Q x ^ b) (ofRat R) := h1.of_supp (fun x _ => by
      by_cases hs : P.Supp x
      · exact Or.inl hs
      · right; rw [pm_eq_zero hs, Semiring.pow_succ, Semiring.mul_zero, Field.div_eq_mul_inv, Semiring.zero_mul]
        exact Std.le_refl _)
    unfold Skel.powerSum
    rw [ofRat_lsum, lsum_congr (g := fun x => pm P x ^ (b + 1) / pm Q x ^ b)
      (fun x _ => by rw [ofRat_div, ofRat_pow, ofRat_pow, pm_eq, pm_eq])]
    exact h2 u hn (fun _ _ => trivial)

theorem exists_rat_below {y η : ℝ} (hy : 0 ≤ y) (hη : 0 < η) : ∃ c : Rat, 0 ≤ c ∧ ofRat c ≤ y ∧ y ≤ ofRat c + η := by
  obtain ⟨ε, hε, hle⟩ := Real.exists_pos_rat_le (x := η / 2) (by grind)
  obtain ⟨r, h1, h2⟩ := Real.exists_rat_near y ε hε
  by_cases h : 0 ≤ r - ε
  · exact ⟨r - ε, h, by rw [ofRat_sub]; grind, by rw [ofRat_sub]; grind⟩
  · have := ofRat_lt.2 (Rat.not_le.1 h)
    rw [ofRat_sub, Real.ofRat_zero] at this
    exact ⟨0, Rat.le_refl, hy, by rw [Real.ofRat_zero]; grind⟩

theorem bridge {P Q : Dist α} {b : Nat} {δ R : Rat} {good bad q : α → ℝ} {δ₀ : ℝ}
    (hg : ∀ x, 0 ≤ good x) (hb : ∀ x, 0 ≤ bad x) (hP : ∀ x, pm P x ≤ good x + bad x)
    (hδ : SumLe P.Supp bad δ₀) (hδ' : δ₀ < ofRat δ)
    (hq : ∀ x, P.Supp x → 0 < q x ∧ q x ≤ pm Q x)
    (h : SumLe P.Supp (fun x => good x ^ (b + 1) / q x ^ b) (ofRat R)) :
    ∃ C : Dist α, Close δ P C ∧ RenyiLe b C Q R := by
  classical
  obtain ⟨u, hn, hu, -, -⟩ := Skel.exists_cover3 P P P
  have hl := Noise.cast_nonneg (K := ℝ) u.length
  have hη : 0 < (ofRat δ - δ₀) * ((u.length : ℝ) + 1)⁻¹ := Noise.mul_pos' (by grind) (Noise.inv_pos' (by grind))
  have eη : ((u.length : ℝ) + 1) * ((ofRat δ - δ₀) * ((u.length : ℝ) + 1)⁻¹) = ofRat δ - δ₀ := by
    have := Field.mul_inv_cancel (a := (u.length : ℝ) + 1) (by grind)
    grind
  generalize (ofRat δ - δ₀) * ((u.length : ℝ) + 1)⁻¹ = η at hη eη
  have ex : ∀ x, ∃ c : Rat, 0 ≤ c ∧ ofRat c ≤ pm P x ∧ ofRat c ≤ good x ∧ pm P x - ofRat c - η ≤ bad x := fun x => by
    have a := hP x; have b := hb x
    by_cases e : pm P x ≤ good x
    · obtain ⟨c, c0, c1, c2⟩ := exists_rat_below (pm_nonneg P x) hη
      exact ⟨c, c0, c1, by grind, by grind⟩
    · obtain ⟨c, c0, c1, c2⟩ := exists_rat_below (hg x) hη
      exact ⟨c, c0, by grind, c1, by grind⟩
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice ex
  have c1 : ∀ x, c x ≤ P.pmf x := fun x => ofRat_le.1 (by rw [← pm_eq]; exact (hc x).2.1)
  let C : Dist α := ⟨u.map (fun x => (x, c x)), by
      intro p hp; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp; exact (hc x).1, by
      rw [Skel.lsum_map]
      refine Rat.le_trans (Skel.lsum_le (g := fun x => P.pmf x * 1) (fun x _ => by simpa using c1 x)) ?_
      rw [← P.E_eq_sum_pmf hn hu (fun _ => 1)]; exact P.mass_le_one⟩
  have hC : ∀ g, C.E g = Skel.lsum u (fun x => c x * g x) := fun g => by simp only [C, Dist.E, Skel.lsum_map]
  have sC : ∀ x, C.Supp x → x ∈ u ∧ 0 < c x := fun x ⟨w, hw, h0⟩ => by
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hw
    cases e; exact ⟨hy, h0⟩
  refine ⟨C, fun g hg' => ?_, renyi_of_pm (p := good) (q := q) (fun x => ?_) (fun x hx => hq x ?_)
    (h.mono (fun x hx => ?_) (fun _ _ => Std.le_refl _))⟩
  · have s1 : SumLe All (fun x => pm P x - ofRat (c x) - η) δ₀ :=
      (hδ.mono (fun _ a => a) (fun x _ => (hc x).2.2.2)).of_supp (fun x _ => by
        by_cases hs : P.Supp x
        · exact Or.inl hs
        · right; have := ofRat_nonneg (hc x).1; rw [pm_eq_zero hs]; grind)
    have s2 := s1 u hn (fun _ _ => trivial)
    have s3 : lsum u (fun x => ofRat (P.pmf x - c x)) = lsum u (fun x => pm P x - ofRat (c x) - η) + (u.length : ℝ) * η := by
      rw [← lsum_const, ← lsum_add]
      exact lsum_congr (fun x _ => by rw [ofRat_sub, ← pm_eq]; grind)
    have s4 : Skel.lsum u (fun x => P.pmf x - c x) ≤ δ := ofRat_le.1 (by rw [ofRat_lsum, s3]; grind)
    have s5 : Skel.lsum u (fun x => P.pmf x * g x) ≤ Skel.lsum u (fun x => c x * g x + (P.pmf x - c x)) :=
      Skel.lsum_le (fun x _ => by
        have := Rat.mul_le_mul_of_nonneg_left (hg' x).2 (c := P.pmf x - c x) (by have := c1 x; grind)
        grind)
    rw [Skel.lsum_add] at s5
    rw [P.E_eq_sum_pmf hn hu, hC]; grind
  · by_cases hs : C.Supp x
    · have : C.pmf x = c x := by
        unfold Dist.pmf
        rw [hC, Skel.lsum_congr (g := fun y => if x = y then c y else 0) (fun y _ => by
          by_cases e : y = x
          · simp [e]
          · rw [if_neg e, if_neg (fun a => e a.symm), Rat.mul_zero]), Skel.lsum_ite_eq hn (sC x hs).1]
      rw [pm_eq, this]; exact (hc x).2.2.1
    · rw [pm_eq_zero hs]; exact hg x
  · have a := ofRat_lt.2 (sC x hx).2
    have b := (hc x).2.1
    rw [Real.ofRat_zero] at a
    exact supp_of_pm_pos (by grind)
  · have a := ofRat_lt.2 (sC x hx).2
    have b := (hc x).2.1
    rw [Real.ofRat_zero] at a
    exact supp_of_pm_pos (by grind)

end Sm
