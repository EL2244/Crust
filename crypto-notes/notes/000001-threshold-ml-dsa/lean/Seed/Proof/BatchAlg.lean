import Seed.Statement.Batch
/-! Algebra behind the simulator of a batch: spreading a change over the dealers that stand, and what each move keeps. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Batch
open Classical Finset Polynomial
variable {F P R K : Type} [Field F] [Fintype P] [Fintype R] [Fintype K] {p : Plan F P R K}

theorem poly_deg {d : ℕ} (c : F) (r : Fin d → F) : (Dealing.poly c r).natDegree ≤ d := by
  unfold Dealing.poly
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.succ_le_of_lt m.isLt)

theorem poly_zero {d : ℕ} (c : F) (r : Fin d → F) : (Dealing.poly c r).eval 0 = c := by
  simp [Dealing.poly, eval_finsetSum]

theorem poly_coeff {d : ℕ} (c : F) (r : Fin d → F) (m : Fin d) : (Dealing.poly c r).coeff (m.val + 1) = r m := by
  simp only [Dealing.poly, coeff_add, coeff_C_succ, zero_add, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext (by omega))
  · simp

theorem poly_of {d : ℕ} {q : F[X]} (h : q.natDegree ≤ d) :
    Dealing.poly (q.eval 0) (fun m : Fin d => q.coeff (m.val + 1)) = q := by
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h), Finset.sum_range_succ']
  rw [Dealing.poly, Fin.sum_univ_eq_sum_range (fun m => C (q.coeff (m + 1)) * X ^ (m + 1)) d, add_comm,
    ← coeff_zero_eq_eval_zero]
  simp

theorem poly_inj {d : ℕ} {c c' : F} {r r' : Fin d → F} (h : Dealing.poly c r = Dealing.poly c' r') :
    c = c' ∧ r = r' :=
  ⟨by rw [← poly_zero c r, h, poly_zero], funext fun m => by rw [← poly_coeff c r m, h, poly_coeff]⟩

theorem vanish_zero (D : Finset P) : (vanish p D).eval 0 = 1 := by simp [vanish, eval_prod]

theorem vanish_mem {D : Finset P} {h : P} (hh : h ∈ D) : (vanish p D).eval (p.x h) = 0 := by
  rw [vanish, eval_prod]
  exact Finset.prod_eq_zero hh (by simp [p.x_ne_zero h])

theorem vanish_deg (D : Finset P) : (vanish p D).natDegree ≤ #D := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  refine (natDegree_sub_le _ _).trans ?_
  simpa using (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem dual (G : Finset P) {k : ℕ} (hk : k < #G) (i : ℕ) :
    ∑ j ∈ G, p.x j ^ k * (Lagrange.basis G p.x j).coeff i = if i = k then 1 else 0 := by
  have hd : (X ^ k : F[X]).degree < #G := by rw [degree_X_pow]; exact_mod_cast hk
  have := Lagrange.eq_interpolate p.x_injective.injOn hd
  rw [← coeff_X_pow, this]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X]

theorem sum_spread {D : Finset P} (hD : #D ≤ p.f) (b : Place p → F[X]) (t : Place p) :
    ∑ j, C (p.x j ^ t.2.val) * spread D b j t.1 = b t := by
  have hk : t.2.val < #Dᶜ := by have := t.2.isLt; rw [Finset.card_compl]; omega
  have h1 : ∑ j, C (p.x j ^ t.2.val) * spread D b j t.1 =
      ∑ j ∈ Dᶜ, ∑ i, C (p.x j ^ t.2.val * (Lagrange.basis Dᶜ p.x j).coeff i.val) * b (t.1, i) := by
    rw [← Finset.sum_compl_add_sum D, Finset.sum_eq_zero (s := D) fun j hj => by simp [spread, hj], add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [spread, if_neg (Finset.mem_compl.mp hj), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [C_mul, mul_assoc]
  rw [h1, Finset.sum_comm, Finset.sum_eq_single t.2]
  · rw [← Finset.sum_mul, ← map_sum, dual _ hk]; simp
  · intro i _ hi
    rw [← Finset.sum_mul, ← map_sum, dual _ hk, if_neg fun h => hi (Fin.ext h)]; simp
  · simp

theorem spread_mem {D : Finset P} {j : P} (hj : j ∈ D) (b : Place p → F[X]) (r : R) : spread D b j r = 0 := by
  simp [spread, hj]

theorem spread_eval {D : Finset P} {b : Place p → F[X]} {y : F} (r : R) (hb : ∀ i, (b (r, i)).eval y = 0) (j : P) :
    (spread D b j r).eval y = 0 := by
  unfold spread
  split
  · simp
  · simp [eval_finsetSum, hb]

theorem spread_deg {D : Finset P} {b : Place p → F[X]} {d : ℕ} (hb : ∀ t, (b t).natDegree ≤ d) (j : P) (r : R) :
    (spread D b j r).natDegree ≤ d := by
  unfold spread
  split
  · simp
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hb _)

/-- All polynomials have the right degrees. -/
def Deg (p : Plan F P R K) (w : World F P R K) : Prop :=
  (∀ j r, (w.1 j r).1.natDegree ≤ p.f ∧ (w.1 j r).2.natDegree ≤ 2 * p.f) ∧ ∀ k, (w.2 k).natDegree ≤ p.f
/-- The parties of D hold the same in both worlds. -/
def Agree (p : Plan F P R K) (D : Finset P) (w w' : World F P R K) : Prop := ∀ h ∈ D, w.1 h = w'.1 h ∧
  (∀ j r, (w.1 j r).1.eval (p.x h) = (w'.1 j r).1.eval (p.x h) ∧ (w.1 j r).2.eval (p.x h) = (w'.1 j r).2.eval (p.x h)) ∧
  ∀ k, (w.2 k).eval (p.x h) = (w'.2 k).eval (p.x h)

theorem Agree.trans {D D' : Finset P} {w w' w'' : World F P R K} (h : Agree p D w w') (h' : Agree p D' w' w'')
    (hD : D ⊆ D') : Agree p D w w'' := fun j hj =>
  ⟨(h j hj).1.trans (h' j (hD hj)).1,
    fun i r => ⟨((h j hj).2.1 i r).1.trans ((h' j (hD hj)).2.1 i r).1, ((h j hj).2.1 i r).2.trans ((h' j (hD hj)).2.1 i r).2⟩,
    fun k => ((h j hj).2.2 k).trans ((h' j (hD hj)).2.2 k)⟩

theorem world_deg (ω : Coins p) : Deg p (world ω) :=
  ⟨fun _ _ => ⟨poly_deg _ _, poly_deg _ _⟩, fun _ => poly_deg _ _⟩

theorem alpha_deg {w : World F P R K} (hw : Deg p w) (E : Place p → Coef p) (i : Index p) :
    (alpha E w i).natDegree ≤ p.f := by
  cases i with
  | inl t =>
    refine (natDegree_add_le _ _).trans (max_le ?_ (poly_deg _ _))
    exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hw.1 j _).1
  | inr k => exact hw.2 k

section Move
variable {D : Finset P} (E E' : Place p → Coef p) (a : Index p → F) (y : Place p → F) (w : World F P R K)

theorem alpha_move (hD : #D ≤ p.f) (i : Index p) :
    alpha E' (move D E a y w) i = alpha E' w i + C (a i - (alpha E w i).eval 0) * vanish p D := by
  cases i with
  | inl t =>
    simp only [alpha, move, mul_add, Finset.sum_add_distrib]
    rw [sum_spread hD]
    ring
  | inr k => rfl

theorem alpha_move_zero (hD : #D ≤ p.f) (i : Index p) : (alpha E (move D E a y w) i).eval 0 = a i := by
  rw [alpha_move E E a y w hD]; simp [vanish_zero]

theorem square_move (hD : #D ≤ p.f) {t : Place p} (ht : p.sq t) :
    square E (move D E a y w) t = square E w t + C (y t - (square E w t).eval 0) * vanish p D := by
  have hz : zeta E (move D E a y w) (p.mask t) = zeta E w (p.mask t) + (alpha E w (.inl t) ^ 2 -
      (alpha E w (.inl t) + C (a (.inl t) - (alpha E w (.inl t)).eval 0) * vanish p D) ^ 2 +
      C (y t - (square E w t).eval 0) * vanish p D) := by
    simp only [zeta, move, mul_add, Finset.sum_add_distrib]
    rw [sum_spread hD, p.mask.injective.extend_apply, if_pos ht]
    ring
  rw [square, alpha_move E E a y w hD, hz]
  simp only [square]
  ring

theorem extend_ind {A B M : Type} [Zero M] (m : A ↪ B) (g : A → M) (Q : M → Prop) (h0 : Q 0) (h : ∀ a, Q (g a)) (b : B) :
    Q (Function.extend m g 0 b) := by
  by_cases hb : ∃ a, m a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [m.injective.extend_apply]; exact h a
  · rw [Function.extend_apply' _ _ _ hb]; exact h0

theorem agree_move : Agree p D w (move D E a y w) := by
  intro h hh
  refine ⟨?_, fun j r => ⟨?_, ?_⟩, fun k => ?_⟩
  · funext r; simp [move, spread_mem hh]
  · simp only [move, eval_add]
    rw [spread_eval r fun i => by simp [vanish_mem hh], add_zero]
  · simp only [move, eval_add]
    rw [spread_eval r fun i => extend_ind p.mask _ (fun q : F[X] => q.eval (p.x h) = 0) (by simp)
      (fun t => by split <;> simp [vanish_mem hh]) _, add_zero]
  · simp [move, vanish_mem hh]

theorem deg_move (hD : #D ≤ p.f) (hw : Deg p w) : Deg p (move D E a y w) := by
  have hv : ∀ c : F, (C c * vanish p D).natDegree ≤ p.f := fun c =>
    (natDegree_C_mul_le _ _).trans ((vanish_deg D).trans hD)
  have hsq : ∀ q : F[X], q.natDegree ≤ p.f → (q ^ 2).natDegree ≤ 2 * p.f := fun q hq =>
    natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hq)
  refine ⟨fun j r => ⟨?_, ?_⟩, fun k => ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le (hw.1 j r).1 (spread_deg (fun _ => hv _) j r))
  · refine (natDegree_add_le _ _).trans (max_le (hw.1 j r).2 (spread_deg (extend_ind p.mask _ (fun q : F[X] => q.natDegree ≤ 2 * p.f) (by simp) fun t => ?_) j r))
    split
    · refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ((hv _).trans (by omega)))
      · exact hsq _ (alpha_deg hw E _)
      · exact hsq _ ((natDegree_add_le _ _).trans (max_le (alpha_deg hw E _) (hv _)))
    · simp
  · exact (natDegree_add_le _ _).trans (max_le (hw.2 k) (hv _))
end Move

section Clean
variable {D : Finset P} (h : P) (E : Place p → Coef p) (w : World F P R K)

theorem alpha_clean (i : Index p) : alpha E (clean p D h w) i = alpha E w i := by cases i <;> rfl

theorem zeta_clean (hD : #(insert h D) ≤ p.f) (t : Place p) : zeta E (clean p D h w) t = zeta E w t := by
  simp only [zeta, clean, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_spread hD]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, C_mul]
  ring

theorem agree_clean (hz : ∀ j ∈ D, ∀ r, (w.1 j r).2.eval 0 = 0) : Agree p D w (clean p D h w) := by
  intro g hg
  refine ⟨?_, fun j r => ⟨rfl, ?_⟩, fun k => rfl⟩
  · funext r
    simp only [clean, spread_mem (Finset.mem_insert_of_mem hg), add_zero]
    split
    · next e => subst e; simp [hz g hg r]
    · simp
  · simp only [clean, eval_sub, eval_add]
    rw [spread_eval r fun i => by simp [vanish_mem hg]]
    split <;> simp [vanish_mem hg]

theorem zero_clean (hz : ∀ j ∈ D, ∀ r, (w.1 j r).2.eval 0 = 0) :
    ∀ j ∈ insert h D, ∀ r, ((clean p D h w).1 j r).2.eval 0 = 0 := by
  intro j hj r
  simp only [clean, spread_mem hj, add_zero]
  split
  · next e => subst e; simp [vanish_zero]
  · next e => simpa using hz j ((Finset.mem_insert.mp hj).resolve_left e) r

theorem deg_clean (hD : #(insert h D) ≤ p.f) (hw : Deg p w) : Deg p (clean p D h w) := by
  have hv : ∀ c : F, (C c * vanish p D).natDegree ≤ 2 * p.f := fun c =>
    (natDegree_C_mul_le _ _).trans ((vanish_deg D).trans
      ((Finset.card_le_card (Finset.subset_insert h D)).trans (hD.trans (by omega))))
  refine ⟨fun j r => ⟨(hw.1 j r).1, ?_⟩, hw.2⟩
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (hw.1 j r).2 (spread_deg (fun _ => hv _) j r))) ?_)
  split
  · exact hv _
  · simp
end Clean

variable (p) in
/-- Strike the constants of all masks. -/
def strike (D : Finset P) (w : World F P R K) : World F P R K :=
  (fun j r => ((w.1 j r).1, (w.1 j r).2 - C ((w.1 j r).2.eval 0) * vanish p D), w.2)

theorem alpha_strike (D : Finset P) (E : Place p → Coef p) (w : World F P R K) (i : Index p) :
    alpha E (strike p D w) i = alpha E w i := by cases i <;> rfl

theorem zeta_strike (D : Finset P) (E : Place p → Coef p) (w : World F P R K) (t : Place p)
    (h : (zeta E w t).eval 0 = 0) : zeta E (strike p D w) t = zeta E w t := by
  have h0 : ∑ j, p.x j ^ t.2.val * (w.1 j t.1).2.eval 0 = 0 := by
    simpa [zeta, eval_finsetSum, pair, poly_zero] using h
  have h1 : ∑ j, C (p.x j ^ t.2.val) * (C ((w.1 j t.1).2.eval 0) * vanish p D) = 0 := by
    simp only [← mul_assoc, ← C_mul, ← Finset.sum_mul, ← map_sum, h0]; simp
  simp only [zeta, strike, mul_sub, Finset.sum_sub_distrib, h1, sub_zero]

theorem agree_strike {D : Finset P} (w : World F P R K) (hz : ∀ j ∈ D, ∀ r, (w.1 j r).2.eval 0 = 0) :
    Agree p D w (strike p D w) := fun g hg =>
  ⟨funext fun r => by simp [strike, hz g hg r], fun j r => ⟨rfl, by simp [strike, vanish_mem hg]⟩, fun _ => rfl⟩

theorem zero_strike (D : Finset P) (w : World F P R K) (j : P) (r : R) : ((strike p D w).1 j r).2.eval 0 = 0 := by
  simp [strike, vanish_zero]

theorem deg_strike {D : Finset P} (hD : #D ≤ p.f) {w : World F P R K} (hw : Deg p w) : Deg p (strike p D w) :=
  ⟨fun j r => ⟨(hw.1 j r).1, (natDegree_sub_le _ _).trans (max_le (hw.1 j r).2
    ((natDegree_C_mul_le _ _).trans ((vanish_deg D).trans (hD.trans (by omega)))))⟩, hw.2⟩
end Seed.Batch
