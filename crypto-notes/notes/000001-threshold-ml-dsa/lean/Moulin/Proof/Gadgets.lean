import Moulin.Statement.Gadgets
/-! # Proofs for signs, trits and the key -/
noncomputable section
namespace Moulin.Gadgets
open Classical Common Function
open scoped ENNReal
variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

theorem unif_equiv (e : α ≃ β) : (unif α).map e = unif β := by
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ h
    rw [if_neg]; rintro rfl; simp at h
  · simp
/-- A uniform value, given that it lies in the range of an injective map, is the image of a uniform value. -/
theorem given_range (f : β → α) (hf : Injective f) {p : α → Prop} (hp : ∀ a, p a ↔ ∃ b, f b = a) :
    given (unif α) p = (unif β).map f := by
  obtain ⟨b₀⟩ := ‹Nonempty β›
  rw [given, dif_pos ⟨f b₀, (hp _).2 ⟨b₀, rfl⟩, by simp⟩]
  ext a
  have hN : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hs : ∑' x, {x | p x}.indicator (unif α) x = Fintype.card β * (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [← hf.tsum_eq, tsum_fintype]
    · simp [Set.indicator, hp]
    · exact fun x hx => (hp x).1 (by_contra fun h => hx (Set.indicator_of_notMem h _))
  rw [PMF.filter_apply, hs, PMF.map_apply, tsum_fintype]
  by_cases h : p a
  · obtain ⟨b, rfl⟩ := (hp a).1 h
    rw [Finset.sum_eq_single b (fun c _ hc => if_neg fun e => hc (hf e).symm) (by simp)]
    simp only [Set.indicator, Set.mem_ofPred_eq, h, if_true, PMF.uniformOfFintype_apply]
    rw [ENNReal.mul_inv (by simp) (by simp), inv_inv, mul_left_comm, ENNReal.inv_mul_cancel hN (by simp), mul_one]
  · rw [Finset.sum_eq_zero fun b _ => if_neg fun e => h ((hp a).2 ⟨b, e.symm⟩)]
    simp [Set.indicator, h]

theorem root_sq (a : Fp) : root (a * a) * root (a * a) = a * a := by
  refine (epsilon_spec (p := fun s : Fp => 2 * s.val < P ∧ s * s = a * a) ?_).2
  by_cases h : 2 * a.val < P
  · exact ⟨a, h, rfl⟩
  · refine ⟨-a, ?_, neg_mul_neg a a⟩
    have h0 : a ≠ 0 := by rintro rfl; exact h (by rw [ZMod.val_zero]; norm_num)
    have := ZMod.val_lt a
    have odd : 2 * a.val ≠ P := by unfold P; omega
    rw [ZMod.neg_val, if_neg h0]
    omega
theorem sign : Sign := by
  rintro _ hy ⟨a, rfl⟩
  have h := root_sq a
  have h0 : root (a * a) ≠ 0 := fun e => hy (by rw [← h, e, zero_mul])
  have two : (1 : Fp) ≠ -1 := by decide +kernel
  rw [given_range (fun b : Bool => (if b then 1 else -1) * root (a * a)) ?_ fun x => ?_, PMF.map_comp]
  · exact congrArg (PMF.map · _) (funext fun b => by rw [comp_apply, signOf, mul_comm, mul_inv_cancel_right₀ h0])
  · intro b b' e
    have e := mul_right_cancel₀ h0 e
    cases b <;> cases b' <;> first | rfl | exact absurd e two | exact absurd e.symm two
  · refine ⟨fun e => ?_, ?_⟩
    · rcases mul_self_eq_mul_self_iff.1 (e.trans h.symm) with e | e
      exacts [⟨true, by simp [e]⟩, ⟨false, by simp [e]⟩]
    · rintro ⟨b, rfl⟩
      cases b <;> simp [h]

theorem unity_sum : unity ^ 2 + unity + 1 = 0 := by decide +kernel
theorem unity_cube : unity ^ 3 = 1 := by linear_combination (unity - 1) * unity_sum
theorem unity_gap : unity - unity ^ 2 ≠ 0 := by decide +kernel
/-- The cube root of unity that gives the trit with number d. -/
def unit (d : Fin 3) : Fp := unity ^ (d + 2).val
theorem unit_cube (d : Fin 3) : unit d ^ 3 = 1 := by rw [unit, ← pow_mul, mul_comm, pow_mul, unity_cube, one_pow]
theorem unit_injective : Injective unit := by decide +kernel
theorem unit_trit : ∀ d : Fin 3, unit d - unit d ^ 2 = (unity - unity ^ 2) * (trit d : Fp) := by decide +kernel
theorem unit_onto {w : Fp} (h : w ^ 3 = 1) : ∃ d, unit d = w := by
  have : (w - 1) * ((w - unity) * (w - unity ^ 2)) = 0 := by
    linear_combination h - (w - 1) * w * unity_sum + (w - 1) * unity_cube
  simp only [mul_eq_zero, sub_eq_zero] at this
  rcases this with rfl | rfl | rfl
  exacts [⟨1, by decide +kernel⟩, ⟨2, by decide +kernel⟩, ⟨0, by decide +kernel⟩]
theorem cubeRoot_cube {a : Fp} (h : a ≠ 0) : cubeRoot (a ^ 3) ^ 3 = a ^ 3 := by
  have e : a ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one h
  rw [cubeRoot, ← pow_mul, ← pow_mul, show 3 * (3661460056747 * 3) = 3 + (P - 1) * 2 by norm_num, pow_add, pow_mul, e,
    one_pow, mul_one]
theorem trits_at {t y c : Fp} (hy : y ≠ 0) (h : c ^ 3 = y) :
    given (unif (Fp × Fp)) (fun (a, l) => a ^ 2 - l = t ∧ t * a + l * a = y) =
      (unif (Fin 3)).map fun d => (unit d * c, (unit d * c) ^ 2 - t) := by
  have h0 : c ≠ 0 := fun e => hy (by rw [← h, e, zero_pow three_ne_zero])
  refine given_range _ (fun d d' e => unit_injective (mul_right_cancel₀ h0 (congrArg Prod.fst e))) fun ⟨x, l⟩ =>
    ⟨fun ⟨e, e'⟩ => ?_, fun ⟨d, e⟩ => ?_⟩
  · have hx : x ^ 3 = y := by linear_combination e' + x * e
    obtain ⟨d, hd⟩ := unit_onto (w := x * c⁻¹) (by rw [mul_pow, inv_pow, h, hx, mul_inv_cancel₀ hy])
    have hx : unit d * c = x := by rw [hd, inv_mul_cancel_right₀ h0]
    exact ⟨d, Prod.ext hx (by rw [hx, ← e]; ring)⟩
  · have e1 : unit d * c = x := congrArg Prod.fst e
    have e2 : (unit d * c) ^ 2 - t = l := congrArg Prod.snd e
    have u := unit_cube d
    generalize unit d = w at e1 e2 u
    subst e1 e2
    exact ⟨by ring, by linear_combination c ^ 3 * u + h⟩
theorem trit_at {c : Fp} (h0 : c ≠ 0) (d : Fin 3) :
    (unity - unity ^ 2)⁻¹ * (c⁻¹ * (unit d * c) - c⁻¹ ^ 2 * (unit d * c) ^ 2) = trit d := by
  have e (w : Fp) : c⁻¹ * (w * c) - c⁻¹ ^ 2 * (w * c) ^ 2 = w - w ^ 2 := by field_simp
  rw [e, unit_trit, inv_mul_cancel_left₀ unity_gap]
theorem tritOf_at {y : Fp} (h0 : cubeRoot y ≠ 0) (d : Fin 3) :
    tritOf y (unit d * cubeRoot y) ((unit d * cubeRoot y) ^ 2) = trit d := by
  rw [tritOf, trit_at h0]
theorem map_first {F : Fp → Fp} {g : Fin 3 → Fp} {g' G : Fin 3 → Fp} (h : ∀ d, F (g d) = G d) :
    ((unif (Fin 3)).map fun d => (g d, g' d)).map (fun (a, _) => F a) = (unif (Fin 3)).map G := by
  rw [PMF.map_comp]; exact congrArg (PMF.map · _) (funext h)
theorem trits : Trit := fun t y hy ⟨a, ha⟩ => by
  have h : cubeRoot y ^ 3 = y := by
    rw [← ha]; exact cubeRoot_cube fun e => hy (by rw [← ha, e, zero_pow three_ne_zero])
  rw [trits_at hy h]
  exact map_first (F := fun a => tritOf y a (a ^ 2)) (tritOf_at fun e => hy (by rw [← h, e, zero_pow three_ne_zero]))

/-- Two trits as one digit on [0, 8]. -/
def digit : (Fin 2 → Fin 3) ≃ Fin 9 where
  toFun t := ⟨t 0 + 3 * t 1, by omega⟩
  invFun d := ![⟨d % 3, by omega⟩, ⟨d / 3, by omega⟩]
  left_inv := by decide
  right_inv := by decide
def digits : (Place → Fin 3) ≃ Vec 5 (Fin 9) × Vec 6 (Fin 9) :=
  (Equiv.curry _ _ _).trans ((Equiv.piCongrRight fun _ => digit).trans (Equiv.sumArrowEquivProdArrow _ _ _))
theorem unif_pair : unif (α × β) = (unif α).bind fun a => (unif β).map (a, ·) := by
  ext ⟨a, b⟩
  have one (a' : α) : ((unif β).map (a', ·)) (a, b) = if a = a' then unif β b else 0 := by
    rw [PMF.map_apply, tsum_eq_single b fun b' h => by simp [h.symm]]
    simp
  simp only [PMF.bind_apply, one, mul_ite, mul_zero]
  rw [tsum_eq_single a fun a' h => by simp [h.symm]]
  simp [ENNReal.mul_inv]
theorem key : Key := by
  let g (v : Vec 5 (Fin 9) × Vec 6 (Fin 9)) : Pair := (fun i => -4 + (v.1 i).val, fun i => -4 + (v.2 i).val)
  have e : keyOf = g ∘ digits := funext fun e => Prod.ext
    (funext fun i => by show _ = -4 + (((e (.inl i, 0)).val + 3 * (e (.inl i, 1)).val : ℕ) : ℤ); simp only [keyOf, trit]; push_cast; ring)
    (funext fun i => by show _ = -4 + (((e (.inr i, 0)).val + 3 * (e (.inr i, 1)).val : ℕ) : ℤ); simp only [keyOf, trit]; push_cast; ring)
  rw [Key, e, ← PMF.map_comp, unif_equiv, unif_pair, PMF.map_bind]
  show _ = PMF.bind (PMF.map _ _) fun a => PMF.bind (PMF.map _ _) fun b => PMF.pure (a, b)
  rw [PMF.bind_map]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.map_comp, comp_apply, PMF.bind_map]
  rfl
end Moulin.Gadgets
