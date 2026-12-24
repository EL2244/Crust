import LowerBounds.Seeds.Witness.Short
/-! # Witnesses for release, votes judged alone and the two doors

All examples share a value at degree two among four parties, and any three shares open it, so `q = 3` and `f = 1`. -/
noncomputable section
namespace LowerBounds.Seeds.Witness
open Finset

/-- A polynomial of degree two, given by its coefficients, evaluated at `x`. -/
def ev (u : ℚ × ℚ × ℚ) (x : ℚ) : ℚ := u.1 + u.2.1 * x + u.2.2 * x ^ 2

/-- Two polynomials of degree two that agree at three points are equal. -/
theorem quad_ext {a b c : ℚ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {u v : ℚ × ℚ × ℚ}
    (h1 : ev u a = ev v a) (h2 : ev u b = ev v b) (h3 : ev u c = ev v c) : u = v := by
  obtain ⟨u0, u1, u2⟩ := u; obtain ⟨v0, v1, v2⟩ := v
  simp only [ev] at h1 h2 h3
  have e2 : u2 = v2 := by
    have : (u2 - v2) * ((a - b) * (a - c) * (b - c)) = 0 := by
      linear_combination (b - c) * h1 - (a - c) * h2 + (a - b) * h3
    have hne : (a - b) * (a - c) * (b - c) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 hac)) (sub_ne_zero.2 hbc)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne)
  have e1 : u1 = v1 := by
    have : (u1 - v1) * (a - b) = 0 := by linear_combination h1 - h2 - (a ^ 2 - b ^ 2) * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab))
  have e0 : u0 = v0 := by linear_combination h1 - a * e1 - a ^ 2 * e2
  rw [e0, e1, e2]

theorem pne {a b : Fin 4} (h : a ≠ b) : pt a ≠ pt b := fun e => pt_ne h (by rw [e, sub_self])

theorem curve_share (w : ℚ × ℚ × ℚ) (i : Fin 4) : curve.share w i = ev w (pt i) := rfl
theorem curve_val (w : ℚ × ℚ × ℚ) : curve.val w = ev w 0 := by simp [curve, shamir, ev]

/-- The combiner of degree two reads only the shares of its set, so three true shares give the value. -/
theorem curve_opens (w : ℚ × ℚ × ℚ) (S : Finset (Fin 4)) (x : Fin 4 → ℚ) (hS : S.card = 3)
    (hx : ∀ i ∈ S, x i = curve.share w i) : curve.comb () S x = some (curve.val w) :=
  (curve.reads () S x (curve.share w) hx).trans (pins_control.1 w S hS)

/-! ## Release -/

/-- Party 0 is corrupt, and the set-up has left party 3 out by publishing its share. A party's secret and field are
its share, and `opn` interpolates. -/
def leftOut3 : Opening 4 3 (ℚ × ℚ × ℚ) ℚ ℚ ℚ ℚ {0} {3} where
  pub w := curve.share w 3
  sec := curve.share
  fld := curve.share
  val := curve.val
  opn _ S x := (curve.comb () S x).getD 0
  own _ _ s := s
  late p _ _ := p
  opens w S x hS hx := by rw [curve_opens w S x hS hx]; rfl
  owns _ _ := rfl
  lates w i hi := by rw [mem_singleton.1 hi]

/-- **Witness.** The share of party 1 or of party 2 opens the value, beside the corrupt share and the public one. -/
theorem release_witness : leftOut3.From {1} ∧ leftOut3.From {2} :=
  ⟨release.1 4 3 _ _ _ _ _ {0} {3} {1} leftOut3 (by decide) (by decide) (by decide),
    release.1 4 3 _ _ _ _ _ {0} {3} {2} leftOut3 (by decide) (by decide) (by decide)⟩

/-- **Control.** With one field fewer the value does not open: two worlds agree on the public data and the corrupt
share and differ in their values. -/
theorem release_control : ¬ leftOut3.From ∅ ∧ ∃ w w', leftOut3.pub w = leftOut3.pub w' ∧
    leftOut3.sec w 0 = leftOut3.sec w' 0 ∧ leftOut3.val w ≠ leftOut3.val w' := by
  have two : leftOut3.pub (0, 0, 0) = leftOut3.pub (4, -5, 1) ∧ leftOut3.sec (0, 0, 0) 0 = leftOut3.sec (4, -5, 1) 0 ∧
      leftOut3.val (0, 0, 0) ≠ leftOut3.val (4, -5, 1) := by
    simp [leftOut3, curve, shamir, pt]; norm_num
  refine ⟨fun h => two.2.2 ?_, _, _, two⟩
  have e1 := h (0, 0, 0) 0 (by simp)
  have e2 := h (4, -5, 1) 0 (by simp)
  rw [← e1, ← e2]
  refine congrArg (fun o => Option.getD o 0) (curve.reads () _ _ _ fun i hi => ?_)
  by_cases a : i ∈ ({0} : Finset (Fin 4))
  · simp only [mem_singleton.1 a]; exact two.2.1
  · have : i = 3 := (by simpa using hi : i = 0 ∨ i = 3).resolve_left (by simpa using a)
    subst this; simp only [if_neg a]; simp [leftOut3]; simpa [leftOut3] using two.1

/-! ## Votes judged alone -/

/-- Degree two, with every share published, as public key shares publish them to an unbounded observer. -/
def published : Sharing 4 (ℚ × ℚ × ℚ) (Fin 4 → ℚ) ℚ ℚ where
  pub := curve.share
  share := curve.share
  val := curve.val
  comb _ S x := curve.comb () S x
  reads _ S x y h := curve.reads () S x y h

/-- A vote passes if it is the published share. -/
def checkPublished (p : Fin 4 → ℚ) (i : Fin 4) (a : ℚ) : Prop := a = p i

/-- **Witness.** The check against published shares meets all premises of the bound on votes judged alone. -/
theorem alone_witness : 1 ≤ 3 ∧ 3 ≤ 4 ∧ (∀ w i, checkPublished (published.pub w) i (published.share w i)) ∧
    (∀ w S x, S.card = 3 → (∀ i ∈ S, checkPublished (published.pub w) i (x i)) →
      published.comb (published.pub w) S x = some (published.val w)) ∧
    (∀ p S x i a b v, S.card = 3 → i ∈ S → published.comb p S (Function.update x i a) = some v →
      published.comb p S (Function.update x i b) = some v → a = b) := by
  refine ⟨by norm_num, by norm_num, fun _ _ => rfl, fun w S x hS hx => curve_opens w S x hS hx, ?_⟩
  intro p S x i a b v hS hi ha hb
  simp only [published, curve, shamir, pickVal] at ha hb
  split_ifs at ha hb with h1 h2
  obtain ⟨j, k, hjk, hsub⟩ : ∃ j k, j ≠ k ∧ j ∈ S.erase i ∧ k ∈ S.erase i := by
    obtain ⟨j, k, hjk, e⟩ := card_eq_two.1 (show (S.erase i).card = 2 by rw [card_erase_of_mem hi, hS])
    exact ⟨j, k, hjk, by simp [e]⟩
  have fa := h1.choose_spec; have fb := h2.choose_spec
  have va := Option.some.inj ha; have vb := Option.some.inj hb
  have hj := mem_of_mem_erase hsub.1; have hk := mem_of_mem_erase hsub.2
  have hji := ne_of_mem_erase hsub.1; have hki := ne_of_mem_erase hsub.2
  have e := quad_ext (a := 0) (b := pt j) (c := pt k) (pt_pos j).symm (pt_pos k).symm (pne hjk)
    (u := h1.choose) (v := h2.choose)
    (by rw [← curve_val, ← curve_val]; simp only [curve, shamir] at va vb ⊢; rw [va, vb])
    (by have e1 := fa j hj; have e2 := fb j hj; rw [Function.update_of_ne hji] at e1 e2; simp only [ev]; linarith)
    (by have e1 := fa k hk; have e2 := fb k hk; rw [Function.update_of_ne hki] at e1 e2; simp only [ev]; linarith)
  have := fa i hi; have := fb i hi
  simp only [Function.update_self] at *
  rw [‹a = _›, ‹b = _›, e]

/-- Public data alone fixes the value, as the first two premises force. -/
theorem alone_fixes : published.Fixed 0 := by
  intro w w' _ _ hp _
  have e : ∀ i, ev w (pt i) = ev w' (pt i) := fun i => congrFun hp i
  show curve.val w = curve.val w'
  rw [quad_ext (pne (by decide : (0 : Fin 4) ≠ 1)) (pne (by decide : (0 : Fin 4) ≠ 2)) (pne (by decide : (1 : Fin 4) ≠ 2))
    (e 0) (e 1) (e 2)]

/-! ## The first door -/

/-- Degree two, where the public data is the value at a fifth point, `5`, as the hash of that value would be if the
hash were injective. The combiner takes the polynomial through three shares and checks the fifth point. -/
def fifthPin : Sharing 4 (ℚ × ℚ × ℚ) ℚ ℚ ℚ where
  pub w := ev w 5
  share := curve.share
  val := curve.val
  comb p S x := pickVal curve.val fun w => ev w 5 = p ∧ ∀ i ∈ S, x i = curve.share w i
  reads p S x y h := congrArg (pickVal curve.val)
    (funext fun w => propext (and_congr_right fun _ => forall₂_congr fun i hi => by rw [h i hi]))

theorem pt_five (i : Fin 4) : pt i ≠ 5 := by fin_cases i <;> norm_num [pt]

/-- Two polynomials of degree two with the same value at `5` that agree at the points of two parties are equal. -/
theorem fifth_two {w w' : ℚ × ℚ × ℚ} {A : Finset (Fin 4)} (hA : 2 ≤ A.card) (h5 : ev w 5 = ev w' 5)
    (h : ∀ i ∈ A, curve.share w i = curve.share w' i) : w = w' := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < A.card)
  exact quad_ext (pne hab) (pt_five a) (pt_five b) (h a ha) (h b hb) h5

/-- **Witness for the first door.** One public point beyond the shares makes the sharing correct and perfectly
unique. Public data and `q - f = 2` shares fix the value, and public data and one share do not. If the point is
published as the hash of its value, an attacker who cannot invert the hash needs two honest shares and not one. -/
theorem door_witness : fifthPin.Correct 3 ∧ fifthPin.Unique 3 1 ∧ fifthPin.Fixed 2 ∧ ¬ fifthPin.Fixed 1 := by
  have opens : ∀ w S x y, fifthPin.comb (fifthPin.pub w) S x = some y →
      ∀ T ⊆ S, 2 ≤ T.card → (∀ i ∈ T, x i = curve.share w i) → y = curve.val w := by
    intro w S x y hy T hT hc hx
    simp only [fifthPin, pickVal] at hy
    split_ifs at hy with hw
    rw [← Option.some.inj hy, fifth_two hc hw.choose_spec.1 fun i hi =>
      ((hw.choose_spec.2 i (hT hi)).symm.trans (hx i hi))]
  refine ⟨fun w S hS => ?_, fun w S F x y hS hF hx hy => ?_, fun w w' A hA hp h => ?_, fun h => ?_⟩
  · show fifthPin.comb (fifthPin.pub w) S (curve.share w) = some (curve.val w)
    have hw : ∃ w', ev w' 5 = fifthPin.pub w ∧ ∀ i ∈ S, curve.share w i = curve.share w' i := ⟨w, rfl, fun _ _ => rfl⟩
    have e : fifthPin.comb (fifthPin.pub w) S (curve.share w) = some (curve.val hw.choose) := dif_pos hw
    rw [e, opens w S (curve.share w) _ e S subset_rfl (by omega) fun _ _ => rfl]
  · exact opens w S x y hy (S \ F) sdiff_subset (by have := le_card_sdiff F S; omega) hx
  · show curve.val w = curve.val w'
    rw [fifth_two hA.ge hp h]
  · have := h (0, 0, 0) (5, -6, 1) {0} rfl (by simp [fifthPin, ev]; norm_num)
      (by simp [fifthPin, curve, shamir, pt]; norm_num)
    norm_num [fifthPin, curve, shamir] at this

end LowerBounds.Seeds.Witness
