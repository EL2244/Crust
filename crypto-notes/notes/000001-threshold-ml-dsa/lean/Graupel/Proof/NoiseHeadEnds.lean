import Graupel.Proof.NoiseHeadRows
import Graupel.Proof.NoiseSlotCallRules
noncomputable section
namespace Graupel.Proof.Noise.Slots.Outs
open Finset Function Graupel.Proof.Rows
open Graupel (maskSpot)

theorem factor_x : ((xFactor / gone 7 1 : U) : ZMod P4) = keyRowFactor := by
  simp only [xFactor, signFactor, div_div]
  rw [div_eq_mul_inv, Units.val_mul, ← ZMod.inv_coe_unit, unitOf_coe (by norm_num)]
  simp only [Units.val_mul, gone_coe]
  decide +kernel
theorem factor_u : ((xFactor * (1 / gone 8 1) / gone 7 1 : U) : ZMod P4) = keyRowFactor * (chainPrime 7 : ZMod P4)⁻¹ := by
  rw [mul_div_right_comm, Units.val_mul, factor_x, one_div, ← ZMod.inv_coe_unit, gone_coe]; rfl

variable {r : Run} {a b : Ct} {l : ℕ} {f : U} {v : Values}
variable [hF : Fact First]
theorem gives_sbar (i) : Gives r (do rescale ⟨← emit (.sbar i), 8, 1, 4⟩ 1)
    (Has r · 7 (1 / gone 8 1) 4 (slots (RingSk.element (keyRowSum i r.s)))) :=
  (gives_emit _).bind fun w hw =>
    gives_rescale (l := 8) ⟨rfl, rfl, rfl, by simpa [Run.val] using near_of_dvd le_rfl hw⟩ le_rfl 1
theorem gives_raised {o g} (h : Has r a 7 f 1 (whole o)) (hf : HotFactor f) (hg : g = xFactor) : Gives r (raise a) fun c =>
    Has r { c with factor := g } 7 xFactor 4 (whole fun s => 769 ^ 3 * 259 * o s) := by
  subst hg
  refine (gives_raise a).mono fun c hc => (hc.relabel (.of_eq (funext fun s => ?_))).cast h.level rfl rfl
  obtain ⟨u, hu, ht⟩ := (hF.out.1.2.2.2.2.1 s).2.2.1
  obtain ⟨c, hc⟩ := near_iff.1 h.near s
  obtain ⟨d, hd⟩ := hf
  have h4 : (769 : PairRing) ^ 4 = 0 := by decide +kernel
  have h7 : (7 * u : PairRing) = 769 * (7 * u / 769 : ℕ) + 1 := by exact_mod_cast congrArg Nat.cast (by omega)
  have hd := congrArg (algebraMap _ PairRing) (sub_eq_iff_eq_add.1 hd)
  simp only [map_add, map_mul, map_pow, map_ofNat] at hd
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Algebra.smul_def, h.factor, ht, hd, sub_eq_iff_eq_add.1 hc, whole]
  push_cast
  generalize algebraMap _ PairRing xFactor.val = X
  generalize algebraMap _ PairRing d = D
  generalize ((7 * u / 769 : ℕ) : PairRing) = m at h7
  linear_combination (259 * X * 769 ^ 3 * o s * ((7 * u) ^ 2 + 7 * u + 1)) * h7 +
    (259 * X * o s * m * ((7 * u) ^ 2 + 7 * u + 1) + 259 * 343 * X * u ^ 3 * c + D * u ^ 3 * (o s + 769 * c)) * h4
theorem gives_wide (hS : Spelt) {A B} (ha : Has r a 7 f 4 (whole A)) (hb : Has r b 7 f 4 (whole B)) : Gives r (do
    toCoefficients (← add a (← ptdot b [(b, fun _ => ∑ i ∈ .range 6, (-1) ^ i * RingSk.ofOk RingOk.zeta7 ^ 3 ^ i)])))
    (Has r · 7 f 4 (packed A B)) :=
  (gives_ptmul hb (p := fun _ => ∑ i ∈ .range 6, (-1) ^ i * RingSk.ofOk RingOk.zeta7 ^ 3 ^ i) (q := 0) (u := fun _ => ⟨0, pairDelta⟩)
    (.of_eq (funext fun s => (hF.out.1.2.2.2.2.1 s).2.1)) near_zero).bind fun _ h => (gives_add ha h).bind fun z hz =>
    (hS r z f _ hz).mono fun _ k => k.cast rfl rfl (funext fun s => by simp [packed, whole])
theorem shows_all (h : Has r a l (xFactor * (1 / gone 8 1) / gone 7 1) 4 v) (x : Fin 256 → ℤ)
    (hx : ∀ i, 2 * keyRowCofactor * ∑ q : Fin 3 × Fin 20, (algebraMap _ _ (keyRowFactor * (chainPrime 7 : ZMod P4)⁻¹) *
      coef (fun a => v (q.1, q.2, a)) i).re = Q * x i) : Shows 1 Q (r.vs a.wire) .univ x :=
  hF.out.2.2.2.2.2.2.1 _ _ x fun i _ => by
    simp only [onRow, slots_val h, Pi.smul_apply, Units.smul_def, Algebra.smul_def, coef_mul, factor_u, hx]
omit hF

theorem source_wire : ∀ (k : Fin 7) j, (noncePlace k j).1 = 0 ∧ (nonceSource k j).1 = 0 ∧ (nonceSource k j).2.2 = 0 ∨
    (noncePlace k j).1 = 1 ∧ (nonceSource k j).1 = 0 ∧ (nonceSource k j).2.2 = 1 ∨ (noncePlace k j).1 = 2 ∧ (nonceSource k j).1 = 1 ∧ (nonceSource k j).2.2 = 0 ∨
    (noncePlace k j).1 = 3 ∧ (nonceSource k j).1 = 1 ∧ (nonceSource k j).2.2 = 1 ∧
      ∀ k' : Fin 7, ¬ (0 = k'.val / 3 ∧ (noncePlace k j).2 = (maskSpot k' 0 false).1) := by decide +kernel
theorem source_early : ∀ (k : Fin 7), k.val < 6 → let i := Fin.ofNat 5 (k % 3)
    ¬ 3 ≤ i.val ∧ ∀ j, (nonceSource (if i.val < 3 then i.val else 6) j).2 = (nonceSource k j).2 ∧ (nonceSource k j).1 = k / 3 := by
  decide +kernel
theorem hot_row : ∀ k : Fin 7, slotRow ([5, 11, 17].getD (k % 3) 0) + 20 * (k / 3) = row (.ofNat 3 (k / 3), (maskSpot k 0 false).1) ∧
    (Fin.ofNat 3 (k / 3)).val = k / 3 := by decide +kernel

variable {n : Fin 4 → Slot → ℤ} {o : Slot → ℤ}
def lower (n : Fin 4 → Slot → ℤ) : Fin 2 → Slot → ℤ := ![n 0, n 2]
def upper (n : Fin 4 → Slot → ℤ) (o : Slot → ℤ) : Fin 2 → Slot → ℤ := ![n 1, fun s => n 3 s + 769 ^ 3 * 259 * o s]
open Classical in
theorem wire (ho : ∀ s, if Used 3 s then o s = 0 else n 3 s = 0) (k : Fin 7) (j a) :
    (if (nonceSource k j).2.2 = 0 then lower n (.ofNat 2 (nonceSource k j).1) else upper n o (.ofNat 2 (nonceSource k j).1))
      (0, (noncePlace k j).2, a) = n (noncePlace k j).1 (0, (noncePlace k j).2, a) := by
  rcases source_wire k j with ⟨h, g, p⟩ | ⟨h, g, p⟩ | ⟨h, g, p⟩ | ⟨h, g, p, e⟩ <;> rw [h, g, p]
  iterate 3 rfl
  have := ho (0, (noncePlace k j).2, a)
  rw [if_pos (.inr e)] at this
  exact (show n 3 _ + _ * o _ = _ by rw [this, mul_zero, add_zero])
variable [hF : Fact First] {A B : Fin 2 → Slot → ℤ} {wide : Fin 2 → Ct} {sbar : Fin 5 → Ct}
theorem gives_u (hw : ∀ g, Has r (wide g) 7 xFactor 4 (packed (A g) (B g)))
    (hs : ∀ i, Has r (sbar i) 7 (1 / gone 8 1) 4 (slots (RingSk.element (keyRowSum i r.s)))) (k : Fin 7) :
    Gives r (if k.val < 6 then mul (wide (.ofNat 2 (k / 3))) (sbar (.ofNat 5 (k % 3))) 1 else
      mulSum [(wide 0, sbar 3), (wide 1, sbar 4)] none 7 ((wide 0).factor * (sbar 3).factor) 4 mid 1)
    fun c => Shows 1 Q (r.vs c.wire) .univ fun i => 40 * ∑ j, six j * polyMul (fun a => (if (nonceSource k j).2.2 = 0 then
      A (.ofNat 2 (nonceSource k j).1) else B (.ofNat 2 (nonceSource k j).1)) (0, (noncePlace k j).2, a)) (polyConj (keyPolynomial r.s j)) i := by
  split_ifs with h
  · refine (gives_mul (hw _) (hs _) le_rfl 1 _).mono fun c hc => shows_all hc _ fun i => ?_
    obtain ⟨h3, e⟩ := source_early k h
    rw [sum_sbar _ _ _ k _ _ fun j => (e j).1]
    simp only [h3, false_and, if_false, (e _).2]
  · obtain rfl : k = 6 := by omega
    refine (gives_mulSum _ _ _ _ _ _ le_rfl (by simp [(hw _).factor, (hs _).factor]) (by simp)).mono fun c hc =>
      shows_all (hc.cast rfl (by rw [(hw _).factor, (hs _).factor]) rfl) _ fun i => ?_
    simp only [List.map, List.sum_cons, List.sum_nil, Option.elim, add_zero]
    simp only [(hw _).val, (hs _).val, Pi.add_apply, coef_add, mul_add, QuadraticAlgebra.re_add, sum_add_distrib]
    rw [sum_sbar _ _ 3 6 _ _ (by decide), sum_sbar _ _ 4 6 _ _ (by decide), ← mul_add, ← Int.cast_add, ← mul_add,
      ← sum_add_distrib]
    refine congrArg (_ * ·) (congrArg Int.cast (congrArg (40 * ·) (sum_congr rfl fun j _ => ?_)))
    have e : (nonceSource 6 j).1 = 0 ∨ (nonceSource 6 j).1 = 1 := by revert j; decide
    rcases e with e | e <;> simp [e]
theorem shows_x {A B} (h : Has r a 6 (xFactor / gone 7 1) 4 (packed A B)) (k : Fin 7) (j) (x : Fin 256 → ℤ)
    (hx : ∀ i, (if (nonceSource k j).2.2 = 0 then A else B) (0, (noncePlace k j).2, i) = x i) :
    Shows (xWeights k j) Q (r.vs a.wire) .univ fun i => (32876 * if j.val < 5 then 6 else 1) * x i := by
  rw [show xWeights k j = _ from hF.out.2.2.2.2.2.1 k j, ((source_row k j).1 _).2 rfl, ← factor_x]
  refine shows_row (slots_val h) _ (source_row k j).2 _ _ fun i => ?_
  rw [hx]
  simp only [Int.cast_mul, Int.cast_ite, Int.cast_ofNat, Int.cast_one]
open Classical in
theorem shows_hot (h : Has r a 6 (xFactor / gone 7 1) 4 (packed (lower n 1) (upper n o 1)))
    (ho : ∀ s, if Used 3 s then o s = 0 else n 3 s = 0) (k : Fin 7) : Shows (hotWeights k) Q (r.vs a.wire) .univ
    fun i => 769 ^ 3 * o (.ofNat 3 (k / 3), (maskSpot k 0 false).1, i) := by
  rw [hotWeights, (hot_row k).1, ← factor_x]
  refine shows_row (slots_val h) _ (.inr rfl) _ _ fun i => ?_
  have := ho (.ofNat 3 (k / 3), (maskSpot k 0 false).1, i)
  rw [if_neg fun h => h.elim (by simp) fun h => h k ⟨(hot_row k).2, rfl⟩] at this
  have inv : (inverseMod 259 769 : ZMod P4) * (769 ^ 3 * 259) = 769 ^ 3 := by decide +kernel
  simp only [one_ne_zero, if_false, upper, Matrix.cons_val_one, Matrix.cons_val_zero, this]
  push_cast
  linear_combination (-(o (.ofNat 3 (k / 3), (maskSpot k 0 false).1, i) : ZMod P4)) * inv

theorem gives_ends (hS : Spelt) {x : Fin 4 → Ct} {hot : Ct} (hx : ∀ w, Has r (x w) 7 xFactor 4 (whole (n w)))
    (hh : Gives r (raise hot) fun c => Has r { c with factor := (x 3).factor } 7 xFactor 4 (whole fun s => 769 ^ 3 * 259 * o s)) :
    Gives r (finish x hot) fun e => (∀ g, Has r (e.x g) 6 (xFactor / gone 7 1) 4 (packed (lower n g) (upper n o g))) ∧
      (∀ k : Fin 7, Shows 1 Q (r.vs (e.u k).wire) .univ fun i => 40 * ∑ j, six j * polyMul (fun a => (if (nonceSource k j).2.2 = 0
        then lower n (.ofNat 2 (nonceSource k j).1) else upper n o (.ofNat 2 (nonceSource k j).1)) (0, (noncePlace k j).2, a))
        (polyConj (keyPolynomial r.s j)) i) ∧ Has r e.holder 6 (xFactor / gone 7 1) 4 (packed (lower n 1) (upper n o 1)) := by
  refine (Gives.each gives_sbar).bind fun sbar hs => hh.bind fun c hc => Gives.bind (gives_add (hx 3) hc) fun last hl => ?_
  have one : ∀ g, Has r (![x 0, x 2] g) 7 xFactor 4 (whole (lower n g)) := Fin.forall_fin_two.2 ⟨hx 0, hx 2⟩
  have two : ∀ g, Has r (![x 1, last] g) 7 xFactor 4 (whole (upper n o g)) :=
    Fin.forall_fin_two.2 ⟨hx 1, hl.cast rfl rfl (funext fun s => by simp [whole, upper])⟩
  exact Gives.bind (Gives.each fun g => gives_wide hS (one g) (two g)) fun wide hw =>
    (Gives.each fun g => gives_rescale (hw g) le_rfl 1).bind fun under hu => (Gives.each (gives_u hw hs)).bind fun u hk =>
    (Gives.each fun g => gives_ks1 (hu g) le_rfl).bind fun y hy => .pure ⟨hy, hk, hu 1⟩
end Graupel.Proof.Noise.Slots.Outs
