import Gyre.Async.Statement.Sumcheck.Chain
/-! # The proofs of box P as affine forms, and what they hide

When a prover other than a dealer makes a proof of box P, the proof reads its claims and S_0 as affine forms of the
shared values. It treats its 2c + 4 masks as shared values of their own: the plan gives each proof the masks for its
step, run and position. This module writes such a proof on arbitrary affine forms, with challenges drawn from the
masked values.
- `chainMasked` gives an honest prover's masked values. `chainForm` gives the forms of F′, G′ and S′ under given
masked values.
- `chain_meets`: if the claims sum to S_0 at the place, the ends that the honest masked values give meet there.
- `shows_iff`: if 1 − ζ is a unit, the 2c + 2 masked values and the ends F′ and G′ take given values exactly when each mask
takes the value `masksFor`. `endShift` is the change of the masks that the proofs of hiding apply when the claims move.
- The lemmas from `bitWeight_mem` to `linL_mem` show that the values of the chain stay in a subalgebra S that holds
its inputs. -/

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole

open Gyre.Async.Whole.Chain

variable {K A ι : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- An affine form, given as its linear part and its constant. These pairs form an `A`-module. -/
abbrev AForm (K A ι : Type) [CommRing K] [CommRing A] [Algebra K A] := ((ι → A) →ₗ[K] A) × A

/-- This function turns a pair into the `Form` that the game uses, with the same linear part and constant. -/
def AForm.toForm (φ : AForm K A ι) : Form K A ι := ⟨φ.1, φ.2⟩

/-- The form that reads the value `w`. Its constant is zero. -/
def projF (w : ι) : AForm K A ι := (LinearMap.proj w, 0)

/-- The constant form with value `a`. Its linear part is zero. -/
def constF (a : A) : AForm K A ι := (0, a)

/-- This map evaluates a form at the values `x`, giving the linear part applied to `x` plus the constant. It is `A`-linear
in the form. -/
def evL (x : ι → A) : AForm K A ι →ₗ[A] A where
  toFun φ := φ.1 x + φ.2
  map_add' φ ψ := by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply]
    abel
  map_smul' a φ := by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add]

def linL (x : ι → A) : AForm K A ι →ₗ[A] A where
  toFun φ := φ.1 x
  map_add' φ ψ := by simp only [Prod.fst_add, LinearMap.add_apply]
  map_smul' a φ := by simp only [Prod.smul_fst, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]

theorem evL_apply (x : ι → A) (φ : AForm K A ι) : evL x φ = φ.1 x + φ.2 := rfl
theorem linL_apply (x : ι → A) (φ : AForm K A ι) : linL x φ = φ.1 x := rfl
theorem evL_proj (x : ι → A) (w : ι) : evL x (projF (K := K) w) = x w := by simp [evL, projF]
theorem linL_proj (x : ι → A) (w : ι) : linL x (projF (K := K) w) = x w := by simp [linL, projF]
theorem evL_const (x : ι → A) (a : A) : evL x (constF (K := K) (ι := ι) a) = a := by simp [evL, constF]
theorem linL_const (x : ι → A) (a : A) : linL x (constF (K := K) (ι := ι) a) = 0 := by simp [linL, constF]
theorem toForm_ev (φ : AForm K A ι) (x : ι → A) : φ.toForm.ev x = evL x φ := rfl
theorem toForm_lin (φ : AForm K A ι) (x : ι → A) : φ.toForm.lin x = linL x φ := rfl

/-- This function applies rules P1 to P3 to the claims `xw` and `yw`, with each claim's weight folded into `xw`. It also
takes the form `S0` of S_0 and the masks `mk`. It returns the forms of F′, G′ and S′ (for `e` = 0, 1, 2) under the
masked values `v`. The challenges r_k come from `v` through `rnd`, and ζ is `zeta v`. Masking a value publishes the
value minus its own mask at the place. So the j-th value that the chain masks is the form of mask j plus the j-th
masked value. The masks with indices 2m + 2 and 2m + 3 serve as `al` and `be`. -/
def chainForm (h : A) (m : ℕ) (rnd : List A → A) (zeta : List A → A) (xw yw : ℕ → AForm K A ι) (S0 : AForm K A ι)
    (mk : ℕ → ι) (v : List A) (e : ℕ) : Form K A ι :=
  (ends h m (chal rnd v) (zeta v) xw yw S0 (fun j => projF (mk j) + constF (v.getD j 0)) (projF (mk (2 * m + 2)))
    (projF (mk (2 * m + 3))) e).toForm

/-- The masked values that an honest prover publishes when the values at the place are `x`. The claims are evaluated at
`x`, and the masks with indices 2m + 2 and 2m + 3 serve as `al` and `be`. -/
def chainMasked (m : ℕ) (rnd : List A → A) (xw yw : ℕ → AForm K A ι) (mk : ℕ → ι) (x : ι → A) : List A :=
  hMasked rnd (fun r j => trueMasked m r (fun t => evL x (xw t)) (fun t => evL x (yw t)) (x (mk (2 * m + 2)))
    (x (mk (2 * m + 3))) j) (fun n => x (mk n)) (2 * m + 2)

variable (h : A) (m : ℕ) (rnd zeta : List A → A) (xw yw : ℕ → AForm K A ι) (S0 : AForm K A ι) (mk : ℕ → ι)

theorem chainForm_ev (v : List A) (e : ℕ) (x : ι → A) :
    (chainForm h m rnd zeta xw yw S0 mk v e).ev x = ends h m (chal rnd v) (zeta v) (fun t => evL x (xw t))
      (fun t => evL x (yw t)) (evL x S0) (fun j => x (mk j) + v.getD j 0) (x (mk (2 * m + 2))) (x (mk (2 * m + 3)))
      e := by
  rw [chainForm, toForm_ev, ends_map]
  simp only [map_add, evL_proj, evL_const]

theorem chainForm_lin (v : List A) (e : ℕ) (x : ι → A) :
    (chainForm h m rnd zeta xw yw S0 mk v e).lin x = ends h m (chal rnd v) (zeta v) (fun t => linL x (xw t))
      (fun t => linL x (yw t)) (linL x S0) (fun j => x (mk j)) (x (mk (2 * m + 2))) (x (mk (2 * m + 3))) e := by
  rw [chainForm, toForm_lin, ends_map]
  simp only [map_add, linL_proj, linL_const, add_zero]

theorem chainMasked_length (x : ι → A) : (chainMasked m rnd xw yw mk x).length = 2 * m + 2 :=
  hMasked_length _ _ _ _

theorem trueMasked_prefix (x y : ℕ → A) (al be : A) : ∀ j (r r' : Fin m → A),
    (∀ b : Fin m, 2 * b.1 + 2 ≤ j → r b = r' b) → trueMasked m r x y al be j = trueMasked m r' x y al be j :=
  fun _ _ _ hr => trueMasked_congr m x y al be hr

theorem chain_meets (h2 : 2 * h = 1) (x : ι → A)
    (hS : ∑ s ∈ Finset.range (2 ^ m), evL x (xw s) * evL x (yw s) = evL x S0) :
    (chainForm h m rnd zeta xw yw S0 mk (chainMasked m rnd xw yw mk x) 0).ev x *
        (chainForm h m rnd zeta xw yw S0 mk (chainMasked m rnd xw yw mk x) 1).ev x =
      (chainForm h m rnd zeta xw yw S0 mk (chainMasked m rnd xw yw mk x) 2).ev x := by
  simp only [chainForm_ev]
  refine honest_ends h2 m _ _ _ _ _ _ _ hS _ fun j hj => ?_
  rw [chainMasked, hMasked_getD _ _ _ (trueMasked_prefix m _ _ _ _) _ hj, add_sub_cancel]

theorem hMasked_eq {rnd : List A → A} {tm : (Fin m → A) → ℕ → A} {mask : ℕ → A}
    (htm : ∀ j (r r' : Fin m → A), (∀ b : Fin m, 2 * b.1 + 2 ≤ j → r b = r' b) → tm r j = tm r' j) {v : List A}
    {n : ℕ} (hv : v.length = n) (h : ∀ j < n, v.getD j 0 = tm (chal rnd v) j - mask j) : hMasked rnd tm mask n = v := by
  have key : ∀ k ≤ n, hMasked rnd tm mask k = v.take k := by
    intro k hk
    induction k with
    | zero => simp [hMasked]
    | succ k ih =>
      rw [hMasked, ih (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true]
      have e := h k (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at e
      rw [e]
      congr 1
      refine htm k _ _ fun b hb => ?_
      simp only [chal]
      rw [List.take_take, min_eq_left (by omega)]
  rw [key n le_rfl, List.take_of_length_le (by omega)]

theorem sumAfter_congr {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (h : R) (m : ℕ) (r : Fin m → R)
    (S0 : V) {g g' : ℕ → V} (hg : ∀ j < 2 * m, g j = g' j) : ∀ k ≤ m, sumAfter h m r S0 g k = sumAfter h m r S0 g' k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumAfter]
    rw [dif_pos (by omega), dif_pos (by omega), sumAfter_congr h m r S0 hg k (by omega), hg (2 * k) (by omega),
      hg (2 * k + 1) (by omega)]

theorem solve_mask {R : Type} [CommRing R] {ζ : R} (hζ : IsUnit (1 - ζ)) (F F0 al : R) :
    al + ζ * (F - al) = F0 ↔ al = Ring.inverse (1 - ζ) * (F0 - ζ * F) := by
  have h1 := Ring.mul_inverse_cancel _ hζ
  constructor
  · intro e
    rw [← e]
    linear_combination (-al) * h1
  · intro e
    rw [e]
    linear_combination (F0 - ζ * F) * h1

theorem three_zero {R : Type} [CommRing R] {h ζ u : R} (h2 : 2 * h = 1) (hu : (1 - ζ) * u = 1) (σ : R) :
    throughThree h (u * (ζ * (ζ - 2) * σ)) σ (-(u * (ζ * (ζ - 2) * σ))) ζ = 0 := by
  simp only [throughThree, smul_eq_mul]
  linear_combination ((1 - ζ) * u * (ζ * (ζ - 2) * σ)) * h2 + (ζ * (ζ - 2) * σ) * hu

noncomputable def masksFor (xb yb : ℕ → A) (v : List A) (F0 G0 : A) (n : ℕ) : A :=
  if n < 2 * m + 2 then
    trueMasked m (chal rnd v) xb yb (Ring.inverse (1 - zeta v) * (F0 - zeta v * extendAt m xb (chal rnd v)))
      (Ring.inverse (1 - zeta v) * (G0 - zeta v * extendAt m yb (chal rnd v))) n - v.getD n 0
  else if n = 2 * m + 2 then Ring.inverse (1 - zeta v) * (F0 - zeta v * extendAt m xb (chal rnd v))
  else Ring.inverse (1 - zeta v) * (G0 - zeta v * extendAt m yb (chal rnd v))

theorem shows_iff (hζ : ∀ v, IsUnit (1 - zeta v)) (x : ι → A) (v : List A) (F0 G0 : A) :
    (chainMasked m rnd xw yw mk x = v ∧ (chainForm h m rnd zeta xw yw S0 mk v 0).ev x = F0 ∧
        (chainForm h m rnd zeta xw yw S0 mk v 1).ev x = G0) ↔
      v.length = 2 * m + 2 ∧ ∀ n < 2 * m + 4,
        x (mk n) = masksFor m rnd zeta (fun t => evL x (xw t)) (fun t => evL x (yw t)) v F0 G0 n := by
  simp only [chainForm_ev, ends, smul_eq_mul, solve_mask (hζ v), chainMasked]
  generalize (fun t => evL x (xw t)) = xb
  generalize (fun t => evL x (yw t)) = yb
  have hp := trueMasked_prefix m xb yb (x (mk (2 * m + 2))) (x (mk (2 * m + 3)))
  constructor
  · rintro ⟨hv, ha, hb⟩
    refine ⟨by rw [← hv, hMasked_length], fun n hn => ?_⟩
    unfold masksFor
    split_ifs with h1 h2
    · have e := hMasked_getD rnd _ (fun n => x (mk n)) hp (2 * m + 2) h1
      rw [hv] at e
      rw [e, ← ha, ← hb, sub_sub_cancel]
    · rw [h2, ha]
    · rw [show n = 2 * m + 3 by omega, hb]
  · rintro ⟨hlen, hmk⟩
    have ha := hmk (2 * m + 2) (by omega)
    have hb := hmk (2 * m + 3) (by omega)
    rw [masksFor, if_neg (by omega), if_pos rfl] at ha
    rw [masksFor, if_neg (by omega), if_neg (by omega)] at hb
    refine ⟨hMasked_eq m hp hlen fun j hj => ?_, ha, hb⟩
    rw [hmk j (by omega), masksFor, if_pos hj, ← ha, ← hb, sub_sub_cancel]

noncomputable def endShift (lx ly : ℕ → A) (lS : A) (v : List A) (n : ℕ) : A :=
  if n < 2 * m then 0
  else if n = 2 * m then
    Ring.inverse (1 - zeta v) * (zeta v * (zeta v - 2) * sumAfter h m (chal rnd v) lS (fun _ => 0) m)
  else if n = 2 * m + 1 then
    -(Ring.inverse (1 - zeta v) * (zeta v * (zeta v - 2) * sumAfter h m (chal rnd v) lS (fun _ => 0) m))
  else if n = 2 * m + 2 then Ring.inverse (1 - zeta v) * (0 - zeta v * extendAt m lx (chal rnd v))
  else Ring.inverse (1 - zeta v) * (0 - zeta v * extendAt m ly (chal rnd v))

end Gyre.Async.Whole

namespace Gyre.Async.Whole

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

open Gyre.Async.Whole.Chain

section Inside

variable (S : Subalgebra K A)

theorem bitWeight_mem {m : ℕ} {p : Fin m → A} (hp : ∀ b, p b ∈ S) (s : ℕ) : bitWeight m p s ∈ S :=
  Subalgebra.prod_mem _ fun b _ => by split_ifs; exacts [hp b, sub_mem (one_mem _) (hp b)]

theorem extendAt_mem {m : ℕ} {v : ℕ → A} {p : Fin m → A} (hv : ∀ s, v s ∈ S) (hp : ∀ b, p b ∈ S) :
    extendAt m v p ∈ S :=
  sum_mem fun s _ => by rw [smul_eq_mul]; exact mul_mem (bitWeight_mem S hp s) (hv s)

theorem roundValue_mem {m k : ℕ} {r : Fin m → A} {x y : ℕ → A} {Z : A} (hr : ∀ b, r b ∈ S) (hx : ∀ t, x t ∈ S)
    (hy : ∀ t, y t ∈ S) (hZ : Z ∈ S) : roundValue m r x y k Z ∈ S := by
  have hp : ∀ t b, roundPoint m r k Z t b ∈ S := fun t b => by
    simp only [roundPoint]
    split_ifs
    exacts [hr b, hZ, one_mem _, zero_mem _]
  exact sum_mem fun t _ => mul_mem (extendAt_mem S hx (hp t)) (extendAt_mem S hy (hp t))

theorem trueMasked_mem {m : ℕ} {r : Fin m → A} {x y : ℕ → A} {al be : A} (hr : ∀ b, r b ∈ S) (hx : ∀ t, x t ∈ S)
    (hy : ∀ t, y t ∈ S) (hal : al ∈ S) (hbe : be ∈ S) (j : ℕ) : trueMasked m r x y al be j ∈ S := by
  have h2 : (2 : A) ∈ S := by simp
  simp only [trueMasked]
  split_ifs
  · exact roundValue_mem S hr hx hy (zero_mem _)
  · exact roundValue_mem S hr hx hy h2
  · exact mul_mem hal hbe
  · exact mul_mem (add_mem hal (mul_mem h2 (sub_mem (extendAt_mem S hx hr) hal)))
      (add_mem hbe (mul_mem h2 (sub_mem (extendAt_mem S hy hr) hbe)))

theorem throughThree_mem {h g0 g1 g2 Z : A} (hh : h ∈ S) (h0 : g0 ∈ S) (h1 : g1 ∈ S) (h2 : g2 ∈ S) (hZ : Z ∈ S) :
    throughThree h g0 g1 g2 Z ∈ S := by
  have e1 : Z - 1 ∈ S := sub_mem hZ (one_mem _)
  have e2 : Z - 2 ∈ S := sub_mem hZ (by simp)
  simp only [throughThree, smul_eq_mul]
  exact add_mem (sub_mem (mul_mem (mul_mem (mul_mem hh e1) e2) h0) (mul_mem (mul_mem hZ e2) h1))
    (mul_mem (mul_mem (mul_mem hh hZ) e1) h2)

theorem sumAfter_mem {h : A} {m : ℕ} {r : Fin m → A} {S0 : A} {g : ℕ → A} (hh : h ∈ S) (hr : ∀ b, r b ∈ S)
    (hS0 : S0 ∈ S) (hg : ∀ j, g j ∈ S) : ∀ k, sumAfter h m r S0 g k ∈ S
  | 0 => hS0
  | k + 1 => by
    simp only [sumAfter]
    split_ifs
    · exact throughThree_mem S hh (hg _) (sub_mem (sumAfter_mem hh hr hS0 hg k) (hg _)) (hg _) (hr _)
    · exact zero_mem _

theorem getD_mem {v : List A} (hv : ∀ a ∈ v, a ∈ S) (n : ℕ) : v.getD n 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  cases e : v[n]? with
  | none => exact zero_mem _
  | some a => exact hv a (List.mem_of_getElem? e)

theorem linL_mem {ι} {φ : AForm K A ι} (h : ∀ x, evL x φ ∈ S) (x : ι → A) : linL x φ ∈ S := by
  have e : linL x φ = evL x φ - evL 0 φ := by simp [evL_apply, linL_apply]
  rw [e]
  exact sub_mem (h x) (h 0)

end Inside

end Gyre.Async.Whole
