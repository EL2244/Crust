import Pingo.Relation.Statement.Equations
import Pingo.Relation.Proof.Entries
import Common.Tools.RingConj

/-! # The weighted sum of the equations is one inner product -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores Common.Negacyclic
variable {R : Type} [CommRing R]

theorem spin_eq (c : Fin 256 → ℤ) (x : Fin 256 → R) : spin c x = mul (fun k => (c k : R)) x := funext fun k => by
  simp only [spin, mul]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

theorem adjoint_eq (c : Fin 256 → ℤ) : (fun k => (adjoint c k : R)) = conj fun k => (c k : R) := funext fun k => by
  simp only [adjoint, conj]; split_ifs <;> simp

theorem conj_whole (κ : Fin 128 → R) : conj (whole κ) = whole κ := funext fun m => by
  by_cases h0 : m = 0
  · subst h0; rfl
  have hv : (-m).val = 256 - m.val := by rw [Fin.val_neg, if_neg h0]
  have hm : m.val ≠ 0 := fun e => h0 (Fin.ext e)
  have := m.2
  rw [conj, if_neg h0]
  unfold whole
  by_cases h1 : m.val < 128
  · rw [dif_neg (by omega), dif_pos (by omega), dif_pos h1, neg_neg]
    congr 1; exact Fin.ext (by simp only [hv]; omega)
  by_cases h2 : 128 < m.val
  · rw [dif_pos (by omega), dif_neg h1, dif_pos h2]
    congr 2; exact Fin.ext hv
  · rw [dif_neg (by omega), dif_neg (by omega), dif_neg h1, dif_neg h2, neg_zero]

/-- An inner product of a self-adjoint element with the element of 128 coefficients. -/
theorem dot_whole (κ : Fin 128 → R) {g : Fin 256 → R} (hg : conj g = g) :
    ∑ k, whole κ k * g k = ∑ t : Fin 128, κ t * ((if t = 0 then 1 else 2) * g (t.castLE (by omega))) := by
  have neg {k : Fin 256} (hk : k ≠ 0) : g (-k) = -g k := by
    have := congrFun hg k; rw [conj, if_neg hk] at this; rw [← this, neg_neg]
  have split : ∑ k, whole κ k * g k = ∑ t : Fin 128, whole κ (t.castAdd 128) * g (t.castAdd 128) +
      ∑ t : Fin 128, whole κ (t.natAdd 128) * g (t.natAdd 128) := Fin.sum_univ_add (a := 128) (b := 128) _
  rw [split, ← Equiv.sum_comp (Equiv.neg (Fin 128)) fun t => whole κ (t.natAdd 128) * g (t.natAdd 128), ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have lo : whole κ (t.castAdd 128) = κ t := by unfold whole; rw [dif_pos (by simp)]; rfl
  have same : (t.castAdd 128 : Fin 256) = t.castLE (by omega) := rfl
  rw [lo, Equiv.neg_apply]
  by_cases h0 : t = 0
  · subst h0
    have : whole κ ((-0 : Fin 128).natAdd 128) = 0 := by unfold whole; rw [dif_neg (by decide), dif_neg (by decide)]
    rw [this, if_pos rfl, same]; ring
  · have hv : (-t).val = 128 - t.val := by rw [Fin.val_neg, if_neg h0]
    have hm : t.val ≠ 0 := fun e => h0 (Fin.ext e)
    have ht := t.2
    have k0 : (t.castLE (by omega) : Fin 256) ≠ 0 := fun e => hm (congrArg Fin.val e)
    have up : ((-t).natAdd 128 : Fin 256) = -(t.castLE (by omega) : Fin 256) := Fin.ext (by
      rw [Fin.val_neg, if_neg k0]; simp only [Fin.val_natAdd, hv, Fin.val_castLE]; omega)
    have hw := congrFun (conj_whole κ) (t.castLE (by omega))
    rw [conj, if_neg k0, ← same, lo, same] at hw
    rw [up, neg k0, if_neg h0, same, ← hw]; ring

theorem norm_holds : Norm := fun R _ P s => by
  have hf : conj (s.form P) = s.form P := by
    simp only [Shared.form, Shared.kc, spin_eq, adjoint_eq, Common.Negacyclic.conj_mul, conj_conj, conj_whole]
    rw [← mul_assoc', ← mul_assoc', Common.Negacyclic.mul_comm' (conj _)]
  rw [← dot_whole s.kappa hf]
  simp only [Shared.form, Shared.kc, spin_eq, adjoint_eq, sq]
  rw [dot_mul_adjoint]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem length_xs (P : Public) (s : Shared R) (last : R) : (xs P s last).length = 437 := by
  simp only [xs, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]

theorem length_ys (P : Public) (s : Shared R) (γ : Rule → R) : (ys P s γ).length = 437 := by
  simp only [ys, List.length_append, List.length_ofFn, List.length_cons, List.length_nil]

theorem counts_holds : Counts := by
  have c : Fintype.card Rule = 37 := by decide +kernel
  refine ⟨bijOn_of_card _ _ ?_ ?_ c, c, fun R _ P s γ last => ⟨length_xs P s last, length_ys P s γ⟩⟩
  · unfold Function.Injective; decide +kernel
  · decide +kernel

theorem sum_getD (n : ℕ) : ∀ (l l' : List R), l.length ≤ n →
    ∑ p : Fin n, l.getD p 0 * l'.getD p 0 = (List.zipWith (· * ·) l l').sum := by
  induction n with
  | zero => intro l l' h; simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]
  | succ n ih =>
    rintro (_ | ⟨a, l⟩) (_ | ⟨b, l'⟩) h
    · simp
    · simp
    · simp
    · rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, List.zipWith_cons_cons,
        List.sum_cons]
      rw [ih l l' (by simpa using h)]

theorem sum_zip_append {l₁ l₂ m₁ m₂ : List R} (h : l₁.length = m₁.length) :
    (List.zipWith (· * ·) (l₁ ++ l₂) (m₁ ++ m₂)).sum =
      (List.zipWith (· * ·) l₁ m₁).sum + (List.zipWith (· * ·) l₂ m₂).sum := by
  rw [List.zipWith_append h, List.sum_append]

theorem sum_zip_ofFn {n : ℕ} (g h : Fin n → R) :
    (List.zipWith (· * ·) (List.ofFn g) (List.ofFn h)).sum = ∑ i, g i * h i := by
  rw [← sum_getD n _ _ (by simp)]
  exact sum_congr rfl fun i _ => by simp [List.getD_eq_getElem?_getD]

theorem sum_rule {M : Type} [AddCommMonoid M] (g : Rule → M) : ∑ ρ, g ρ = g .r1 + g .r3 + g .r4 + g .r5 + g .r6 + g .r7 +
    g .r8 + g .r9 + ∑ l, g (.r2 l) + ∑ l, g (.r10 l) := by
  let e : Fin 8 ⊕ Fin 16 ⊕ Fin 13 → Rule :=
    Sum.elim ![.r1, .r3, .r4, .r5, .r6, .r7, .r8, .r9] (Sum.elim .r2 .r10)
  have he : Function.Bijective e := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by rw [counts_holds.2.1]; simp⟩
    unfold Function.Injective; decide +kernel
  rw [← he.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_eight]
  simp only [e, Sum.elim_inl, Sum.elim_inr, add_assoc]
  rfl

theorem sum_key (P : Public) (s : Shared R) : ∑ i, s.key P i ^ 2 = ∑ k, s.kc P k ^ 2 + s.later .pad ^ 2 := by
  rw [Fin.sum_univ_castSucc]; simp only [Shared.key, Fin.snoc_castSucc, Fin.snoc_last]

theorem batch_holds : Batch := by
  refine ⟨fun ρ => by cases ρ <;> simp [Rule.sign], fun R _ r P s γ last => ?_⟩
  have turn : ∑ t, s.a t * (4 * γ .r1 * s.a t + γ .r7 * ∑ i, P.matrix i t * s.key P i) =
      4 * γ .r1 * ∑ t, s.a t ^ 2 + γ .r7 * ∑ i, s.key P i * ∑ t, P.matrix i t * s.a t := by
    simp only [mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun i t => γ .r7 * (s.key P i * (P.matrix i t * s.a t)))]
    congr 1
    · exact sum_congr rfl fun t _ => by ring
    · exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring
  have form : ∑ t : Fin 128, s.kappa t *
      (4 * (γ .r5 + γ .r6) * ((if t = 0 then 1 else 2) * s.form P (t.castLE (by omega)))) =
      4 * (γ .r5 + γ .r6) * ∑ k, s.kc P k ^ 2 := by
    rw [norm_holds R P s, mul_sum]; exact sum_congr rfl fun t _ => by ring
  have sq {n : ℕ} (g : Fin n → R) (w : R) : ∑ j, g j * (w * g j) = w * ∑ j, g j ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have bit {n : ℕ} (g w : Fin n → R) : ∑ j, w j * (((1 : ℤ) : R) * (g j ^ 2 - g j)) = ∑ j, g j * (w j * g j) - ∑ j, w j * g j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by push_cast; ring
  simp only [X, Y]
  rw [sum_getD 512 _ _ (by rw [length_xs]; omega), xs, ys]
  iterate 11 rw [sum_zip_append (by simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil])]
  simp only [sum_zip_ofFn, turn, form, sq, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil]
  rw [sum_rule]
  simp only [residue, left, right, Rule.sign, bit, sum_key, Z]
  push_cast
  ring

theorem lastPlace_holds : LastPlace := fun R _ P s γ last => by
  have hx (v : R) : ∃ l : List R, l.length = 436 ∧ ∀ v, xs P s v = l ++ [v] := by
    refine ⟨(xs P s 0).dropLast, by rw [List.length_dropLast, length_xs], fun v => ?_⟩
    simp only [xs]
    rw [List.dropLast_append_of_ne_nil (by simp), List.append_assoc _ _ [v]]
    rfl
  obtain ⟨l, hl, h⟩ := hx 0
  have at436 (v : R) : X P s v 436 = v := by
    have e : ((436 : Fin 512) : ℕ) = 436 := rfl
    rw [X, h, e, List.getD_append_right _ _ _ _ hl.le, hl]; rfl
  refine ⟨funext fun p => ?_, at436 last, ?_⟩
  · by_cases hp : p = 436
    · subst hp; rw [Pi.add_apply, at436, at436, Pi.single_eq_same, zero_add]
    rw [Pi.add_apply, Pi.single_eq_of_ne hp, add_zero, X, X, h, h]
    have : p.val ≠ 436 := fun e => hp (Fin.ext e)
    by_cases h1 : p.val < 436
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  · have e : ((436 : Fin 512) : ℕ) = 436 := rfl
    rw [Y, ys, e, List.getD_append_right _ _ _ _ (by
      simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]; omega)]
    simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil]
    rfl

end Pingo.Relation
