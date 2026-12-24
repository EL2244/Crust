-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.ProgLawAll`.
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgLawBase
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgPlan
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchTop
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Prog
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)

abbrev Cell := Bool × Fin (2 ^ 22)
def relabel (σ : Equiv.Perm Cell) (ε : Cell → Fp) (hε : ∀ z, ε z * ε z = 1) : Fresh ≃ Fresh where
  toFun x b i := ε (b, i) * x (σ (b, i)).1 (σ (b, i)).2
  invFun x b i := ε (σ.symm (b, i)) * x (σ.symm (b, i)).1 (σ.symm (b, i)).2
  left_inv x := by
    funext b i
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    rw [← mul_assoc, hε, one_mul]
  right_inv x := by
    funext b i
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    rw [← mul_assoc, hε, one_mul]
theorem exists_places {N A R : ℕ} {pos : ℕ → ℕ} (hN : N ≤ 2 ^ 22) (hA : A + 2816 ≤ 2 ^ 22) (hR : R + 2816 ≤ 2 ^ 22)
    (hp : ∀ n < N, pos n < 2 ^ 22) (inj : ∀ n < N, ∀ n' < N, pos n = pos n' → n = n') : ∃ σ : Equiv.Perm Cell,
    (∀ n (h : n < N), σ (false, ⟨n, h.trans_le hN⟩) = (false, ⟨pos n, hp n h⟩)) ∧
    ∀ j (h : j < 2816), σ (true, ⟨A + j, by omega⟩) = (true, ⟨R + j, by omega⟩) := by
  let f : Fin N ⊕ Fin 2816 → Cell := Sum.elim (fun n => (false, ⟨n, n.2.trans_le hN⟩)) fun j => (true, ⟨A + j, by omega⟩)
  let g : Fin N ⊕ Fin 2816 → Cell := Sum.elim (fun n => (false, ⟨pos n, hp n n.2⟩)) fun j => (true, ⟨R + j, by omega⟩)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g (by
      rintro (a | a) (b | b) e <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq, reduceCtorEq, false_and, true_and] at e
      · exact congrArg _ (Fin.ext e)
      · exact congrArg _ (Fin.ext (by omega))) (by
      rintro (a | a) (b | b) e <;> simp only [g, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Fin.mk.injEq, reduceCtorEq, false_and, true_and] at e
      · exact congrArg _ (Fin.ext (inj a a.2 b b.2 e))
      · exact congrArg _ (Fin.ext (by omega)))
  exact ⟨σ, fun n h => hσ (.inl ⟨n, h⟩), fun j h => hσ (.inr ⟨j, h⟩)⟩
theorem goodOn_local {K : ℕ} {ys : List (List Fp)} {E E' : ℕ → Fp} (h : ∀ n < 62716 * K, E n = E' n) :
    GoodOn K ys E ↔ GoodOn K ys E' := forall₂_congr fun j hj => by
  unfold gateVal
  rw [Prog.numAt_local fun l hl => h _ (by omega)]

theorem lawAt : LawAt := by
  intro r K ys Fr base pos R β δ h4 h32 hd hp inj hR hF hg v E Φ hne
  obtain ⟨σ, hs, hm⟩ := exists_places (N := 62716 * K) (A := 5632 * K) (by omega) (by omega) hR (fun n h => (hp n h).1) inj
  let y : MoulinMajority.Vals := fun n => (β n * β n, 0)
  have root (n) : sqrtLow (β n * β n) * sqrtLow (β n * β n) = β n * β n := (Up.root_spec (β n)).2
  have hβ (n) (h : n < 62716 * K) : β n * β n ≠ 0 := fun e => by
    have := (hp n h).2.2
    rw [mul_self_eq_zero.1 e, mul_zero] at this
    exact zero_ne_one this
  let ε : Cell → Fp := fun z => if z.1 = false ∧ z.2.val < 62716 * K then sqrtLow (β z.2 * β z.2) * δ z.2 else 1
  have hε (z) : ε z * ε z = 1 := by
    simp only [ε]
    split_ifs with h
    · have := (hp _ h.2).2.2
      linear_combination (δ z.2 * δ z.2) * root z.2 + (δ z.2 * β z.2 + 1) * this
    · exact one_mul 1
  let e := relabel σ ε hε
  have sign (x) (n) (h : n < 62716 * K) : allFree (e x) false n = sqrtLow (β n * β n) * δ n * v x false (pos n) := by
    rw [allFree_eq, nth, dif_pos (by omega)]
    show ε (false, ⟨n, _⟩) * x (σ (false, ⟨n, _⟩)).1 (σ (false, ⟨n, _⟩)).2 = _
    rw [hs n h]
    simp only [ε, h, and_self, if_true, v, mergeWith, if_pos (hp n h).2.1, nth, dif_pos (hp n h).1]
  have signs (x) (n) (h : n < 62716 * K) : progSignAt y (allFree (e x)) n = E x n := by
    have h0 : sqrtLow (β n * β n) ≠ 0 := fun e => hβ n h (by rw [← root n, e, mul_zero])
    show (sqrtLow (β n * β n))⁻¹ * allFree (e x) false n = v x false (pos n) * δ n
    rw [sign x n h, mul_assoc, inv_mul_cancel_left₀ h0, mul_comm]
  have iff (x) : Φ x ↔ SqB K y (allFree (e x)) ∧ GoodOn K ys (progSignAt y (allFree (e x))) := by
    refine and_congr (forall₂_congr fun n h => ?_) (goodOn_local fun n h => (signs x n h).symm)
    have := (hp n h).2.2
    have sq : allFree (e x) false n * allFree (e x) false n = v x false (pos n) * v x false (pos n) := by
      rw [sign x n h]
      linear_combination (δ n * δ n * (v x false (pos n) * v x false (pos n))) * root n +
        (δ n * β n + 1) * (v x false (pos n) * v x false (pos n)) * this
    rw [sq]
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [← lawPlain (y := y) r h4 h32 hd hg hβ (let ⟨x, hx⟩ := hne; ⟨e x, (iff x).1 hx⟩)]
  refine law_equiv e iff (fun x _ => ?_) hne
  rw [Prog.batchFirst_local r ys h32 hd (signs x)]
  congr 1
  funext j
  unfold mOf
  split_ifs with h
  · rw [allFree_eq, nth, dif_pos (by omega)]
    show _ = ε (true, ⟨5632 * K + j, _⟩) * x (σ (true, ⟨5632 * K + j, _⟩)).1 (σ (true, ⟨5632 * K + j, _⟩)).2
    rw [hm j h]
    simp only [ε, reduceCtorEq, false_and, if_false, one_mul, v, mergeWith, if_pos (hF j h), nth, dif_pos (show R + j < 2 ^ 22 by omega)]
  · rfl
end MoulinHelped.Adaptive.Packed.Prog
