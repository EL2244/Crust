import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Inner.Proof.Verifier.Reg
import Aggregate.Inner.Statement.RingCheckBase
open Aggregate.Iop.Decode

open Classical Finset Polynomial

namespace Aggregate.Iop.InnerGame

open Aggregate.Iop.Inner

theorem sum_modEq {ι : Type} {m : ℤ} {f g : ι → ℤ} (s : Finset ι)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem mulX_modEq {m : ℤ} {f f' : ℕ → ℤ} (g : ℕ → ℤ) (c : ℕ)
    (h : ∀ x < 256, f x ≡ f' x [ZMOD m]) : mulX 256 f g c ≡ mulX 256 f' g c [ZMOD m] :=
  sum_modEq _ fun x hx => (h x (mem_range.1 hx)).mul_right _

theorem sum_range_mul_eq {A : Type} [AddCommMonoid A] (f : ℕ → A) (b : ℕ) : ∀ a : ℕ,
    ∑ j ∈ range (a * b), f j = ∑ i ∈ range a, ∑ k ∈ range b, f (b * i + k)
  | 0 => by simp
  | a + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_mul_eq f b a, sum_range_succ, mul_comm a]

theorem coeff_eq {l l' : Decode.InnerStmt} {n : ℕ} (hn : n ≤ 12) (π : Fin 2) {c h : ℕ}
    (he : ∀ x : ℕ × ℕ, x.1 < 512 ∧ x.2 < 8192 →
      keyCol l n π (regPoint π x) c h = keyCol l' n π (regPoint π x) c h)
    {i k : ℕ} (hi : i < 2 ^ n) (hk : k < 64) :
    l.R π i c (64 * h + k) ≡ l'.R π i c (64 * h + k) [ZMOD prime π] := by
  have : Fact (prime π).Prime := ⟨by fin_cases π <;> norm_num [prime]⟩
  let p : Decode.InnerStmt → (ZMod (prime π))[X] := fun l =>
    ∑ j ∈ range (64 * 2 ^ n), monomial j (l.R π (j / 64) c (64 * h + j % 64) : ZMod (prime π))
  have hev : ∀ l z, (p l).eval z = keyCol l n π z c h := fun l z => by
    simp only [p, eval_finsetSum, eval_monomial, keyCol]
    rw [mul_comm 64, sum_range_mul_eq]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [show (64 * i + k) / 64 = i by omega, show (64 * i + k) % 64 = k by omega]
  have hdeg : ∀ l, (p l).natDegree < 64 * 2 ^ n + 1 := fun l =>
    Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_monomial_le _).trans (mem_range.1 hj).le)
  have h12 : 2 ^ n ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hn
  have hp : p l = p l' := by
    refine eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun x : Fin 512 × Fin 8192 => regPoint π (x.1, x.2)) (fun x y hxy => ?_)
      (fun x => ?_) ?_
    · have := injOn_of_bounds π {x | x.1 < 512 ∧ x.2 < 8192} (fun _ h => h)
        (x₁ := (x.1, x.2)) ⟨x.1.2, x.2.2⟩ (x₂ := (y.1, y.2)) ⟨y.1.2, y.2.2⟩ hxy
      exact Prod.ext (Fin.ext (congrArg Prod.fst this)) (Fin.ext (congrArg Prod.snd this))
    · rw [hev, hev, he _ ⟨x.1.2, x.2.2⟩]
    · have := hdeg l
      have := hdeg l'
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
  have hc : ∀ l, (p l).coeff (64 * i + k) = (l.R π i c (64 * h + k) : ZMod (prime π)) := fun l => by
    simp only [p, finsetSum_coeff, coeff_monomial, sum_ite_eq', mem_range]
    rw [if_pos (by omega), show (64 * i + k) / 64 = i by omega, show (64 * i + k) % 64 = k by omega]
  rw [← ZMod.intCast_eq_intCast_iff, ← hc, ← hc, hp]

theorem turn_modEq {m : ℤ} {R R' : ℕ → ℕ → ℤ} {o k i : ℕ}
    (h : ∀ c, 37 ≤ c → c < 69 → ∀ u < 256, R c u ≡ R' c u [ZMOD m]) (ho : 37 ≤ o) (hi : i < 11)
    (h1 : o + k < 69) (h2 : o ≤ 53) : ∀ u < 256, turn R o k i u ≡ turn R' o k i u [ZMOD m] := by
  intro u hu
  unfold turn
  split_ifs
  · exact h _ (by omega) (by omega) u hu
  · exact (h _ (by omega) (by omega) 255 (by norm_num)).neg
  · exact h _ (by omega) (by omega) _ (by omega)

end Aggregate.Iop.InnerGame
