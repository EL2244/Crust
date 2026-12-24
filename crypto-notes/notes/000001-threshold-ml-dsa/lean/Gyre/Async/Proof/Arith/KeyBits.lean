import Gyre.Async.Proof.Arith.Base
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset

namespace Key
variable {α β : Type} {n : ℕ}

theorem nth_lt [Zero β] (v : Fin n → β) {i : ℕ} (h : i < n) : nth v i = v ⟨i, h⟩ := dif_pos h

theorem redraw {K : Type} [AddCommGroup K] [Fintype K] (act : K → Fq → Fq) (inv : Fq → Fq) (val : Fq → β) (enc : K → β)
    (hact : ∀ k, Function.Injective (act k)) (hinv : ∀ k x, inv (act k x) = inv x)
    (hval : ∀ x, inv x ≠ 0 → ∃ j, ∀ k, val (act k x) = enc (k + j))
    (n m : ℕ) (f : (Fin n → Fq) → Option (Fin m → β) → Coin.P α) :
    Eqv (Coin.unif (Fin n → Fq) >>= fun a => f (fun i => inv (a i))
          ((passing m fun i => inv (a i) ≠ 0).map fun place (i : Fin m) => val (nth a (place i))))
        (Coin.unif (Fin n → Fq) >>= fun a => Coin.unif (Fin m → K) >>= fun b => f (fun i => inv (a i))
          ((passing m fun i => inv (a i) ≠ 0).map fun _ (i : Fin m) => enc (b i))) := by
  let out (a : Fin n → Fq) : Coin.P α := f (fun i => inv (a i))
    ((passing m fun i => inv (a i) ≠ 0).map fun place (i : Fin m) => val (nth a (place i)))
  let move (k : Fin n → K) (a : Fin n → Fq) : Fin n → Fq := fun i => act (k i) (a i)
  have hmove (k : Fin n → K) : Function.Bijective (move k) :=
    Finite.injective_iff_bijective.1 fun a a' h => funext fun i => hact (k i) (congrFun h i)
  refine (Eqv.drop (Coin.unif (Fin n → K)) _).symm.trans ?_
  refine (Eqv.bind_right fun k _ => Eqv.unif_bijective (hmove k) out).trans ?_
  refine (Eqv.comm _ _ fun k a => out (move k a)).trans (Eqv.bind_right fun a _ => ?_)
  have hout (k : Fin n → K) : out (move k a) = f (fun i => inv (a i))
      ((passing m fun i => inv (a i) ≠ 0).map fun place (i : Fin m) => val (nth (move k a) (place i))) := by
    simp only [out, move, hinv]
  simp only [hout]
  cases h : passing m fun i => inv (a i) ≠ 0 with
  | none =>
    simp only [Option.map_none]
    exact (Eqv.drop _ _).trans (Eqv.drop _ _).symm
  | some place =>
    obtain ⟨hin, hlt⟩ := passing_spec h
    let e (i : Fin m) : Fin n := ⟨place i, (hin i i.2).1⟩
    have he : Function.Injective e := by
      have : StrictMono e := fun i j hij => hlt i j hij j.2
      exact this.injective
    choose j hj using fun i : Fin m => hval (a (e i)) (hin i i.2).2
    let g (c : Fin m → K) : Coin.P α := f (fun i => inv (a i)) (some fun i => enc (c i + j i))
    have hg (k : Fin n → K) : f (fun i => inv (a i))
        (Option.map (fun place (i : Fin m) => val (nth (move k a) (place i))) (some place)) = g (k ∘ e) := by
      simp only [g, Option.map_some]
      congr 2
      funext i
      rw [nth_lt _ (hin i i.2).1]
      exact hj i _
    simp only [hg]
    refine (Eqv.unif_comp he g).trans ((Eqv.unif_equiv (Equiv.subRight j) g).trans (Eqv.of_eq ?_))
    simp [g]

theorem two_ne : (2 : Fq) ≠ 0 := by decide +kernel

theorem root_sq (x : Fq) : root (x * x) * root (x * x) = x * x := by
  have h : ∃ s : Fq, s.val ≤ q / 2 ∧ s * s = x * x := by
    rcases le_or_gt x.val (q / 2) with h | h
    · exact ⟨x, h, rfl⟩
    · refine ⟨-x, ?_, neg_mul_neg x x⟩
      rw [ZMod.neg_val]
      split_ifs
      · exact Nat.zero_le _
      · simp only [q] at h ⊢
        omega
  exact (epsilon_spec h).2

theorem bitOf_neg (x : Fq) : bitOf (-x) = 1 - bitOf x := by
  simp only [bitOf, neg_mul_neg]
  have := two_ne
  field_simp
  ring

theorem bitOf_cases {x : Fq} (hx : x ≠ 0) : bitOf x = 0 ∨ bitOf x = 1 := by
  have := two_ne
  rcases mul_self_eq_mul_self_iff.1 (root_sq x) with h | h
  · right
    rw [bitOf, h]
    field_simp
    ring
  · left
    rw [bitOf, h]
    field_simp
    ring

theorem bit_moves (x : Fq) (hx : x * x ≠ 0) :
    ∃ j : Fin 2, ∀ k : Fin 2, bitOf ((-1) ^ k.val * x) = (((k + j).val : ℕ) : Fq) := by
  rcases bitOf_cases (left_ne_zero_of_mul hx) with h | h
  · refine ⟨0, fun k => ?_⟩
    fin_cases k <;> simp [bitOf_neg, h]
  · refine ⟨1, fun k => ?_⟩
    fin_cases k <;> simp [bitOf_neg, h]

end Key

theorem bitDist : BitDist := fun n m =>
  Key.redraw (K := Fin 2) (fun k x => (-1) ^ k.val * x) (fun x => x * x) bitOf (fun k => ((k.val : ℕ) : Fq))
    (fun k => mul_right_injective₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
    (fun k x => by rw [mul_mul_mul_comm, ← mul_pow]; simp) Key.bit_moves n m fun s o => pure (s, o)

end Gyre.Async.Arith
