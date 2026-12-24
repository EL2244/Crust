import Gyre.Async.Proof.Arith.Base4
import Gyre.Async.Proof.Arith.PrepDefs
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Prepare
open Classical Finset

variable {α : Type}

attribute [local irreducible] Coin.unif

theorem nth_of_lt {n : ℕ} [Zero α] (v : Fin n → α) {i : ℕ} (h : i < n) : nth v i = v ⟨i, h⟩ := dif_pos h

theorem num_eq {bit : ℕ → Fq} {base len s W : ℕ}
    (h : ∀ j < len, bit (base + j) = ((W / 2 ^ (s + j) % 2 : ℕ) : Fq)) :
    num bit base len = ((W / 2 ^ s % 2 ^ len : ℕ) : Fq) := by
  unfold num
  induction len with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [sum_range_succ, ih fun j hj => h j (by omega), h n (by omega), Nat.mod_pow_succ, Nat.div_div_eq_div_mul,
      ← pow_add, nsmul_eq_mul]
    push_cast
    rfl

theorem num_whole {bit : ℕ → Fq} {base len W : ℕ} (hW : W < 2 ^ len)
    (h : ∀ j < len, bit (base + j) = ((W / 2 ^ j % 2 : ℕ) : Fq)) : num bit base len = (W : Fq) := by
  rw [num_eq (s := 0) (W := W) fun j hj => by rw [h j hj, Nat.zero_add], pow_zero, Nat.div_one, Nat.mod_eq_of_lt hW]

theorem num_congr {bit bit' : ℕ → Fq} {m base len : ℕ} (h : ∀ i < m, bit i = bit' i) (hm : base + len ≤ m) :
    num bit base len = num bit' base len :=
  sum_congr rfl fun j hj => by rw [h _ (by have := mem_range.1 hj; omega)]

theorem ones_congr {bit bit' : ℕ → Fq} {m base len : ℕ} (h : ∀ i < m, bit i = bit' i) (hm : base + len ≤ m) :
    ones bit base len = ones bit' base len :=
  sum_congr rfl fun j hj => by rw [h _ (by have := mem_range.1 hj; omega)]

theorem bit_of_number {w : ℕ} (β : Fin w → Fin 2) (i : Fin w) :
    (finFunctionFinEquiv β : ℕ) / 2 ^ i.val % 2 = (β i).val := by
  rw [← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem numOf_lt (β : Fin 23 → Fin 2) : numOf β < 2 ^ 23 := (finFunctionFinEquiv β).isLt

theorem numOf_bits {V : ℕ} (hV : V < 2 ^ 23) : numOf (fun i => Fin.ofNat 2 (V / 2 ^ i.val)) = V := by
  have e : (fun i : Fin 23 => Fin.ofNat 2 (V / 2 ^ i.val)) = finFunctionFinEquiv.symm ⟨V, hV⟩ := by
    funext i
    apply Fin.ext
    rw [finFunctionFinEquiv_symm_apply_val]
    rfl
  unfold numOf
  rw [e, Equiv.apply_symm_apply]

def numbers (n w m : ℕ) (h : 2 ^ w = m) : (Fin n × Fin w → Fin 2) ≃ (Fin n → Fin m) :=
  (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv.trans (finCongr h))

theorem numbers_bit {n w m : ℕ} (h : 2 ^ w = m) (f : Fin n × Fin w → Fin 2) (c : Fin n) {j : ℕ} (hj : j < w) :
    (numbers n w m h f c).val / 2 ^ j % 2 = (f (c, ⟨j, hj⟩)).val :=
  bit_of_number (fun i => f (c, i)) ⟨j, hj⟩

theorem cut_values (k : Vec 5 Fq → Vec 6 Fq → Coin.P α) :
    Eqv (Coin.unif (Fin 2816 → Fq) >>= fun V => k (fun c => V ⟨c, by omega⟩) fun c => V ⟨1280 + c, by omega⟩)
      (Coin.unif (Vec 5 Fq) >>= fun xi => Coin.unif (Vec 6 Fq) >>= fun R => k xi R) := by
  let e : Fin (5 * 256) ⊕ Fin (6 * 256) → Fin 2816 :=
    Sum.elim (fun c => ⟨c, by omega⟩) fun c => ⟨1280 + c, by omega⟩
  have he : Function.Injective e := by
    rintro (a | a) (b | b) h <;> simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
      first
      | (obtain rfl : a = b := Fin.ext (by omega); rfl)
      | (exfalso; omega)
  exact (Eqv.unif_comp he fun w => k (w ∘ .inl) (w ∘ .inr)).trans <|
    (Eqv.unif_equiv (Equiv.sumArrowEquivProdArrow _ _ Fq) fun p => k p.1 p.2).symm.trans (Eqv.unif_prod _)

end Gyre.Async.Arith.Prepare
