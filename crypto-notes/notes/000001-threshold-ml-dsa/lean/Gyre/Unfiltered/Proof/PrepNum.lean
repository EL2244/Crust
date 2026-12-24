import Gyre.Unfiltered.Proof.Base4
import Gyre.Unfiltered.Proof.PrepDefs
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Prepare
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

abbrev Use := (Fin 2830 × Fin 23) ⊕ (Fin (5 * 256) × Fin 5) ⊕ (Fin (6 * 256) × Fin 7) ⊕ (Fin (6 * 256) × Fin 4)

def Use.place : Use → Fin 88386
  | .inl (s, i) => ⟨23 * s + i, by omega⟩
  | .inr (.inl (c, j)) => ⟨65090 + 5 * c + j, by omega⟩
  | .inr (.inr (.inl (c, j))) => ⟨71490 + 7 * c + j, by omega⟩
  | .inr (.inr (.inr (c, j))) => ⟨82242 + 4 * c + j, by omega⟩

theorem Use.place_injective : Function.Injective Use.place := by
  rintro (⟨a, i⟩ | ⟨a, i⟩ | ⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩ | ⟨b, j⟩ | ⟨b, j⟩) h <;>
    simp only [Use.place, Fin.mk.injEq] at h <;>
    first
    | (obtain rfl : a = b := Fin.ext (by omega); obtain rfl : i = j := Fin.ext (by omega); rfl)
    | (exfalso; omega)

def Use.group : (Use → Fin 2) ≃ (Fin 2830 → Fin 23 → Fin 2) × Rest :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans <| Equiv.prodCongr (Equiv.curry _ _ _) <|
  (Equiv.sumArrowEquivProdArrow _ _ _).trans <| Equiv.prodCongr (numbers _ 5 (31 + 1) rfl) <|
  (Equiv.sumArrowEquivProdArrow _ _ _).trans <| Equiv.prodCongr (numbers _ 7 (127 + 1) rfl) (numbers _ 4 16 rfl)

theorem fits_group (bits : Fin 88386 → Fin 2) : Fits (nth fun i => ((bits i).val : Fq))
    (Use.group (bits ∘ Use.place)).1 (Use.group (bits ∘ Use.place)).2 where
  slot s i := by
    rw [nth_of_lt _ (by omega)]
    rfl
  lam c j hj := by
    rw [nth_of_lt _ (by omega)]
    exact congrArg Nat.cast (numbers_bit (w := 5) rfl (fun p => bits (Use.place (.inr (.inl p)))) c hj).symm
  lam' c j hj := by
    rw [nth_of_lt _ (by omega)]
    exact congrArg Nat.cast (numbers_bit (w := 7) rfl (fun p => bits (Use.place (.inr (.inr (.inl p))))) c hj).symm
  u c j hj := by
    rw [nth_of_lt _ (by omega)]
    exact congrArg Nat.cast (numbers_bit (w := 4) rfl (fun p => bits (Use.place (.inr (.inr (.inr p))))) c hj).symm

theorem cut_bits {k : (Fin 88386 → Fin 2) → Coin.P α} {k' : (Fin 2830 → Fin 23 → Fin 2) × Rest → Coin.P α}
    (h : ∀ bits τ, Fits (nth fun i => ((bits i).val : Fq)) τ.1 τ.2 → Eqv (k bits) (k' τ)) :
    Eqv (Coin.unif (Fin 88386 → Fin 2) >>= k) (Coin.unif ((Fin 2830 → Fin 23 → Fin 2) × Rest) >>= k') :=
  (Eqv.bind_right fun bits _ => h bits _ (fits_group bits)).trans <|
    (Eqv.unif_comp Use.place_injective fun w => k' (Use.group w)).trans (Eqv.unif_equiv Use.group k').symm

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

end Gyre.Unfiltered.Prepare
