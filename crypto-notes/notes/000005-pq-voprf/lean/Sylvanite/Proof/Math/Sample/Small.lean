import Sylvanite.Spec.Lemmas.Math.Sample.Small
import Sylvanite.Proof.Math.Sample.Defs
import Meta.Num
/-! Laws of the bit, binomial, index and wide-reduction samplers on uniform words. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample PMF Finset

section Uniform
variable {α β : Type} [Fintype α] [Nonempty α]

variable [Fintype β] [Nonempty β]

/-- A map whose fibres exceed the average size by at most one is nearly uniform. -/
theorem dom_uniform_of_card [DecidableEq β] (f : α → β)
    (h : ∀ b, #{a | f a = b} * Fintype.card β ≤ Fintype.card α + Fintype.card β) :
    Dom (1 + (Fintype.card β : ℝ≥0∞) / Fintype.card α) 0 ((uniformOfFintype α).map f)
      (uniformOfFintype β) := by
  refine Dom.of_apply fun b => ?_
  have ha : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hb : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp
  have h' : (#{a | f a = b} : ℝ≥0∞) * Fintype.card β ≤ Fintype.card α + Fintype.card β := by
    exact_mod_cast h b
  rw [uniform_map_apply, uniformOfFintype_apply, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hb) (Or.inl (by simp)),
    ← ENNReal.div_self ha (by simp), ← ENNReal.add_div, div_eq_mul_inv, mul_right_comm,
    ← div_eq_mul_inv]
  gcongr

end Uniform

/-- A fair bit. -/
noncomputable def bitLaw : PMF ℕ := (uniformOfFintype Bool).map Bool.toNat

theorem bits_law {n W : ℕ} (h : n ≤ 64 * W) :
    (words W).map (fun c => toFn n (bits n c)) = piPMF fun _ => bitLaw := by
  have h1 := words_bits (I := Fin n) (W := W) (g := Fin.val) Fin.val_injective
    fun i => i.2.trans_le h
  have h2 := piPMF_map (fun _ : Fin n => uniformOfFintype Bool) fun _ => Bool.toNat
  rw [bitLaw, ← h2, piPMF_uniform, ← h1, PMF.map_comp]
  congr 1
  ext c i
  simp [toFn, bits, bit, List.getD_eq_getElem?_getD]

/-- The binomial masses 1, 4, 6, 4, 1 over 16. -/
theorem cbd2Law_apply (x : ℤ) :
    cbd2Law x = (if x = 0 then 6 else if |x| = 1 then 4 else if |x| = 2 then 1 else 0 : ℕ) / 16 := by
  rw [cbd2Law, uniform_map_apply]
  have hc : (Fintype.card (Fin 4 → Bool) : ℝ≥0∞) = 16 := by simp
  rw [hc]
  congr 2
  by_cases hx : -2 ≤ x ∧ x ≤ 2
  · obtain ⟨h1, h2⟩ := hx
    interval_cases x <;> decide
  · rw [if_neg (by omega), if_neg (by rw [abs_eq (by norm_num)]; omega),
      if_neg (by rw [abs_eq (by norm_num)]; omega), card_eq_zero, filter_eq_empty_iff]
    intro b _ hb
    have t : ∀ y : Bool, y.toNat ≤ 1 := by decide
    have := t (b 0); have := t (b 1); have := t (b 2); have := t (b 3)
    omega

theorem wide_lt (c : List (BitVec 64)) : wide c < 2 ^ (64 * c.length) := by
  induction c with
  | nil => simp [wide]
  | cons w c ih =>
    have := w.isLt
    have e : wide (w :: c) = w.toNat + 2 ^ 64 * wide c := rfl
    rw [e, List.length_cons, mul_add_one, pow_add]
    nlinarith

theorem wide_inj {c c' : List (BitVec 64)} (hl : c.length = c'.length) (h : wide c = wide c') :
    c = c' := by
  induction c generalizing c' with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons w c ih =>
    obtain _ | ⟨w', c'⟩ := c'
    · simp at hl
    have := w.isLt; have := w'.isLt
    have h' : w.toNat + 2 ^ 64 * wide c = w'.toNat + 2 ^ 64 * wide c' := h
    rw [BitVec.eq_of_toNat_eq (by omega : w.toNat = w'.toNat),
      ih (by simpa using hl) (by omega : wide c = wide c')]

/-- The words spell a uniform integer below `2^(64 W)`. -/
theorem wide_law (W : ℕ) :
    (words W).map wide = (uniformOfFintype (Fin (2 ^ (64 * W)))).map (·.val) := by
  have h : (uniformOfFintype (Fin W → BitVec 64)).map
      (fun c => (⟨wide (List.ofFn c), by simpa using wide_lt (List.ofFn c)⟩ : Fin (2 ^ (64 * W)))) =
      uniformOfFintype _ :=
    uniform_map_inj
      (fun c c' h => List.ofFn_injective (wide_inj (by simp) (by simpa using h)))
      (by rw [Fintype.card_fun, card_word, ← pow_mul, Fintype.card_fin, Fintype.card_fin])
  rw [← h, words, PMF.map_comp, PMF.map_comp]; rfl

theorem card_mul_le {α : Type} (S : Finset α) {M p : ℕ} (f : α → ℕ) (hf : ∀ a ∈ S, f a < M)
    (hi : ∀ a ∈ S, ∀ b ∈ S, f a / p = f b / p → a = b) : #S * p ≤ M + p := by
  have h : #S ≤ #(range (M / p + 1)) :=
    card_le_card_of_injOn (fun a => f a / p)
      (fun a ha => by
        simpa using Nat.lt_succ_of_le (Nat.div_le_div_right (hf a ha).le)) hi
  rw [card_range] at h
  have := Nat.div_mul_le_self M p
  nlinarith

/-- Reducing `W` uniform words modulo `p` is nearly uniform, pointwise. -/
theorem wide_mod_dom (W p : ℕ) [NeZero p] :
    Dom (1 + (p : ℝ≥0∞) / 2 ^ (64 * W)) 0 ((words W).map fun c => (wide c : ZMod p))
      (uniformOfFintype (ZMod p)) := by
  have h := dom_uniform_of_card (fun x : Fin (2 ^ (64 * W)) => (x.val : ZMod p)) fun b => by
    rw [ZMod.card, Fintype.card_fin]
    refine card_mul_le _ Fin.val (fun a _ => a.2) fun a ha a' ha' hd => Fin.ext ?_
    have hm : a.val % p = a'.val % p := (ZMod.natCast_eq_natCast_iff' _ _ _).1
      ((mem_filter.1 ha).2.trans (mem_filter.1 ha').2.symm)
    rw [← Nat.div_add_mod a.val p, ← Nat.div_add_mod a'.val p, hd, hm]
  rw [ZMod.card, Fintype.card_fin] at h
  have e : ((words W).map fun c => (wide c : ZMod p)) =
      ((words W).map wide).map fun x : ℕ => (x : ZMod p) := by rw [PMF.map_comp]; rfl
  rw [e, wide_law, PMF.map_comp]
  exact_mod_cast h

theorem wide_mod_close (W p : ℕ) [NeZero p] :
    Close ((p : ℝ≥0∞) / 2 ^ (64 * W)) ((words W).map fun c => (wide c : ZMod p))
      (uniformOfFintype (ZMod p)) := by
  simpa using (wide_mod_dom W p).close

/-- Twelve words reduced modulo p are close to uniform. -/
theorem wide_mod_close_12 (p : ℕ) [NeZero p] (hp : p < 2 ^ num(fpBits + 1)) :
    Close (1 / 2 ^ num(767 - fpBits)) ((words 12).map fun c => (wide c : ZMod p)) (uniformOfFintype (ZMod p)) := by
  refine (wide_mod_close 12 p).mono ?_
  have h : (p : ℝ≥0∞) ≤ 2 ^ num(fpBits + 1) := by exact_mod_cast hp.le
  calc (p : ℝ≥0∞) / 2 ^ (64 * 12) ≤ 2 ^ num(fpBits + 1) * 1 / (2 ^ num(fpBits + 1) * 2 ^ num(767 - fpBits)) := by
        rw [← pow_add, mul_one]; gcongr
    _ = 1 / 2 ^ num(767 - fpBits) := ENNReal.mul_div_mul_left _ _ (by simp) (by simp)

theorem indexBelow_lt (w : BitVec 64) {n : ℕ} (hn : 0 < n) : indexBelow w n < n := by
  have := w.isLt
  rw [indexBelow, Nat.div_lt_iff_lt_mul (by norm_num)]
  nlinarith

/-- The index drawn from one word is nearly uniform, pointwise. -/
theorem indexBelow_dom (n : ℕ) [NeZero n] :
    Dom (1 + (n : ℝ≥0∞) / 2 ^ 64) 0
      ((uniformOfFintype (BitVec 64)).map fun w =>
        (⟨indexBelow w n, indexBelow_lt w (NeZero.pos n)⟩ : Fin n))
      (uniformOfFintype (Fin n)) := by
  have h := dom_uniform_of_card (fun w : BitVec 64 =>
      (⟨indexBelow w n, indexBelow_lt w (NeZero.pos n)⟩ : Fin n)) fun b => by
    rw [card_word, Fintype.card_fin]
    refine card_mul_le _ (fun w => w.toNat * n % 2 ^ 64)
      (fun a _ => Nat.mod_lt _ (by norm_num)) fun a ha a' ha' hd => BitVec.eq_of_toNat_eq ?_
    have hq : a.toNat * n / 2 ^ 64 = a'.toNat * n / 2 ^ 64 :=
      congrArg Fin.val ((mem_filter.1 ha).2.trans (mem_filter.1 ha').2.symm)
    have h1 := Nat.div_add_mod (a.toNat * n) (2 ^ 64)
    have h2 := Nat.div_add_mod (a'.toNat * n) (2 ^ 64)
    have h3 := Nat.div_add_mod (a.toNat * n % 2 ^ 64) n
    have h4 := Nat.div_add_mod (a'.toNat * n % 2 ^ 64) n
    have h5 := Nat.mod_lt (a.toNat * n % 2 ^ 64) (NeZero.pos n)
    have h6 := Nat.mod_lt (a'.toNat * n % 2 ^ 64) (NeZero.pos n)
    rw [hq] at h1; rw [hd] at h3
    have l1 : a.toNat * n < (a'.toNat + 1) * n := by rw [add_one_mul]; omega
    have l2 : a'.toNat * n < (a.toNat + 1) * n := by rw [add_one_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right l1
    have := Nat.lt_of_mul_lt_mul_right l2
    omega
  rw [card_word, Fintype.card_fin] at h
  exact_mod_cast h

end Sylvanite.Sample
