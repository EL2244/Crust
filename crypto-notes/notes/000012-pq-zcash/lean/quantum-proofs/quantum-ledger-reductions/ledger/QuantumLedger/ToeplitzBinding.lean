import Mathlib
/-! The commitment Com(m; r) = f(r) + T_alpha m, where T_alpha is the Toeplitz matrix of the string alpha.
For any function f, we bound the number of strings alpha for which it fails to bind. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace BindingLedger
variable {k : Type} [Field k] [Fintype k] {R : Type} [Fintype R] {N L n : ℕ}

/-- Entry t of the string, 0 past its end. -/
def ent (α : Fin N → k) (t : ℕ) : k := if h : t < N then α ⟨t, h⟩ else 0
/-- The L by n Toeplitz matrix with entry alpha_(i - j + n - 1) at (i, j), applied to m. -/
def toep (L : ℕ) (α : Fin N → k) (m : Fin n → k) : Fin L → k := fun i => ∑ j : Fin n, ent α (i + (n - 1 - j)) * m j
def Com (f : R → Fin L → k) (α : Fin N → k) (m : Fin n → k) (r : R) : Fin L → k := f r + toep L α m
/-- alpha binds: no commitment value opens to two different messages of length n. -/
def Binds (n : ℕ) (f : R → Fin L → k) (α : Fin N → k) : Prop :=
  ∀ (m m' : Fin n → k) r r', Com f α m r = Com f α m' r' → m = m'

theorem ent_add (α β : Fin N → k) (t) : ent (α + β) t = ent α t + ent β t := by unfold ent; split_ifs <;> simp
theorem toep_add (α β : Fin N → k) (m : Fin n → k) : toep L (α + β) m = toep L α m + toep L β m := by
  ext i; simp [toep, ent_add, add_mul, sum_add_distrib]
theorem toep_sub (α : Fin N → k) (m m' : Fin n → k) : toep L α (m - m') = toep L α m - toep L α m' := by
  ext i; simp [toep, mul_sub]

theorem toep_onto (h : L + n ≤ N + 1) {d : Fin n → k} (hd : d ≠ 0) :
    Function.Surjective fun α : Fin N → k => toep L α d := by
  have ne : ({j | d j ≠ 0} : Finset (Fin n)).Nonempty := by
    by_contra c; exact hd (funext fun j => by_contra fun z => c ⟨j, by simpa using z⟩)
  obtain ⟨j0, h0, mn⟩ := exists_min_image _ (fun j : Fin n => (j : ℕ)) ne
  simp only [mem_filter, mem_univ, true_and] at h0 mn
  have jl := j0.2
  let up : (Fin L → k) → Fin N → k := fun b t => if n - 1 - j0 ≤ t then ent b (t - (n - 1 - j0)) else 0
  have inj : Function.Injective fun b => toep L (up b) d := by
    intro b b' e
    have key : ∀ i, ent b i = ent b' i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        by_cases hi : i < L
        swap
        · simp [ent, hi]
        have := congrFun e ⟨i, hi⟩
        simp only [toep] at this
        rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single j0 (fun j _ nj => ?_) (by simp)] at this
        · have lt : i + (n - 1 - j0) < N := by omega
          rw [← sub_mul, mul_eq_zero, or_iff_left h0, sub_eq_zero] at this
          rw [ent, ent, dif_pos lt, dif_pos lt] at this
          simpa only [up, le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel] using this
        · by_cases z : d j = 0
          · simp [z]
          · have := mn j z
            have : (j0 : ℕ) < j := lt_of_le_of_ne this fun e => nj (Fin.ext e.symm)
            have jl := j.2
            have lt : i + (n - 1 - j) < N := by omega
            rw [ent, ent, dif_pos lt, dif_pos lt]
            simp only [up]
            split_ifs with c
            · rw [ih _ (by omega), sub_self]
            · simp
    ext i; simpa [ent] using key i
  intro y
  obtain ⟨b, hb⟩ := Finite.surjective_of_injective inj y
  exact ⟨up b, hb⟩

theorem fibre (h : L + n ≤ N + 1) {d : Fin n → k} (hd : d ≠ 0) (y : Fin L → k) :
    #{α : Fin N → k | toep L α d = y} * Fintype.card k ^ L ≤ Fintype.card k ^ N := by
  choose σ hσ using toep_onto h hd
  have : #(({α : Fin N → k | toep L α d = y} : Finset _) ×ˢ (univ : Finset (Fin L → k))) ≤ #(univ : Finset (Fin N → k)) := by
    refine card_le_card_of_injOn (fun z => z.1 + σ z.2) (by simp) ?_
    rintro ⟨a, b⟩ hz ⟨a', b'⟩ hz' e
    simp only [coe_product, coe_filter, mem_univ, true_and, coe_univ, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ,
      and_true] at hz hz' e
    have := congrArg (toep L · d) e
    simp only [toep_add, hz, hz', hσ] at this
    obtain rfl := add_left_cancel this
    rw [add_right_cancel e]
  simpa using this

/-- The count: strings alpha that do not bind, times q^L, are at most |R|^2 (q^n - 1) q^N. -/
theorem binding_count (h : L + n ≤ N + 1) (f : R → Fin L → k) :
    #{α : Fin N → k | ¬ Binds n f α} * Fintype.card k ^ L ≤
      Fintype.card R ^ 2 * (Fintype.card k ^ n - 1) * Fintype.card k ^ N := by
  let S : Finset ((R × R) × (Fin n → k)) := univ ×ˢ univ.erase 0
  have sub : ({α : Fin N → k | ¬ Binds n f α} : Finset _) ⊆
      S.biUnion fun z => {α : Fin N → k | toep L α z.2 = f z.1.2 - f z.1.1} := by
    intro α hα
    have := (mem_filter.1 hα).2
    unfold Binds at this; push Not at this
    obtain ⟨m, m', r, r', e, ne⟩ := this
    refine mem_biUnion.2 ⟨((r, r'), m - m'), by simp [S, sub_ne_zero.2 ne], ?_⟩
    simp only [mem_filter, mem_univ, true_and, toep_sub]
    unfold Com at e
    linear_combination e
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ fun z hz => fibre h (by simpa [S] using hz) _).trans (le_of_eq ?_)
  simp [S, card_erase_of_mem, sq]

/-- Tag(r) = (p r + T_alpha (key r); key r): equal tags have equal keys. -/
def TagBinds (p : R → Fin L → k) (key : R → Fin n → k) (α : Fin N → k) : Prop :=
  ∀ r r', p r + toep L α (key r) = p r' + toep L α (key r') → key r = key r'
theorem tag_count (h : L + n ≤ N + 1) (p : R → Fin L → k) (key : R → Fin n → k) :
    2 * (#{α : Fin N → k | ¬ TagBinds p key α} * Fintype.card k ^ L) ≤ Fintype.card R ^ 2 * Fintype.card k ^ N := by
  let e := Fintype.equivFin R
  let S : Finset (R × R) := {z | e z.1 < e z.2 ∧ key z.1 ≠ key z.2}
  have two : 2 * #S ≤ Fintype.card R ^ 2 := by
    have := card_le_univ (S ∪ S.image Prod.swap)
    rw [card_union_of_disjoint (disjoint_left.2 fun z hz hz' => ?_), card_image_of_injective _ Prod.swap_injective,
      Fintype.card_prod] at this
    · nlinarith
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz'
      exact lt_asymm (mem_filter.1 hz).2.1 (mem_filter.1 hy).2.1
  have sub : ({α : Fin N → k | ¬ TagBinds p key α} : Finset _) ⊆
      S.biUnion fun z => {α : Fin N → k | toep L α (key z.1 - key z.2) = p z.2 - p z.1} := by
    intro α hα
    have := (mem_filter.1 hα).2
    unfold TagBinds at this; push Not at this
    obtain ⟨r, r', q, ne⟩ := this
    rcases lt_trichotomy (e r) (e r') with c | c | c
    · refine mem_biUnion.2 ⟨(r, r'), by simp [S, c, ne], ?_⟩
      simp only [mem_filter, mem_univ, true_and, toep_sub]; linear_combination q
    · exact absurd (congrArg key (e.injective c)) ne
    · refine mem_biUnion.2 ⟨(r', r), by simp [S, c, ne.symm], ?_⟩
      simp only [mem_filter, mem_univ, true_and, toep_sub]; linear_combination -q
  refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_)).trans
    ((mul_assoc _ _ _).symm.trans_le (Nat.mul_le_mul_right _ two))
  rw [sum_mul]
  exact sum_le_card_nsmul _ _ _ fun z hz => fibre h (sub_ne_zero.2 (mem_filter.1 hz).2.2) _

/-- The share of a set of strings. -/
noncomputable def share {A : Type} [Fintype A] (E : A → Prop) : ℝ := #{a | E a} / Fintype.card A

/-- Bits: seeds of s bits, messages of n bits, length 2s + n + g: all but a share 2^-g of the strings bind. -/
theorem binding_bits {s g : ℕ} (hR : Fintype.card R ≤ 2 ^ s) (hL : 2 * s + n + g ≤ L) (h : L + n ≤ N + 1)
    (f : R → Fin L → ZMod 2) : share (fun α : Fin N → ZMod 2 => ¬ Binds n f α) ≤ 1 / 2 ^ g := by
  have c := binding_count (n := n) h f
  rw [ZMod.card] at c
  have c2 : #{α : Fin N → ZMod 2 | ¬ Binds n f α} * 2 ^ g * 2 ^ (2 * s + n) ≤ 2 ^ N * 2 ^ (2 * s + n) := by
    rw [mul_assoc, ← pow_add]
    refine ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))).trans c).trans ?_
    rw [mul_comm, pow_add, mul_comm 2 s, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hR 2) (Nat.sub_le _ _))
  have c3 := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_mul_le_mul_right c2 (by positivity))
  unfold share
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity)]
  simpa using c3
theorem share_or {A : Type} [Fintype A] (E E' : A → Prop) : share (fun a => E a ∨ E' a) ≤ share E + share E' := by
  unfold share
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have := card_union_le ({a | E a} : Finset A) {a | E' a}
  rw [← filter_or] at this
  norm_cast; convert this
theorem share_mono {A : Type} [Fintype A] {E E' : A → Prop} (h : ∀ a, E a → E' a) : share E ≤ share E' :=
  div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun a ha => by simpa using h a (by simpa using ha))) (Nat.cast_nonneg _)
theorem tag_share (h : L + n ≤ N + 1) (p : R → Fin L → k) (key : R → Fin n → k) :
    share (fun α : Fin N → k => ¬ TagBinds p key α) ≤ Fintype.card R ^ 2 / (2 * Fintype.card k ^ L) := by
  have c := (Nat.cast_le (α := ℝ)).2 (tag_count h p key)
  have : (0 : ℝ) < Fintype.card k := by exact_mod_cast Fintype.card_pos
  unfold share
  rw [div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity), mul_left_comm]
  simpa using c
/-- 32-byte seeds, a 9 by 8 matrix over a field of 2^64 elements, a string of 16 elements. -/
theorem tag_65 (hk : Fintype.card k = 2 ^ 64) (hR : Fintype.card R = 2 ^ 256) (p : R → Fin 9 → k) (key : R → Fin 8 → k) :
    share (fun α : Fin 16 → k => ¬ TagBinds p key α) ≤ 1 / 2 ^ 65 :=
  (tag_share (by norm_num) p key).trans (by rw [hk, hR]; norm_num)
end BindingLedger
