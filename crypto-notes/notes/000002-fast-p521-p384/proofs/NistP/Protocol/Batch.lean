import NistP.Protocol.BatchExec
import NistP.Protocol.Digits
import NistP.Protocol.HalfSize
import NistP.Scalar.RecodeThm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Batch verification

Statements `s_i G - c_i A_i = R_i` are checked together: a combination with random weights `w_i`
must vanish. This is the small-exponents test of Bellare, Garay and Rabin ("Fast batch
verification for modular exponentiation and digital signatures", EUROCRYPT 1998); see also
Naccache, M'Raïhi, Vaudenay, Raphaeli (EUROCRYPT 1994) and, for Schnorr signatures, Bernstein,
Duif, Lange, Schwabe, Yang (ePrint 2011/368). The bound needs of the weights only that different
random strings give different residues modulo `n`, which leaves room to shape them. This, and weights
with few digits, are due to Cheon and Lee ("Use of sparse and/or complex exponents in batch
verification of exponentiations", ePrint 2005/276). Half-size scalars in batches, related to the lattice
weights below, are in ElSheikh, Keskinkurt Paksoy, Cenk and Hasan (TCHES 2025; see ePrint 2026/663).

BIP 340 hashes the weights from all inputs and fixes the first to 1.

Probabilities are counts over all strings: the strings are taken to be uniform, independent, and
independent of the statements.

`Exec.Schnorr.weight` has the weights of `batch_shifted_or_one`. Odd digits, sparse digits, lattice
weights, the random start and setting aside are further design options.
-/
namespace NistP.Vartime
open Finset

variable {n : ℕ} {A : Type*} [AddCommGroup A] {ι : Type*} [Fintype ι]

/-! ## The equation -/

/-- STATUS: The weighted sum of the defects `s_i G - c_i A_i - R_i` is `t G - Σ u_i A_i - Σ w_i R_i`
for any `t = Σ w_i s_i` and `u_i = w_i c_i` modulo `n`. -/
theorem batch_expand (h : PrimeExponent n A) (G : A) (K R : ι → A) (s c w u : ι → ℤ) (t : ℤ)
    (ht : ∑ i, w i * s i ≡ t [ZMOD n]) (hu : ∀ i, w i * c i ≡ u i [ZMOD n]) :
    ∑ i, w i • (s i • G - c i • K i - R i) = t • G - ∑ i, u i • K i - ∑ i, w i • R i := by
  rw [← h.zsmul_congr ht, sum_smul, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [← h.zsmul_congr (hu i)]; module

/-- STATUS: Points that are equal or opposite may be taken together: if `K_i = ε_i Q_{κ(i)}`, then
`Σ u_i K_i = Σ_j (Σ_{κ(i) = j} ε_i u_i) Q_j`. -/
theorem batch_merge {κ : Type*} [Fintype κ] [DecidableEq κ] (Q : κ → A) (key : ι → κ) (ε u : ι → ℤ) :
    ∑ i, u i • ε i • Q (key i) = ∑ j, (∑ i with key i = j, ε i * u i) • Q j := by
  rw [← sum_fiberwise univ key]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_smul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2, mul_comm, mul_smul]

/-- STATUS: (Completeness) If all statements hold, the equation holds for all weights. -/
theorem batch_complete {D : ι → A} (hD : ∀ i, D i = 0) (w : ι → ℤ) : ∑ i, w i • D i = 0 := by
  simp [hD]

/-- STATUS: If statement `j` is false and the other weights are fixed, at most one residue of
`w_j` modulo `n` satisfies the equation. -/
theorem batch_one_residue [DecidableEq ι] (h : PrimeExponent n A) {D : ι → A} {j : ι} (hj : D j ≠ 0)
    {w w' : ι → ℤ} (hw : ∀ i ≠ j, w i = w' i) (h1 : ∑ i, w i • D i = 0)
    (h2 : ∑ i, w' i • D i = 0) : w j ≡ w' j [ZMOD n] := by
  rw [← add_sum_erase _ _ (mem_univ j)] at h1 h2
  rw [sum_congr rfl fun i hi => by rw [hw i (ne_of_mem_erase hi)], ← h2] at h1
  exact (h.zsmul_eq_zsmul_iff hj).1 (add_right_cancel h1)

/-- STATUS: If statement `j` alone is false and its weight is not `0` modulo `n`, the equation
fails. -/
theorem batch_lone (h : PrimeExponent n A) {D : ι → A} {j : ι} (hj : D j ≠ 0)
    (hD : ∀ i ≠ j, D i = 0) {w : ι → ℤ} (hw : ¬ (n : ℤ) ∣ w j) : ∑ i, w i • D i ≠ 0 := by
  rw [sum_eq_single j (fun i _ hi => by rw [hD i hi, smul_zero]) (by simp)]
  exact fun h0 => hj ((h.zsmul_eq_zero_iff_of_not_dvd hw).1 h0)

/-- STATUS: (Random start) `2^l (r G) + ((t - 2^l r) G + T) = t G + T`.

Remark: so an accumulator may start from `r G` at a position `l` above all digits. -/
theorem random_start (G T : A) (t r : ℤ) (l : ℕ) :
    (2 : ℤ) ^ l • r • G + ((t - 2 ^ l * r) • G + T) = t • G + T := by module

/-- STATUS: (Setting aside) In a level of sums `P_i + Q_i`, the pairs of any set `B` may be left
undone: `P_i` stands for the sum, and `Q_i` is added later. -/
theorem set_aside [DecidableEq ι] (P Q : ι → A) (B : Finset ι) :
    ∑ i, (if i ∈ B then P i else P i + Q i) + ∑ i ∈ B, Q i = ∑ i, (P i + Q i) := by
  rw [← sum_ite_mem_eq B Q, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

/-! ## Counting -/

section Counting
variable {Ω : Type*} [Fintype Ω] [DecidableEq ι]

/-- A way to make weights: from the string `z` drawn for statement `i`, a weight, or nothing if
this way does not apply. -/
abbrev Form (ι Ω : Type*) := ι → Ω → Option ℤ

/-- All weights exist and the equation holds. -/
def Passes (D : ι → A) (W : Form ι Ω) (z : ι → Ω) : Prop :=
  ∃ w : ι → ℤ, (∀ i, W i (z i) = some (w i)) ∧ ∑ i, w i • D i = 0

/-- Different strings give different residues modulo `n`. -/
def InjMod (n : ℕ) (f : Ω → Option ℤ) : Prop :=
  ∀ a b x y, f a = some x → f b = some y → x ≡ y [ZMOD n] → a = b

/-- No string gives a multiple of `n`. -/
def NeverZero (n : ℕ) (f : Ω → Option ℤ) : Prop := ∀ a x, f a = some x → ¬ (n : ℤ) ∣ x

open Classical in
/-- The share of the strings `z` for which `E z` holds. -/
noncomputable def share (E : (ι → Ω) → Prop) : ℚ := #{z | E z} / Fintype.card (ι → Ω)

open Classical in
/-- If for every choice of the other strings at most `m` values of string `j` give the event, its
share is at most `m / |Ω|`. -/
theorem share_le_of_slices [Nonempty Ω] {E : (ι → Ω) → Prop} (j : ι) {m : ℕ}
    (h : ∀ z, #{a | E (Function.update z j a)} ≤ m) : share E ≤ m / Fintype.card Ω := by
  have h0 : 0 < Fintype.card Ω := Fintype.card_pos
  have key : #{z | E z} * Fintype.card Ω ≤ m * Fintype.card (ι → Ω) := by
    have := card_le_card_of_injOn (s := univ.filter E ×ˢ (univ : Finset Ω))
      (t := univ.sigma fun z : ι → Ω => ({a | E (Function.update z j a)} : Finset Ω))
      (fun x => ⟨Function.update x.1 j x.2, x.1 j⟩) (fun x hx => by simpa using hx)
      (by
        rintro ⟨z, a⟩ - ⟨z', a'⟩ - e
        simp only [Sigma.mk.injEq, heq_eq_eq] at e
        have h1 := congrArg (Function.update · j (z j)) e.1
        have h2 := congrFun e.1 j
        simp only [Function.update_idem, Function.update_self, Function.update_eq_self] at h1 h2
        rw [e.2, Function.update_eq_self] at h1
        rw [h1, h2])
    rw [card_product, card_sigma, card_univ] at this
    refine this.trans ((sum_le_card_nsmul _ _ _ fun z _ => h z).trans ?_)
    simp [mul_comm]
  rw [share, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast h0)]
  exact_mod_cast key

omit [Fintype Ω] in
theorem Passes.slice_unique (h : PrimeExponent n A) {D : ι → A} {j : ι} (hj : D j ≠ 0)
    {W : Form ι Ω} (hW : InjMod n (W j)) {z z' : ι → Ω} (hz : ∀ i ≠ j, z i = z' i)
    (h1 : Passes D W z) (h2 : Passes D W z') : z j = z' j := by
  obtain ⟨w, hw, e⟩ := h1
  obtain ⟨w', hw', e'⟩ := h2
  refine hW _ _ _ _ (hw j) (hw' j) (batch_one_residue h hj (fun i hi => ?_) e e')
  have := hw i
  rw [hz i hi, hw' i] at this
  exact (Option.some.inj this).symm

/-- STATUS: (Soundness) If statement `j` is false and different strings give different weights
modulo `n` for it, the batch passes for at most a share `1 / |Ω|` of all strings, however each
other weight is made from its own string. -/
theorem batch_sound [Nonempty Ω] (h : PrimeExponent n A) {D : ι → A} {j : ι} (hj : D j ≠ 0)
    {W : Form ι Ω} (hW : InjMod n (W j)) : share (Passes D W) ≤ 1 / Fintype.card Ω := by
  classical
  have := share_le_of_slices (E := Passes D W) j (m := 1) fun z => card_le_one.2 fun a ha b hb => by
    simpa using Passes.slice_unique h hj hW (fun i hi => by simp [hi]) (mem_filter.1 ha).2
      (mem_filter.1 hb).2
  simpa using this

open Classical in
/-- STATUS: (Several strings to a weight) If a map `φ` that is at most `m`-to-one is applied to the
strings first, the share is at most `m / |Ω|`. -/
theorem batch_sound_many_to_one [Nonempty Ω] (h : PrimeExponent n A) {D : ι → A} {j : ι}
    (hj : D j ≠ 0) {Ω' : Type*} {W : Form ι Ω'} (hW : InjMod n (W j)) (φ : Ω → Ω') {m : ℕ}
    (hφ : ∀ b, #{a | φ a = b} ≤ m) :
    share (fun z => Passes D W (φ ∘ z)) ≤ m / Fintype.card Ω := by
  refine share_le_of_slices j fun z => ?_
  rcases eq_empty_or_nonempty ({a | Passes D W (φ ∘ Function.update z j a)} : Finset Ω) with
    e | ⟨a₀, h₀⟩
  · simp [e]
  · refine (card_le_card fun a ha => mem_filter.2 ⟨mem_univ _, ?_⟩).trans (hφ (φ a₀))
    simpa using Passes.slice_unique h hj hW (fun i hi => by simp [hi]) (mem_filter.1 ha).2
      (mem_filter.1 h₀).2

/-- A way to make weights is *sound for the batch* if it is injective at every statement but
possibly `i₀`, whose weight is never zero (a constant, say). -/
def Form.Good (n : ℕ) (W : Form ι Ω) (i₀ : ι) : Prop :=
  NeverZero n (W i₀) ∧ ∀ i ≠ i₀, InjMod n (W i)

open Classical in
/-- STATUS: (Several forms, a first weight that is not random, merged strings) Let the verifier
accept only if one of `k` equations holds, all with weights from the same strings, to which a map
`φ` is applied first that is injective outside a set `B`. In each equation let the weight of
statement `i₀` be never zero and the others be injective modulo `n`. Then a batch with a false
statement is accepted for a share of at most `(k + |B|) / |Ω|` of all strings. -/
theorem batch_sound_forms [Nonempty Ω] (h : PrimeExponent n A) {D : ι → A} (hD : ∃ j, D j ≠ 0)
    {k : ℕ} (W : Fin k → Form ι Ω) (i₀ : ι) (hW : ∀ f, (W f).Good n i₀) (φ : Ω → Ω) (B : Finset Ω)
    (hφ : ∀ a ∉ B, ∀ b ∉ B, φ a = φ b → a = b) {accept : (ι → Ω) → Prop}
    (hacc : ∀ z, accept z → ∃ f, Passes D (W f) (φ ∘ z)) :
    share accept ≤ (k + #B : ℕ) / Fintype.card Ω := by
  by_cases hj : ∃ j ≠ i₀, D j ≠ 0
  · obtain ⟨j, hji, hj⟩ := hj
    refine share_le_of_slices j fun z => ?_
    let T : Fin k → Finset Ω := fun f => {a | a ∉ B ∧ Passes D (W f) (φ ∘ Function.update z j a)}
    have hT : ∀ f, #(T f) ≤ 1 := fun f => card_le_one.2 fun a ha b hb => by
      obtain ⟨-, ha1, ha2⟩ := mem_filter.1 ha
      obtain ⟨-, hb1, hb2⟩ := mem_filter.1 hb
      refine hφ a ha1 b hb1 ?_
      simpa using Passes.slice_unique h hj ((hW f).2 j hji) (fun i hi => by simp [hi]) ha2 hb2
    calc _ ≤ #(univ.biUnion T ∪ B) := card_le_card fun a ha => by
            obtain ⟨f, hf⟩ := hacc _ (mem_filter.1 ha).2
            by_cases hB : a ∈ B
            · exact mem_union_right _ hB
            · exact mem_union_left _ (mem_biUnion.2 ⟨f, mem_univ _, by simp [T, hB, hf]⟩)
      _ ≤ #(univ.biUnion T) + #B := card_union_le _ _
      _ ≤ k + #B := by
            have := card_biUnion_le_card_mul univ T 1 fun f _ => hT f
            simp only [card_univ, Fintype.card_fin, mul_one] at this
            omega
  · push Not at hj
    have h0 : D i₀ ≠ 0 := by
      obtain ⟨j, hj'⟩ := hD
      by_cases e : j = i₀
      · exact e ▸ hj'
      · exact absurd (hj j e) hj'
    have : ∀ z, ¬ accept z := fun z hz => by
      obtain ⟨f, w, hw, e⟩ := hacc z hz
      exact batch_lone h h0 hj ((hW f).1 _ _ (hw i₀)) e
    simp only [share, this, filter_false, card_empty, Nat.cast_zero, zero_div]
    positivity

/-- STATUS: (One weight is free) If the weight of statement `i₀` is never zero, a constant for
instance, and the others are injective modulo `n`, a batch with a false statement passes for a
share of at most `1 / |Ω|`. -/
theorem batch_sound_first_free [Nonempty Ω] (h : PrimeExponent n A) {D : ι → A}
    (hD : ∃ j, D j ≠ 0) {W : Form ι Ω} {i₀ : ι} (hW : W.Good n i₀) :
    share (Passes D W) ≤ 1 / Fintype.card Ω := by
  simpa using batch_sound_forms h hD (k := 1) (fun _ => W) i₀ (fun _ => hW) id ∅
    (fun _ _ _ _ e => e) (accept := Passes D W) fun z hz => ⟨0, hz⟩

/-- STATUS: (The bound `3 / |Ω|`) Two equations with weights from the same strings, in which one
string `a₀` is taken as another, each with weights that are injective modulo `n` but for one
statement, the same in both, whose weight is never zero: a batch with a false statement is accepted
for a share of at most `3 / |Ω|`.

Remark: the second equation counts because whether the first is decided may depend on the weights. -/
theorem batch_sound_two_forms [Nonempty Ω] [DecidableEq Ω] (h : PrimeExponent n A) {D : ι → A}
    (hD : ∃ j, D j ≠ 0) {W₁ W₂ : Form ι Ω} {i₀ : ι} (h₁ : W₁.Good n i₀) (h₂ : W₂.Good n i₀)
    (a₀ a₁ : Ω) {accept : (ι → Ω) → Prop}
    (hacc : ∀ z, accept z → Passes D W₁ (fun i => if z i = a₀ then a₁ else z i) ∨
      Passes D W₂ (fun i => if z i = a₀ then a₁ else z i)) :
    share accept ≤ 3 / Fintype.card Ω := by
  have := batch_sound_forms h hD ![W₁, W₂] i₀ (by simp [Fin.forall_fin_two, h₁, h₂])
    (fun a => if a = a₀ then a₁ else a) {a₀} (fun a ha b hb e => by simp_all) (accept := accept)
    fun z hz => by simpa [Fin.exists_fin_two, Function.comp_def] using hacc z hz
  norm_num at this ⊢
  exact this

end Counting

/-! ## Maps from strings to weights -/

section Weights
variable {Ω : Type*}

/-- STATUS: A factor that is not `0` modulo the prime `n`, such as a power of two that moves a
weight to other places, keeps a map to weights injective and never zero. -/
theorem scale_weight (hn : n.Prime) {k : ℤ} (hk : ¬ (n : ℤ) ∣ k) {f : Ω → Option ℤ} :
    (InjMod n f → InjMod n fun z => (f z).map (k * ·)) ∧
    (NeverZero n f → NeverZero n fun z => (f z).map (k * ·)) := by
  have hp := Nat.prime_iff_prime_int.1 hn
  constructor
  · intro h a b x y hx hy e
    obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.1 hx
    obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    refine h a b x y hx' hy' (Int.modEq_iff_dvd.2 ?_)
    exact (hp.dvd_or_dvd (mul_sub k y x ▸ e.dvd)).resolve_left hk
  · intro h a x hx hd
    obtain ⟨x, hx', rfl⟩ := Option.map_eq_some_iff.1 hx
    exact h a x hx' ((hp.dvd_or_dvd hd).resolve_left hk)

/-- STATUS: The string itself, as a number in `[1, N)` with `N ≤ n`, is an injective weight and
never zero. -/
theorem plain_weight {N : ℕ} (hN : N ≤ n) :
    InjMod n (fun z : Fin N => if z.1 = 0 then none else some (z.1 : ℤ)) ∧
    NeverZero n (fun z : Fin N => if z.1 = 0 then none else some (z.1 : ℤ)) := by
  constructor
  · intro a b x y hx hy e
    have ha := a.2; have hb := b.2
    simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hx hy
    have := eq_of_modEq_of_abs_sub_lt e (by rw [abs_lt]; omega)
    exact Fin.ext (by omega)
  · intro a x hx
    have ha := a.2
    simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hx
    exact not_dvd_of_abs_lt (by omega) (by rw [abs_lt]; omega)

/-- Digits that differ by at most `M < 2^w` and give congruent values are equal, if the greatest
possible difference of values is below `n`. -/
theorem evalDigits_inj_mod {w m : ℕ} {M : ℤ} (hw : 1 ≤ w) (hM : M < 2 ^ w)
    (hn : M * (2 ^ (w * m) - 1) < n * (2 ^ w - 1)) {ds ds' : List ℤ} (hl : ds.length = m)
    (h : List.Forall₂ (fun d d' => |d - d'| ≤ M) ds ds')
    (he : evalDigits w ds ≡ evalDigits w ds' [ZMOD n]) : ds = ds' := by
  refine evalDigits_inj hM h (eq_of_modEq_of_abs_sub_lt he ?_)
  have h1 := abs_evalDigits_sub_le (w := w) h
  have h2 : (0 : ℤ) < 2 ^ w - 1 := sub_pos.2 (one_lt_pow₀ (by norm_num) (by omega))
  rw [← evalDigits_replicate_one, ← hl] at hn
  rw [abs_sub_comm]
  refine h1.trans_lt (lt_of_mul_lt_mul_right ?_ h2.le)
  linarith

private theorem forall₂_map {α β : Type*} {r : α → β → Prop} {p : ℕ → Prop} {f : ℕ → α} {g : ℕ → β}
    (h : ∀ a b, p a → p b → r (f a) (g b)) : ∀ {l l' : List ℕ}, l.length = l'.length →
    (∀ a ∈ l, p a) → (∀ b ∈ l', p b) → List.Forall₂ r (l.map f) (l'.map g)
  | [], [], _, _, _ => .nil
  | a :: _, b :: _, e, h1, h2 =>
    .cons (h a b (h1 a (by simp)) (h2 b (by simp))) (forall₂_map h (by simpa using e)
      (fun x hx => h1 x (by simp [hx])) fun x hx => h2 x (by simp [hx]))

private theorem evalDigits_zeros (w : ℕ) (l : List ℕ) :
    evalDigits w (l.map fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, evalDigits, ih]; simp

/-- A weight whose digits `f b` are non-zero and at most `M` in size is never zero. -/
private theorem digits_neverZero {w v m N : ℕ} {M : ℤ} (hw : 1 ≤ w) (hm : 1 ≤ m) (hM : M < 2 ^ w)
    (hn : M * (2 ^ (w * m) - 1) < n * (2 ^ w - 1)) {f : ℕ → ℤ}
    (hf : ∀ b < 2 ^ v, f b ≠ 0 ∧ |f b| ≤ M) :
    NeverZero n fun z : Fin N => some (evalDigits w ((radixDigits v m z).map f)) := by
  rintro z _ ⟨rfl⟩ hd
  have := evalDigits_inj_mod hw hM hn (ds := (radixDigits v m z).map f)
    (ds' := (radixDigits v m z).map fun _ => 0) (by simp)
    (forall₂_map (p := (· < 2 ^ v)) (fun a _ ha _ => by simpa using (hf a ha).2) rfl
      (fun _ => lt_of_mem_radixDigits) fun _ => lt_of_mem_radixDigits)
    (by rw [evalDigits_zeros]; exact Int.modEq_zero_iff_dvd.2 hd)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (hf _ (Nat.mod_lt _ (by positivity))).1 (List.cons.inj this).1

/-- STATUS: (Odd digits) For odd `n`, `w ≥ 4` and `15 (2^(w m) - 1) < n (2^w - 1)`, the weights
`Σ (2 z_j - 15) 2^(w j)` from strings of `4 m` bits are injective modulo `n` and never zero. -/
theorem oddDigitWeight_good {w m N : ℕ} (hodd : n % 2 = 1) (hw : 4 ≤ w) (hm : 1 ≤ m)
    (hn : (15 : ℤ) * (2 ^ (w * m) - 1) < n * (2 ^ w - 1)) (hN : N ≤ 2 ^ (4 * m)) :
    InjMod n (fun z : Fin N => some (oddDigitWeight w m z)) ∧
    NeverZero n (fun z : Fin N => some (oddDigitWeight w m z)) := by
  have h16 : (15 : ℤ) < 2 ^ w :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hw)
  refine ⟨?_, digits_neverZero (by omega) hm h16 hn fun b hb => ⟨by omega, by rw [abs_le]; omega⟩⟩
  rintro a b _ _ ⟨rfl⟩ ⟨rfl⟩ e
  have key : ∀ z, oddDigitWeight w m z
      = 2 * evalDigits w ((radixDigits 4 m z).map fun (b : ℕ) => (b : ℤ))
        + -15 * evalDigits w (List.replicate m 1) := fun z => by
    have := evalDigits_map_affine w 2 (-15) ((radixDigits 4 m z).map fun (b : ℕ) => (b : ℤ))
    rw [List.map_map, List.length_map, length_radixDigits] at this
    exact this
  rw [key, key] at e
  have e2 := Int.ModEq.dvd (Int.ModEq.add_right_cancel' _ e)
  rw [← mul_sub] at e2
  replace e2 := Int.modEq_iff_dvd.2 (Int.dvd_of_dvd_mul_right_of_gcd_one e2 (by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, Int.gcd_natCast_natCast]
    exact Nat.coprime_two_right.2 (Nat.odd_iff.2 hodd)))
  have := evalDigits_inj_mod (by omega) h16 hn (by simp)
    (forall₂_map (p := (· < 2 ^ 4)) (fun a b ha hb => by rw [abs_le]; omega) (by simp)
      (fun _ => lt_of_mem_radixDigits) fun _ => lt_of_mem_radixDigits) e2
  exact Fin.ext (radixDigits_inj (a.2.trans_le hN) (b.2.trans_le hN)
    (List.map_injective_iff.2 Nat.cast_injective this))

private theorem blockValue_spec :
    (∀ a < 256, blockValue a ≠ 0 ∧ |blockValue a| ≤ 15 * 2 ^ 15) ∧
    ∀ a < 256, ∀ b < 256, blockValue a = blockValue b → a = b := by decide +kernel

-- One shape of the sparse exponents of Cheon and Lee (ePrint 2005/276).
/-- STATUS: (Sparse digits) For blocks of `w ≥ 20` places with one odd digit below 16 at one of
`2^e ≤ 16` places, and `30 · 2^15 (2^(w m) - 1) < n (2^w - 1)`, the weights from strings of
`(4 + e) m` bits are injective modulo `n` and never zero. -/
theorem sparseWeight_good {w e m N : ℕ} (hw : 20 ≤ w) (he : e ≤ 4) (hm : 1 ≤ m)
    (hn : (30 * 2 ^ 15 : ℤ) * (2 ^ (w * m) - 1) < n * (2 ^ w - 1)) (hN : N ≤ 2 ^ ((4 + e) * m)) :
    InjMod n (fun z : Fin N => some (sparseWeight w e m z)) ∧
    NeverZero n (fun z : Fin N => some (sparseWeight w e m z)) := by
  have h20 : (30 * 2 ^ 15 : ℤ) < 2 ^ w :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hw)
  have h8 : ∀ b < 2 ^ (4 + e), b < 256 := fun b hb =>
    hb.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 4 + e ≤ 8))
  refine ⟨?_, digits_neverZero (by omega) hm h20 hn fun b hb =>
    ⟨(blockValue_spec.1 b (h8 b hb)).1, (blockValue_spec.1 b (h8 b hb)).2.trans (by norm_num)⟩⟩
  rintro a b _ _ ⟨rfl⟩ ⟨rfl⟩ e'
  have := evalDigits_inj_mod (by omega) h20 hn (by simp)
    (forall₂_map (p := (· < 256)) (fun a b ha hb => by
        have := (blockValue_spec.1 a ha).2; have := (blockValue_spec.1 b hb).2
        rw [abs_le] at *; omega) (by simp)
      (fun _ h => h8 _ (lt_of_mem_radixDigits h)) fun _ h => h8 _ (lt_of_mem_radixDigits h)) e'
  refine Fin.ext (radixDigits_inj (a.2.trans_le hN) (b.2.trans_le hN) ?_)
  refine List.ext_getElem (by simp) fun i h1 h2 => blockValue_spec.2
    _ (h8 _ (lt_of_mem_radixDigits (List.getElem_mem h1)))
    _ (h8 _ (lt_of_mem_radixDigits (List.getElem_mem h2))) ?_
  simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using congrArg (·[i]?) this

/-- STATUS: (Negative) With sixteen places for the digit, blocks of 19 places are too close: two
strings give the same weight. -/
theorem sparseWeight_19_not_injective : sparseWeight 19 4 2 0x08ff = sparseWeight 19 4 2 0x18f7 := by
  decide

/-- The conditions on sizes hold for these shapes: 32 odd digits four or five places apart on both
curves; 16 sparse digits in blocks of 32 (P-521) or 24 (P-384) places; 22 in blocks of 20 (P-521). -/
theorem weight_shapes :
    (∀ c ∈ [params521, params384], ∀ w ∈ [4, 5],
      (15 : ℤ) * (2 ^ (w * 32) - 1) < c.n * (2 ^ w - 1)) ∧
    (30 * 2 ^ 15 : ℤ) * (2 ^ (32 * 16) - 1) < params521.n * (2 ^ 32 - 1) ∧
    (30 * 2 ^ 15 : ℤ) * (2 ^ (24 * 16) - 1) < params384.n * (2 ^ 24 - 1) ∧
    (30 * 2 ^ 15 : ℤ) * (2 ^ (20 * 22) - 1) < params521.n * (2 ^ 20 - 1) := by decide +kernel

/-- STATUS: From strings of 128 bits, these weights are injective modulo `n` and never zero: 32 odd
digits four or five places apart, on both curves; 16 sparse digits at one of 16 places in blocks of 32
(P-521) or 24 (P-384); 22 sparse digits at one of 4 places in blocks of 20 (P-521). -/
theorem weight_shapes_good :
    (∀ c ∈ [params521, params384], ∀ w ∈ [4, 5],
      InjMod c.n (fun z : Fin (2 ^ 128) => some (oddDigitWeight w 32 z)) ∧
      NeverZero c.n (fun z : Fin (2 ^ 128) => some (oddDigitWeight w 32 z))) ∧
    ∀ x ∈ [(params521, 32, 4, 16), (params384, 24, 4, 16), (params521, 20, 2, 22)],
      InjMod x.1.n (fun z : Fin (2 ^ 128) => some (sparseWeight x.2.1 x.2.2.1 x.2.2.2 z)) ∧
      NeverZero x.1.n (fun z : Fin (2 ^ 128) => some (sparseWeight x.2.1 x.2.2.1 x.2.2.2 z)) := by
  obtain ⟨h1, h2, h3, h4⟩ := weight_shapes
  constructor
  · intro c hc w hw
    refine oddDigitWeight_good ?_ ?_ (by decide) (h1 c hc w hw) le_rfl
    · revert c; decide +kernel
    · revert w; decide
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact sparseWeight_good (by decide) (by decide) (by decide) h2 le_rfl
    · exact sparseWeight_good (by decide) (by decide) (by decide) h3 le_rfl
    · exact sparseWeight_good (by decide) (by decide) (by decide) h4 (by norm_num)

/-- STATUS: (Lattice weights) Let `(a, s)` and `(b, t)` be independent and fixed, and `2 B ≤ n`.
If different strings give different coefficients, the weights of the lattice vectors that pass the
checks (sizes below `B`, `w ≠ 0`, `w c = u`) are injective modulo `n` and never zero. Nothing else
is asked of the two vectors.

Remark: how often a vector passes the checks depends on the two vectors; see `batch_lattice_reduced`. -/
theorem latticeWeight_good {B : ℕ} (hB : 2 * B ≤ n) {c a s b t : ℤ} (hdet : a * t - b * s ≠ 0)
    {f : Ω → ℤ × ℤ} (hf : Function.Injective f) :
    InjMod n (fun z => latticeWeight n B c a s b t (f z)) ∧
    NeverZero n (fun z => latticeWeight n B c a s b t (f z)) := by
  constructor
  · intro z z' w w' hw hw' e
    simp only [latticeWeight, Option.ite_none_right_eq_some, Option.some.injEq] at hw hw'
    simp only [latticeVector] at hw hw'
    obtain ⟨⟨h1, h2, -, h4⟩, rfl⟩ := hw
    obtain ⟨⟨h1', h2', -, h4'⟩, rfl⟩ := hw'
    apply hf
    generalize f z = v at *
    generalize f z' = v' at *
    obtain ⟨x, y⟩ := v
    obtain ⟨x', y'⟩ := v'
    simp only at *
    have ew := eq_of_modEq_of_abs_sub_lt e (by rw [abs_lt]; omega)
    have eu : x * b + y * a = x' * b + y' * a := by
      refine eq_of_modEq_of_abs_sub_lt (n := n) (Int.modEq_iff_dvd.2 ?_) (by rw [abs_lt]; omega)
      convert Int.dvd_sub (Int.dvd_of_emod_eq_zero h4) (Int.dvd_of_emod_eq_zero h4') using 1
      rw [ew]; ring
    have hx : x = x' := mul_right_cancel₀ hdet (by linear_combination a * ew - s * eu)
    have hy : y = y' := mul_right_cancel₀ hdet (by linear_combination t * eu - b * ew)
    rw [hx, hy]
  · intro z w hw
    simp only [latticeWeight, Option.ite_none_right_eq_some, Option.some.injEq] at hw
    obtain ⟨⟨-, h2, h3, -⟩, rfl⟩ := hw
    exact not_dvd_of_abs_lt h3 (by rw [abs_lt]; omega)

/-- STATUS: Cutting a string at bit `h` and making of the two parts coefficients of fixed parities
is injective. -/
theorem parityCoeffs_injective (h h' : ℕ) (px py : ℤ) :
    Function.Injective fun z : ℕ =>
      (parityCoeff h px (z % 2 ^ h), parityCoeff h' py (z / 2 ^ h)) := by
  intro z z' e
  simp only [parityCoeff, Prod.mk.injEq] at e
  rw [← Nat.div_add_mod z (2 ^ h), ← Nat.div_add_mod z' (2 ^ h),
    show z / 2 ^ h = z' / 2 ^ h by omega, show z % 2 ^ h = z' % 2 ^ h by omega]

/-- STATUS: Replacing `(0, 0)` and moving a coefficient to the other side when the vector is too
long keeps the coefficients of different pairs different, provided that a vector and its negative
fit alike. -/
theorem pickCoeffs_injective {X Y : ℤ} {fits : ℤ → ℤ → Bool}
    (hfits : ∀ x y, fits (-x) (-y) = fits x y) {x y x' y' : ℤ}
    (hx : -X ≤ x ∧ x < X) (hy : -Y ≤ y ∧ y < Y) (hx' : -X ≤ x' ∧ x' < X) (hy' : -Y ≤ y' ∧ y' < Y)
    (e : pickCoeffs X Y fits x y = pickCoeffs X Y fits x' y') : x = x' ∧ y = y' := by
  have hs : fits (-X) 0 = fits X 0 := by simpa using hfits X 0
  have key : ∀ x y, -X ≤ x ∧ x < X → ∀ p q, pickCoeffs X Y fits x y = (p, q) →
      (x = 0 ∧ y = 0 ∧ p = X ∧ (q = 0 ∧ fits X 0 = true ∨ q = -2 * Y)) ∨ (¬ (x = 0 ∧ y = 0) ∧
        (p = x ∧ q = y ∨ (x < 0 ∧ p = x + 2 * X ∨ 0 ≤ x ∧ p = x - 2 * X) ∧ q = y ∧
          ¬ (x = -X ∧ y = 0 ∧ fits X 0 = true) ∨
        p = x ∧ (y < 0 ∧ q = y + 2 * Y ∨ 0 ≤ y ∧ q = y - 2 * Y))) := by
    intro x y hx p q e
    by_cases h0 : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h0
      have e1 : ¬ X < 0 := by omega
      have e2 : X - 2 * X = -X := by ring
      simp only [pickCoeffs, and_self, ite_true, e1, ite_false, e2, hs, lt_irrefl] at e
      left
      split_ifs at e with h <;> simp only [Prod.mk.injEq] at e
      · exact ⟨rfl, rfl, e.1.symm, .inl ⟨e.2.symm, h⟩⟩
      · exact ⟨rfl, rfl, e.1.symm, .inr (by omega)⟩
    · simp only [pickCoeffs, h0, ite_false] at e
      refine .inr ⟨h0, ?_⟩
      by_cases h1 : fits x y = true
      · simp only [h1, ite_true, Prod.mk.injEq] at e; omega
      · have h2 : ¬ (x = -X ∧ y = 0 ∧ fits X 0 = true) := by
          rintro ⟨rfl, rfl, h⟩; exact h1 (hs ▸ h)
        simp only [h1, Bool.false_eq_true, ite_false] at e
        split_ifs at e <;> simp only [Prod.mk.injEq] at e <;>
          first
          | exact .inr (.inl ⟨by omega, by omega, h2⟩)
          | exact .inr (.inr (by omega))
  obtain ⟨⟨p, q⟩, hpq⟩ : ∃ v, pickCoeffs X Y fits x y = v := ⟨_, rfl⟩
  have h1 := key x y hx p q hpq
  have h2 := key x' y' hx' p q (e.symm.trans hpq)
  clear key e hpq
  by_cases hf : fits X 0 = true <;>
    simp only [hf, and_true, and_false, Bool.false_eq_true, false_or, not_false_eq_true]
      at h1 h2 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

end Weights

/-- STATUS: With coefficients from a box, moved in this way, the lattice weights that pass the checks
are injective modulo `n` and never zero.

Remark: the last choice need not fit; then the check of sizes refuses it. -/
theorem latticeWeight_pick_good {B : ℕ} (hB : 2 * B ≤ n) {c a s b t X Y : ℤ}
    (hdet : a * t - b * s ≠ 0) {fits : ℤ → ℤ → Bool} (hfits : ∀ x y, fits (-x) (-y) = fits x y) :
    let f := fun z : {p : ℤ × ℤ // (-X ≤ p.1 ∧ p.1 < X) ∧ -Y ≤ p.2 ∧ p.2 < Y} =>
      latticeWeight n B c a s b t (pickCoeffs X Y fits z.1.1 z.1.2)
    InjMod n f ∧ NeverZero n f :=
  latticeWeight_good hB hdet fun z z' e => Subtype.ext
    (Prod.ext_iff.2 (pickCoeffs_injective hfits z.2.1 z.2.2 z'.2.1 z'.2.2 e))

/-- STATUS: (Lattice weights, put together) Let each statement have two independent vectors, and let its
weight be that of the lattice vector whose coefficients, of given parities, are made of the two parts
of its string, cut at a place of its own. A batch with a false statement passes for a share of at most `1 / N` of the strings
below `N`. -/
theorem batch_lattice [DecidableEq ι] (h : PrimeExponent n A) {D : ι → A} {j : ι} (hj : D j ≠ 0)
    {B N : ℕ} [NeZero N] (hB : 2 * B ≤ n) (c a s b t px py : ι → ℤ) (hdet : a j * t j - b j * s j ≠ 0)
    (l l' : ι → ℕ) :
    share (Passes D fun i (z : Fin N) => latticeWeight n B (c i) (a i) (s i) (b i) (t i)
      (parityCoeff (l i) (px i) (z % 2 ^ l i), parityCoeff (l' i) (py i) (z / 2 ^ l i))) ≤ 1 / N := by
  have := batch_sound h hj (W := fun i (z : Fin N) => latticeWeight n B (c i) (a i) (s i) (b i) (t i)
      (parityCoeff (l i) (px i) (z % 2 ^ l i), parityCoeff (l' i) (py i) (z / 2 ^ l i)))
    (latticeWeight_good hB hdet (f := fun z : Fin N =>
      (parityCoeff (l j) (px j) (z % 2 ^ l j), parityCoeff (l' j) (py j) (z / 2 ^ l j)))
      fun x y e => Fin.ext (parityCoeffs_injective _ _ _ _ e)).1
  rwa [Fintype.card_fin] at this

/-- Modulo 10007 with `c = 1234` and the basis `(135, -8)`, `(19, 73)`: all sixteen strings of four bits
give a weight. -/
example : ∀ z < 16, (latticeWeight 10007 1000 1234 135 (-8) 19 73
    (parityCoeff 2 1 (z % 4), parityCoeff 2 1 (z / 4))).isSome := by decide

/-! ## On the curves -/

private theorem n_large (C : Curve) : 2 ^ 255 < C.n :=
  (Nat.pow_le_pow_right (by norm_num) (by have := C.bits_large; omega)).trans_lt C.n_lower

/-- STATUS: (Plain weights) On the curve, with weights of 128 random bits in which `0` is taken as
`1`, the equation `(Σ w_i s_i) G - Σ (w_i c_i) A_i - Σ w_i R_i = O` holds for all strings if every
`s_i G - c_i A_i = R_i` is true, and for a share of at most `2 / 2^128` if one is false. -/
theorem batch_plain (C : Curve) [DecidableEq ι] (K R : ι → C.Point) (s c : ι → ℤ) :
    let E := fun z : ι → Fin (2 ^ 128) =>
      (∑ i, (nonZero (z i) : ℤ) * s i) • C.G - ∑ i, ((nonZero (z i) : ℤ) * c i) • K i
        - ∑ i, (nonZero (z i) : ℤ) • R i = 0
    ((∀ i, s i • C.G - c i • K i = R i) → ∀ z, E z) ∧
    ((∃ j, s j • C.G - c j • K j ≠ R j) → share E ≤ 2 / 2 ^ 128) := by
  intro E
  have hE : ∀ z, E z ↔ ∑ i, (nonZero (z i) : ℤ) • (s i • C.G - c i • K i - R i) = 0 := fun z => by
    rw [batch_expand C.primeExponent C.G K R s c _ _ _ (Int.ModEq.refl _) fun _ => Int.ModEq.refl _]
  refine ⟨fun h z => (hE z).2 (batch_complete (fun i => sub_eq_zero.2 (h i)) _), fun ⟨j, hj⟩ => ?_⟩
  have hp := plain_weight (n := C.n) (N := 2 ^ 128) (by have := n_large C; omega)
  have := batch_sound_forms C.primeExponent (D := fun i => s i • C.G - c i • K i - R i)
    ⟨j, sub_ne_zero.2 hj⟩ (k := 1) (fun _ _ => _) j (fun _ => ⟨hp.2, fun _ _ => hp.1⟩)
    (fun a => if a = 0 then 1 else a) {0} (fun a ha b hb e => by simp_all) (accept := E)
    fun z hz => ⟨0, fun i => nonZero (z i), fun i => by
      by_cases h0 : z i = 0
      · simp [h0, nonZero]
      · have : (z i).1 ≠ 0 := fun h => h0 (Fin.ext h)
        simp [h0, this, nonZero], (hE z).1 hz⟩
  norm_num at this ⊢
  exact this

/-- STATUS: (Shifted odd digits) On the curve, with the weights `2^(l_i) Σ_j (2 z_j - 15) 16^j` from
128 random bits each and any fixed shifts `l_i`, a batch with a false statement passes for a share
of at most `1 / 2^128`. -/
theorem batch_shifted_odd (C : Curve) [DecidableEq ι] {D : ι → C.Point} {j : ι} (hj : D j ≠ 0)
    (l : ι → ℕ) :
    share (fun z : ι → Fin (2 ^ 128) => ∑ i, (2 ^ l i * oddDigitWeight 4 32 (z i)) • D i = 0)
      ≤ 1 / 2 ^ 128 := by
  have hodd : C.n % 2 = 1 := C.n_prime.eq_two_or_odd.resolve_left C.two_lt_n.ne'
  have hl := n_large C
  have h1 := (oddDigitWeight_good (w := 4) (m := 32) (N := 2 ^ 128) hodd le_rfl (by norm_num)
    (by omega) le_rfl).1
  have h2 : ¬ (C.n : ℤ) ∣ 2 ^ l j := fun h => by
    have := Int.le_of_dvd (by norm_num)
      ((Nat.prime_iff_prime_int.1 C.n_prime).dvd_of_dvd_pow h)
    omega
  have := batch_sound C.primeExponent hj
    (W := fun i (z : Fin (2 ^ 128)) => some (2 ^ l i * oddDigitWeight 4 32 z))
    ((scale_weight C.n_prime h2).1 h1)
  rw [Fintype.card_fin] at this
  convert this using 2
  · ext z
    exact ⟨fun h => ⟨_, fun _ => rfl, h⟩, fun ⟨w, hw, e⟩ => by
      rw [← e]; exact sum_congr rfl fun i _ => by rw [Option.some.inj (hw i)]⟩
  · norm_num

/-- STATUS: (Shifted odd numbers) On the curve, with the weights `(z_i | 1) 2^(l_i)` from 128 random
bits each and any fixed shifts `l_i`, a batch with a false statement passes for a share of at most
`1 / 2^127`; and no such weight is `0` modulo `n`. -/
theorem batch_shifted_or_one (C : Curve) [DecidableEq ι] {D : ι → C.Point} {j : ι} (hj : D j ≠ 0)
    (l : ι → ℕ) :
    share (fun z : ι → Fin (2 ^ 128) => ∑ i, ((((z i).1 ||| 1) * 2 ^ l i : ℕ) : ℤ) • D i = 0)
      ≤ 1 / 2 ^ 127 ∧
    ∀ (z : Fin (2 ^ 128)) (l : ℕ), ¬ (C.n : ℤ) ∣ ((z.1 ||| 1) * 2 ^ l : ℕ) := by
  have hl := n_large C
  have h2 : ∀ l : ℕ, ¬ (C.n : ℤ) ∣ 2 ^ l := fun l h => by
    have := Int.le_of_dvd (by norm_num)
      ((Nat.prime_iff_prime_int.1 C.n_prime).dvd_of_dvd_pow h)
    omega
  have hor := or_one_eq
  have hp := plain_weight (n := C.n) (N := 2 ^ 128) (by omega)
  let φ : Fin (2 ^ 128) → Fin (2 ^ 128) := fun a => ⟨a.1 ||| 1, by have := a.2; rw [hor]; omega⟩
  have hW : ∀ (a : Fin (2 ^ 128)) (l : ℕ),
      (if (φ a).1 = 0 then none else some ((φ a).1 : ℤ)).map ((2 : ℤ) ^ l * ·)
        = some (((a.1 ||| 1) * 2 ^ l : ℕ) : ℤ) := fun a l => by
    rw [ite_eq_right (by simp only [φ, hor]; omega), Option.map_some, mul_comm]
    push_cast; rfl
  refine ⟨?_, fun z l => (scale_weight C.n_prime (h2 l)).2 hp.2 _ _ (hW z l)⟩
  have := batch_sound_many_to_one C.primeExponent hj
    (W := fun i (z : Fin (2 ^ 128)) =>
      (if z.1 = 0 then none else some (z.1 : ℤ)).map ((2 : ℤ) ^ l i * ·))
    ((scale_weight C.n_prime (h2 _)).1 hp.1) φ (m := 2) fun b => by
      refine (card_le_card_of_injOn (t := (univ : Finset (Fin 2)))
        (fun a => ⟨a.1 % 2, by omega⟩) (fun _ _ => by simp) ?_).trans (by simp)
      intro a ha a' ha' e
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, φ, Fin.ext_iff, hor] at ha ha' e
      exact Fin.ext (by omega)
  rw [Fintype.card_fin] at this
  refine le_trans (le_of_eq (congrArg _ (funext fun z => propext ?_))) (this.trans (by norm_num))
  exact ⟨fun h => ⟨_, fun i => hW (z i) (l i), h⟩, fun ⟨w, hw, e⟩ => by
    rw [← e]; exact sum_congr rfl fun i _ => by
      rw [Option.some.inj ((hW (z i) (l i)).symm.trans (hw i))]⟩

/-- The bound is attained: in `ZMod 5` with the defects `1` and `-1` and the weights `0 … 3`, four
of the sixteen pairs of strings pass. -/
example : #{z : Fin 2 → Fin 4 | ∑ i, ((z i).1 : ℤ) • (![1, -1] i : ZMod 5) = 0} = 4 := by decide

end NistP.Vartime
