import Stateless.Statement.Attempt
import Nunatak.Proof.CoverFiber
import Mathlib
/-! # Coverage for four pieces

The proofs of `CoversNonce` and `CoversW` (Lemma 1). A party that lacks one piece knows the other summands, and needs only
a summary of them (`Known`): their sum, the sum of their indices, and the sums of their top parts `⌊X/q⌋`, low parts
`X mod q` and cells `⌊2^b (X mod q)/q⌋`. The rounding adds the hidden piece's index and a constant `s`. As for three
pieces, the carry of the cells is `p` or `p + 1`, and it is `p + 1` exactly when the hidden low part reaches the start of
one cell; so as the hidden low part runs over `[0, q)`, the remainder runs once over a window of `q` integers, and the
rounding and the remainder fix the hidden piece. The window starts at `a₀` with `-s q ≤ 2^b a₀ ≤ n (q - 1) - s q + 2^b - 1`
for `n` known summands: `[-63, 128]` for the nonce (three pieces, `s = 1`, `b = 17`) and `[-511, 512]` for `w` (three
pieces and the shift, `s = 2`, `b = 15`).

The general part runs for any positive modulus `m` in place of `q`, as in the proof for three pieces. -/
noncomputable section
namespace Stateless
open Classical Finset Function Common
open Nunatak (NoncePiece index repFrom indexAt repAt)
open scoped BigOperators ENNReal

section Known
variable {m : ℕ}

/-- What a party that lacks one piece knows of the other summands, for the modulus `m`: their sum `V`, the sum `I` of their
indices, and, for `n` summands, the sums `top`, `low` and `cells` of their top parts, low parts and cells. -/
structure Known (m k b n : ℕ) (V : ZMod (k * m)) (I top low cells : ℕ) : Prop where
  sum_eq : V = (m : ZMod (k * m)) * (top : ZMod (k * m)) + (low : ZMod (k * m))
  index_eq : I = 2 ^ b * top + cells
  cells_le : m * cells ≤ 2 ^ b * low
  le_cells : 2 ^ b * low ≤ m * cells + n * (m - 1)

/-- A point of `ℤ/km` is `m` times its top part plus its low part. -/
theorem val_split {k : ℕ} [NeZero (k * m)] (x : ZMod (k * m)) :
    x = (m : ZMod (k * m)) * ((x.val / m : ℕ) : ZMod (k * m)) + ((x.val % m : ℕ) : ZMod (k * m)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.div_add_mod x.val m]
  push_cast; ring

theorem cell_le (b ξ : ℕ) : m * (2 ^ b * ξ / m) ≤ 2 ^ b * ξ := by
  rw [mul_comm]; exact Nat.div_mul_le_self _ _

theorem le_cell (hm : 0 < m) (b ξ : ℕ) : 2 ^ b * ξ ≤ m * (2 ^ b * ξ / m) + 1 * (m - 1) := by
  have h := Nat.lt_div_mul_add (a := 2 ^ b * ξ) hm
  generalize 2 ^ b * ξ = a at h ⊢
  generalize a / m = t at h ⊢
  rw [one_mul, mul_comm]
  have : t * m + m - 1 = t * m + (m - 1) := by omega
  omega

/-- One summand, known. -/
theorem knownOne (hm : 0 < m) {k b : ℕ} [NeZero (k * m)] (x : ZMod (k * m)) :
    Known m k b 1 x (indexAt m k b x) (x.val / m) (x.val % m) (2 ^ b * (x.val % m) / m) :=
  ⟨val_split x, Nunatak.indexAt_split hm k b x, cell_le b _, le_cell hm b _⟩

/-- Two groups of known summands, together. -/
theorem Known.add {k b n1 n2 : ℕ} {V1 V2 : ZMod (k * m)} {I1 I2 t1 t2 l1 l2 c1 c2 : ℕ}
    (K1 : Known m k b n1 V1 I1 t1 l1 c1) (K2 : Known m k b n2 V2 I2 t2 l2 c2) :
    Known m k b (n1 + n2) (V1 + V2) (I1 + I2) (t1 + t2) (l1 + l2) (c1 + c2) where
  sum_eq := by rw [K1.sum_eq, K2.sum_eq]; push_cast; ring
  index_eq := by rw [K1.index_eq, K2.index_eq]; ring
  cells_le := by rw [mul_add, mul_add]; exact add_le_add K1.cells_le K2.cells_le
  le_cells := by
    have h := add_le_add K1.le_cells K2.le_cells
    rw [mul_add, mul_add, add_mul]
    linarith

/-- The summands of a finite family, known. -/
theorem knownOf (hm : 0 < m) {k b : ℕ} [NeZero (k * m)] {ι : Type} (S : Finset ι) (v : ι → ZMod (k * m)) :
    Known m k b S.card (∑ j ∈ S, v j) (∑ j ∈ S, indexAt m k b (v j)) (∑ j ∈ S, (v j).val / m)
      (∑ j ∈ S, (v j).val % m) (∑ j ∈ S, 2 ^ b * ((v j).val % m) / m) where
  sum_eq := by
    simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => val_split (v j)
  index_eq := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nunatak.indexAt_split hm k b (v j)
  cells_le := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => cell_le b _
  le_cells := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ j ∈ S, 2 ^ b * ((v j).val % m) ≤ ∑ j ∈ S, (m * (2 ^ b * ((v j).val % m) / m) + 1 * (m - 1)) :=
          Finset.sum_le_sum fun j _ => le_cell hm b _
      _ = ∑ j ∈ S, m * (2 ^ b * ((v j).val % m) / m) + S.card * (m - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, one_mul]

variable (m) in
/-- The rounding of the known summands and a hidden piece `x`: `⌊(I + I(x) + s)/2^b⌋` modulo `k`. -/
def rndKn (k b s I : ℕ) (x : ZMod (k * m)) : ZMod k := (((I + indexAt m k b x + s) / 2 ^ b : ℕ) : ZMod k)
variable (m) in
/-- The remainder `V + x - m g` for that rounding `g`. -/
def remKn (k b s : ℕ) (V : ZMod (k * m)) (I : ℕ) (x : ZMod (k * m)) : ZMod (k * m) :=
  V + x - (m : ZMod (k * m)) * ((rndKn m k b s I x).val : ZMod (k * m))
variable (m) in
/-- The start `a₀ = e - m + Ξ - m p` of the window, for the sums `Ξ` of low parts and `T` of cells, where
`T + s = 2^b p + p₀` and `e = ⌈(2^b - p₀) m/2^b⌉` is the start of the cell at which the carry grows. -/
def startOf (b s low cells : ℕ) : ℤ :=
  ((((2 ^ b - (cells + s) % 2 ^ b) * m + 2 ^ b - 1) / 2 ^ b : ℕ) : ℤ) - m + low - m * ((cells + s) / 2 ^ b : ℕ)

/-- The start of the window lies within `-s m ≤ 2^b a₀ ≤ n (m - 1) - s m + 2^b - 1`. -/
theorem startOf_bounds (hm : 0 < m) {k b n s : ℕ} {V : ZMod (k * m)} {I t l c : ℕ} (K : Known m k b n V I t l c) :
    -((s : ℤ) * m) ≤ 2 ^ b * startOf m b s l c ∧
      2 ^ b * startOf m b s l c ≤ (n : ℤ) * (m - 1) - s * m + 2 ^ b - 1 := by
  have hP : 0 < 2 ^ b := by positivity
  have fT := Nat.div_add_mod (c + s) (2 ^ b)
  have fp0 : (c + s) % 2 ^ b < 2 ^ b := Nat.mod_lt _ hP
  have fe := Nat.div_mul_le_self ((2 ^ b - (c + s) % 2 ^ b) * m + 2 ^ b - 1) (2 ^ b)
  have fe' := Nat.lt_div_mul_add (a := (2 ^ b - (c + s) % 2 ^ b) * m + 2 ^ b - 1) hP
  have l1 := K.cells_le
  have l2 := K.le_cells
  unfold startOf
  rw [show (2 : ℤ) ^ b = ((2 ^ b : ℕ) : ℤ) by push_cast; rfl]
  generalize (c + s) / 2 ^ b = p at fT ⊢
  generalize (c + s) % 2 ^ b = p0 at fT fp0 fe fe' ⊢
  generalize ((2 ^ b - p0) * m + 2 ^ b - 1) / 2 ^ b = e at fe fe' ⊢
  generalize 2 ^ b = P at hP fT fp0 fe fe' l1 l2 ⊢
  have fe2 : (P - p0) * m ≤ e * P := by
    have : (P - p0) * m + P - 1 + 1 ≤ e * P + P := fe'
    have : (P - p0) * m + P - 1 + 1 = (P - p0) * m + P := by omega
    omega
  have fe3 : e * P ≤ (P - p0) * m + (P - 1) := by omega
  zify [fp0.le, hm, hP] at fe2 fe3 l1 l2 fT ⊢
  have fTm : (m : ℤ) * (P * p + p0) = m * (c + s) := by rw [fT]
  constructor <;> nlinarith

/-- The rounding is the sum of the top parts plus the carry of the cells. -/
theorem rndKn_split (hm : 0 < m) {k b n s : ℕ} {V : ZMod (k * m)} {I t l c : ℕ} (K : Known m k b n V I t l c)
    (x : ZMod (k * m)) :
    rndKn m k b s I x = ((t + x.val / m + (c + s + 2 ^ b * (x.val % m) / m) / 2 ^ b : ℕ) : ZMod k) := by
  unfold rndKn
  rw [Nunatak.indexAt_split hm, K.index_eq]
  congr 2
  rw [show 2 ^ b * t + c + (2 ^ b * (x.val / m) + 2 ^ b * (x.val % m) / m) + s =
      (c + s + 2 ^ b * (x.val % m) / m) + 2 ^ b * (t + x.val / m) by ring,
    Nat.add_mul_div_left _ _ (by positivity)]
  ring

/-- The remainder is the low parts less `m` times the carry. -/
theorem remKn_split (hm : 0 < m) {k b n s : ℕ} [NeZero (k * m)] {V : ZMod (k * m)} {I t l c : ℕ}
    (K : Known m k b n V I t l c) (hk : 0 < k) (x : ZMod (k * m)) :
    remKn m k b s V I x = ((((l + x.val % m : ℕ) : ℤ) - m * ((c + s + 2 ^ b * (x.val % m) / m) / 2 ^ b : ℕ) : ℤ) :
      ZMod (k * m)) := by
  have : NeZero k := ⟨hk.ne'⟩
  have hx := val_split x
  unfold remKn
  rw [rndKn_split hm K, ZMod.val_natCast, Nunatak.mul_natCast_mod, K.sum_eq]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Int.cast_add]
  linear_combination hx

/-- The carry is `p` or `p + 1`, and it is `p + 1` exactly when the hidden low part reaches `e`. -/
theorem carry_eq (hm : 0 < m) (b s T ξ : ℕ) (hs : 1 ≤ s) (hξ : ξ < m) :
    (T + s + 2 ^ b * ξ / m) / 2 ^ b = (T + s) / 2 ^ b +
      if ((2 ^ b - (T + s) % 2 ^ b) * m + 2 ^ b - 1) / 2 ^ b ≤ ξ then 1 else 0 := by
  have h := Nunatak.carry_cases (m := m) (2 ^ b) ξ (T + s - 1) 0 (by positivity) hm hξ
  rw [show T + s - 1 + 0 + 2 ^ b * ξ / m + 1 = T + s + 2 ^ b * ξ / m by omega,
    show T + s - 1 + 0 + 1 = T + s by omega] at h
  exact h

/-- The start `e` of the cell at which the carry grows is at most `m`. -/
theorem e_le (P p0 : ℕ) (hP : 0 < P) : ((P - p0) * m + P - 1) / P ≤ m := by
  have h1 : (P - p0) * m ≤ m * P := by rw [Nat.mul_comm m P]; exact Nat.mul_le_mul_right m (Nat.sub_le _ _)
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hP).2 ?_)
  rw [Nat.succ_mul]
  generalize (P - p0) * m = X at h1 ⊢
  omega

/-- Each remainder is the class of an integer in the window `[a₀, a₀ + m)`. -/
theorem window_kn (hm : 0 < m) {k b n s : ℕ} [NeZero (k * m)] {V : ZMod (k * m)} {I t l c : ℕ}
    (K : Known m k b n V I t l c) (hk : 0 < k) (hs : 1 ≤ s) (x : ZMod (k * m)) :
    ∃ N : ℤ, startOf m b s l c ≤ N ∧ N < startOf m b s l c + m ∧ remKn m k b s V I x = (N : ZMod (k * m)) := by
  have hξ : x.val % m < m := Nat.mod_lt _ hm
  have he := e_le (m := m) (2 ^ b) ((c + s) % 2 ^ b) (by positivity)
  refine ⟨_, ?_, ?_, remKn_split (s := s) hm K hk x⟩ <;>
  · rw [carry_eq hm b s c _ hs hξ]
    unfold startOf
    generalize x.val % m = ξ at hξ ⊢
    generalize (c + s) / 2 ^ b = p
    generalize ((2 ^ b - (c + s) % 2 ^ b) * m + 2 ^ b - 1) / 2 ^ b = e at he ⊢
    split_ifs with h <;> push_cast <;> nlinarith

/-- **Coverage from a summary of the known summands.** As the hidden piece runs over `ℤ/km`, the rounding and the
representative of the remainder in the window take each value of `ℤ/k × [a₀, a₀ + m)` exactly once. -/
theorem cover_kn (hm : 0 < m) {k b n s : ℕ} [NeZero (k * m)] {V : ZMod (k * m)} {I t l c : ℕ}
    (K : Known m k b n V I t l c) (hk : 0 < k) (hs : 1 ≤ s) :
    (∀ x, startOf m b s l c ≤ repAt m k (startOf m b s l c) (remKn m k b s V I x) ∧
      repAt m k (startOf m b s l c) (remKn m k b s V I x) < startOf m b s l c + m) ∧
    ∀ (g : ZMod k) (N : ℤ), startOf m b s l c ≤ N → N < startOf m b s l c + m →
      ∃! x, rndKn m k b s I x = g ∧ repAt m k (startOf m b s l c) (remKn m k b s V I x) = N := by
  have : NeZero k := ⟨hk.ne'⟩
  have hkm : (m : ℤ) ≤ ((k * m : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left m hk
  set a0 := startOf m b s l c
  have hw : ∀ x, a0 ≤ repAt m k a0 (remKn m k b s V I x) ∧ repAt m k a0 (remKn m k b s V I x) < a0 + m := by
    intro x
    obtain ⟨N, h1, h2, hN⟩ := window_kn hm K hk hs x
    rw [hN, Nunatak.repAt_intCast k a0 N h1 (by linarith)]
    exact ⟨h1, h2⟩
  refine ⟨hw, ?_⟩
  let F : ZMod (k * m) → ZMod k × ℤ := fun x => (rndKn m k b s I x, repAt m k a0 (remKn m k b s V I x))
  have hinj : Function.Injective F := by
    intro x x' h
    simp only [F, Prod.mk.injEq] at h
    have h2 := Nunatak.repAt_inj k a0 h.2
    unfold remKn at h2
    rw [h.1] at h2
    linear_combination h2
  have hsub : univ.image F ⊆ (univ : Finset (ZMod k)) ×ˢ Finset.Ico a0 (a0 + m) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    exact mem_product.2 ⟨mem_univ _, mem_Ico.2 (hw x)⟩
  have hcard : ((univ : Finset (ZMod k)) ×ˢ Finset.Ico a0 (a0 + m)).card ≤ (univ.image F).card := by
    rw [card_image_of_injective _ hinj, card_product, card_univ, card_univ, ZMod.card, ZMod.card, Int.card_Ico]
    simp
  have heq := eq_of_subset_of_card_le hsub hcard
  intro g N h1 h2
  have hmem : (g, N) ∈ univ.image F := heq ▸ mem_product.2 ⟨mem_univ _, mem_Ico.2 ⟨h1, h2⟩⟩
  obtain ⟨x, -, hx⟩ := mem_image.1 hmem
  simp only [F, Prod.mk.injEq] at hx
  refine ⟨x, hx, fun y hy => hinj ?_⟩
  simp only [F]
  rw [hy.1, hy.2, hx.1, hx.2]

end Known

/-! ## The two roundings of the signer -/

section Signer

/-- The sum over all parties, with piece `J` set to `x`, is `f x` plus the sum over the other parties. -/
theorem sum_update_split {α β : Type} [AddCommMonoid β] (X : Party → α) (J : Party) (x : α) (f : α → β) :
    ∑ j, f (update X J x j) = f x + ∑ j ∈ univ \ {J}, f (X j) := by
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ J), update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [update_of_ne (by simpa using hj)]

theorem sum_update_self {β : Type} [AddCommMonoid β] (X : Party → β) (J : Party) (x : β) :
    ∑ j, update X J x j = x + ∑ j ∈ univ \ {J}, X j := by
  simpa using sum_update_split X J x (fun y => y)

theorem card_others (J : Party) : (univ \ {J} : Finset Party).card = 3 := by
  fin_cases J <;> rfl

/-- The rounding of a nonce coefficient with piece `J` hidden, read from the other pieces. -/
theorem roundNonce_update (J : Party) (X : Party → ZMod (8 * q)) (x : ZMod (8 * q)) :
    roundNonce (update X J x) = rndKn q 8 17 1 (∑ j ∈ univ \ {J}, indexAt q 8 17 (X j)) x := by
  unfold roundNonce rndKn
  rw [sum_update_split X J x (index 8 17)]
  congr 2
  show index 8 17 x + ∑ j ∈ univ \ {J}, index 8 17 (X j) + 1 = ∑ j ∈ univ \ {J}, index 8 17 (X j) + index 8 17 x + 1
  ring

/-- The remainder of a nonce coefficient with piece `J` hidden. -/
theorem remNonce_update (J : Party) (X : Party → ZMod (8 * q)) (x : ZMod (8 * q)) :
    (∑ j, update X J x j) - (q : ZMod (8 * q)) * ((roundNonce (update X J x)).val : ZMod (8 * q)) =
      remKn q 8 17 1 (∑ j ∈ univ \ {J}, X j) (∑ j ∈ univ \ {J}, indexAt q 8 17 (X j)) x := by
  unfold remKn
  rw [roundNonce_update, sum_update_self]
  ring

/-- The rounding of a coefficient of `w` with piece `J` hidden, read from the shift and the other pieces. -/
theorem roundW_update (J : Party) (x0 : ZMod (16 * q)) (X : Party → ZMod (16 * q)) (x : ZMod (16 * q)) :
    roundW x0 (update X J x) =
      rndKn q 16 15 2 (indexAt q 16 15 x0 + ∑ j ∈ univ \ {J}, indexAt q 16 15 (X j)) x := by
  unfold roundW rndKn
  rw [sum_update_split X J x (index 16 15)]
  congr 2
  show index 16 15 x0 + (index 16 15 x + ∑ j ∈ univ \ {J}, index 16 15 (X j)) + 2 =
    index 16 15 x0 + ∑ j ∈ univ \ {J}, index 16 15 (X j) + index 16 15 x + 2
  ring

/-- The remainder of a coefficient of `w` with piece `J` hidden. -/
theorem remW_update (J : Party) (x0 : ZMod (16 * q)) (X : Party → ZMod (16 * q)) (x : ZMod (16 * q)) :
    x0 + (∑ j, update X J x j) - (q : ZMod (16 * q)) * ((roundW x0 (update X J x)).val : ZMod (16 * q)) =
      remKn q 16 15 2 (x0 + ∑ j ∈ univ \ {J}, X j) (indexAt q 16 15 x0 + ∑ j ∈ univ \ {J}, indexAt q 16 15 (X j)) x := by
  unfold remKn
  rw [roundW_update, sum_update_self]
  ring

/-- **Coverage for the nonce** (Lemma 1). -/
theorem coversNonce : CoversNonce := by
  intro J X
  dsimp only
  have K := knownOf (m := q) (k := 8) (b := 17) (by norm_num) (univ \ {J}) X
  have hb := startOf_bounds (s := 1) (by norm_num) K
  have hc := cover_kn (s := 1) (by norm_num) K (by norm_num) le_rfl
  rw [card_others] at hb
  generalize startOf q 17 1 (∑ j ∈ univ \ {J}, (X j).val % q) (∑ j ∈ univ \ {J}, 2 ^ 17 * ((X j).val % q) / q) = a0
    at hb hc
  norm_num at hb
  refine ⟨a0, ?a, ?b, fun x => ?c, fun g n h1 h2 => ?d⟩
  case c => rw [remNonce_update]; exact (hc.1 x).2
  case d =>
    obtain ⟨x, ⟨e1, e2⟩, hu⟩ := hc.2 g n h1 h2
    refine ⟨x, ⟨by rw [roundNonce_update]; exact e1, by rw [remNonce_update]; exact e2⟩, fun y hy => hu y ⟨?_, ?_⟩⟩
    · rw [← roundNonce_update]; exact hy.1
    · rw [← remNonce_update]; exact hy.2
  case a => omega
  case b => omega

/-- **Coverage for `w`** (Lemma 1). -/
theorem coversW : CoversW := by
  intro J x0 X
  dsimp only
  have K := (knownOne (m := q) (k := 16) (b := 15) (by norm_num) x0).add
    (knownOf (m := q) (k := 16) (b := 15) (by norm_num) (univ \ {J}) X)
  have hb := startOf_bounds (s := 2) (by norm_num) K
  have hc := cover_kn (s := 2) (by norm_num) K (by norm_num) (by norm_num)
  rw [card_others] at hb
  generalize startOf q 15 2 (x0.val % q + ∑ j ∈ univ \ {J}, (X j).val % q)
    (2 ^ 15 * (x0.val % q) / q + ∑ j ∈ univ \ {J}, 2 ^ 15 * ((X j).val % q) / q) = a0 at hb hc
  norm_num at hb
  refine ⟨a0, ?a, ?b, fun x => ?c, fun g n h1 h2 => ?d⟩
  case c => rw [remW_update]; exact (hc.1 x).2
  case d =>
    obtain ⟨x, ⟨e1, e2⟩, hu⟩ := hc.2 g n h1 h2
    refine ⟨x, ⟨by rw [roundW_update]; exact e1, by rw [remW_update]; exact e2⟩, fun y hy => hu y ⟨?_, ?_⟩⟩
    · rw [← roundW_update]; exact hy.1
    · rw [← remW_update]; exact hy.2
  case a => omega
  case b => omega

end Signer

/-! ## The hidden piece, fixed by the rounding and the sum modulo `q` -/

section Hidden

/-- Read modulo `m`, a representative is its class. -/
theorem cast_repAt {m k : ℕ} [NeZero (k * m)] (a : ℤ) (v : ZMod (k * m)) :
    ((repAt m k a v : ℤ) : ZMod m) = ((v.val : ℕ) : ZMod m) := by
  let φ := ZMod.castHom (Dvd.intro_left k rfl : m ∣ k * m) (ZMod m)
  have hv : ∀ w : ZMod (k * m), ((w.val : ℕ) : ZMod m) = φ w := fun w => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold repAt
  push_cast
  rw [hv, hv]
  simp only [map_sub, map_intCast]
  ring

/-- Read modulo `m`, a sum of pieces less a multiple of `m` is the sum of their values. -/
theorem cast_sum_sub {m k : ℕ} [NeZero (k * m)] {ι : Type} (S : Finset ι) (y : ι → ZMod (k * m)) (r : ℕ) :
    ((((∑ j ∈ S, y j) - (m : ZMod (k * m)) * (r : ZMod (k * m))).val : ℕ) : ZMod m) =
      ∑ j ∈ S, (((y j).val : ℕ) : ZMod m) := by
  let φ := ZMod.castHom (Dvd.intro_left k rfl : m ∣ k * m) (ZMod m)
  have hv : ∀ w : ZMod (k * m), ((w.val : ℕ) : ZMod m) = φ w := fun w => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hv]
  simp only [map_sub, map_mul, map_natCast, map_sum, ZMod.natCast_self, zero_mul, sub_zero]
  exact Finset.sum_congr rfl fun j _ => (hv (y j)).symm

theorem cast_repFrom8 (a : ℤ) (v : ZMod (8 * q)) : ((repFrom 8 a v : ℤ) : Fq) = ((v.val : ℕ) : Fq) :=
  cast_repAt (m := q) (k := 8) a v
theorem cast_repFrom16 (a : ℤ) (v : ZMod (16 * q)) : ((repFrom 16 a v : ℤ) : Fq) = ((v.val : ℕ) : Fq) :=
  cast_repAt (m := q) (k := 16) a v

/-- **The rounding and the sum modulo `q` fix the hidden piece of a nonce coefficient.** -/
theorem hidden_eq_nonce (J : Party) (X : Party → ZMod (8 * q)) {x y : ZMod (8 * q)}
    (hr : roundNonce (update X J x) = roundNonce (update X J y))
    (hs : ∑ j, ((update X J x j).val : Fq) = ∑ j, ((update X J y j).val : Fq)) : x = y := by
  obtain ⟨a0, -, -, hw, hu⟩ := coversNonce J X
  dsimp only at hw hu
  have c x : ((repFrom 8 a0 ((∑ j, update X J x j) - (q : ZMod (8 * q)) * ((roundNonce (update X J x)).val :
      ZMod (8 * q))) : ℤ) : Fq) = ∑ j, ((update X J x j).val : Fq) := by
    rw [cast_repFrom8, cast_sum_sub (m := q) (k := 8)]
  have lo x : a0 ≤ repFrom 8 a0 ((∑ j, update X J x j) - (q : ZMod (8 * q)) * ((roundNonce (update X J x)).val :
      ZMod (8 * q))) := by unfold repFrom; omega
  have hN := Nunatak.window_inj ⟨lo x, hw x⟩ ⟨lo y, hw y⟩ (by rw [c, c, hs])
  obtain ⟨z, -, hz⟩ := hu _ _ (lo x) (hw x)
  exact (hz x ⟨rfl, rfl⟩).trans (hz y ⟨hr.symm, hN.symm⟩).symm

/-- **The rounding and the sum modulo `q` fix the hidden piece of a coefficient of `w`.** -/
theorem hidden_eq_w (J : Party) (x0 : ZMod (16 * q)) (X : Party → ZMod (16 * q)) {x y : ZMod (16 * q)}
    (hr : roundW x0 (update X J x) = roundW x0 (update X J y))
    (hs : ∑ j, ((update X J x j).val : Fq) = ∑ j, ((update X J y j).val : Fq)) : x = y := by
  obtain ⟨a0, -, -, hw, hu⟩ := coversW J x0 X
  dsimp only at hw hu
  have c x : ((repFrom 16 a0 (x0 + (∑ j, update X J x j) - (q : ZMod (16 * q)) * ((roundW x0 (update X J x)).val :
      ZMod (16 * q))) : ℤ) : Fq) = ((x0.val : ℕ) : Fq) + ∑ j, ((update X J x j).val : Fq) := by
    rw [cast_repFrom16, show x0 + (∑ j, update X J x j) = ∑ o : Option Party, Option.elim o x0 (update X J x) by
      rw [Fintype.sum_option]; rfl, cast_sum_sub (m := q) (k := 16), Fintype.sum_option]
    rfl
  have lo x : a0 ≤ repFrom 16 a0 (x0 + (∑ j, update X J x j) - (q : ZMod (16 * q)) *
      ((roundW x0 (update X J x)).val : ZMod (16 * q))) := by unfold repFrom; omega
  have hN := Nunatak.window_inj ⟨lo x, hw x⟩ ⟨lo y, hw y⟩ (by rw [c, c, hs])
  obtain ⟨z, -, hz⟩ := hu _ _ (lo x) (hw x)
  exact (hz x ⟨rfl, rfl⟩).trans (hz y ⟨hr.symm, hN.symm⟩).symm

/-- A representative is congruent to its class. -/
theorem rep_dvd_sum {n : ℕ} [NeZero n] (a0 : ℤ) (y : Party → ZMod n) (Q r : ℕ) :
    (n : ℤ) ∣ ((∑ j, (y j).val : ℕ) : ℤ) - Q * r -
      (a0 + (((∑ j, y j) - (Q : ZMod n) * (r : ZMod n) - (a0 : ZMod n)).val : ℤ)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ZMod.natCast_zmod_val]
  ring

/-- **Coverage of a nonce coefficient, read backward**: each rounding and each value of the window come from a hidden
piece, whose pieces sum to `q g + N` modulo `8q`. -/
theorem cover_back_nonce (J : Party) (X : Party → ZMod (8 * q)) :
    ∃ a0 : ℤ, -63 ≤ a0 ∧ a0 ≤ 128 ∧ ∀ (g : ZMod 8) (N : ℤ), a0 ≤ N → N < a0 + q →
      ∃ x, roundNonce (update X J x) = g ∧
        ((8 * q : ℕ) : ℤ) ∣ ((∑ j, (update X J x j).val : ℕ) : ℤ) - q * g.val - N := by
  obtain ⟨a0, l, u, -, hu⟩ := coversNonce J X
  dsimp only at hu
  refine ⟨a0, l, u, fun g N h1 h2 => ?_⟩
  obtain ⟨x, ⟨hx, hN⟩, -⟩ := hu g N h1 h2
  refine ⟨x, hx, ?_⟩
  have := rep_dvd_sum a0 (update X J x) q (roundNonce (update X J x)).val
  rw [hx] at this hN
  unfold repFrom at hN
  rwa [hN] at this

end Hidden
end Stateless
