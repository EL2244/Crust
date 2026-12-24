import NistP.Field.Fma
import NistP.Field.Carry

/-!
# A whole multiplication modulo `2^N - 1` in double precision

A model of the kernel in which every sum and fused product is rounded, and the theorem that no
rounding loses anything and that limbs of one unit ("tight") come out. The operands, and a doubled
operand where a term wraps, are integers taken as exact doubles (they are below `2^53` in all uses).
The model here takes the products of a column in the schoolbook form; `NistP.Field.FmaSym` has the symmetric form with the same end.
-/
namespace NistP.Limbs
open Finset

/-- The limb below limb `k`, cyclically. -/
def prevLimb (L k : ℕ) : ℕ := if k = 0 then L - 1 else k - 1

section Model
variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Pow α ℕ] [IntCast α] [OfNat α 0] [OfNat α 2]
  (rnd : α → α) (ri : α → ℤ) (N L : ℕ) (K : α) (a b e : ℕ → ℤ)

variable (α) in
/-- The products of column `k`, with their wrap factors. -/
def dblTerms (k : ℕ) : List α := (List.range L).map fun i =>
  ((mixWrap N L i ((k + L - i) % L) * (a i * b ((k + L - i) % L)) : ℤ) : α)

/-- High and low part of column `k`. -/
def dblCol (k : ℕ) : α × α := fmaChain rnd K 0 (dblTerms α N L a b k)

/-- The low part of column `k`, the high part of the column below, and an addend. -/
def dblSum (col : ℕ → α × α) (k : ℕ) : α :=
  let j := prevLimb L k
  rnd (rnd ((col k).2 + rnd ((col j).1 - K) / 2 ^ mixWidth N L j) + e k)

/-- What is left of `c` below a nearest multiple of `2^w` (one reduction instruction). -/
def dblLow (w : ℕ) (c : α) : α := rnd (c - ri (c / 2 ^ w) * 2 ^ w)

/-- Limb `k` of the columns' value plus `e`, after one parallel carry. -/
def dblTail (col : ℕ → α × α) (k : ℕ) : α :=
  let j := prevLimb L k
  let c := dblSum rnd N L K e col
  rnd (dblLow rnd ri (mixWidth N L k) (c k)
    + rnd (c j - dblLow rnd ri (mixWidth N L j) (c j)) / 2 ^ mixWidth N L j)

/-- Limb `k` of `a b + e`. -/
def dblMul (k : ℕ) : α := dblTail rnd ri N L K e (dblCol rnd N L K a b) k
end Model

/-- The numeric side conditions: `S k` bounds the sum of the sizes of column `k`'s products, `E k`
the addend; the high parts are multiples of `2^g` between `2^(52+g)` and `2^(53+G)`. -/
def DblFits (N L g G : ℕ) (κ : ℤ) (S E : ℕ → ℤ) : Prop :=
  0 < L ∧ g ≤ G ∧ 1 ≤ G ∧ g ≤ 52 ∧ ∀ k < L,
    1 ≤ mixWidth N L k ∧ mixWidth N L k ≤ g ∧
    2 ^ (52 + g) + S k + L * 2 ^ (G - 1) ≤ κ * 2 ^ g ∧
    κ * 2 ^ g + S k + L * 2 ^ (G - 1) ≤ 2 ^ (53 + G) ∧
    S k + L * 2 ^ (G - 1) ≤ 2 ^ (53 + g) ∧ 0 ≤ E k ∧
    (L * 2 ^ (G - 1) + E k) * 2 ^ mixWidth N L (prevLimb L k) + S (prevLimb L k) + L * 2 ^ (G - 1)
      ≤ 2 ^ (53 + mixWidth N L (prevLimb L k))

instance (N L g G : ℕ) (κ : ℤ) (S E : ℕ → ℤ) : Decidable (DblFits N L g G κ S E) := by
  unfold DblFits; infer_instance

theorem prevLimb_lt {L k : ℕ} (hk : k < L) : prevLimb L k < L := by unfold prevLimb; split <;> omega

theorem list_sum_range (L : ℕ) (f : ℕ → ℚ) : ((List.range L).map f).sum = ∑ i ∈ range L, f i := rfl

section Proof
variable {rnd : ℚ → ℚ} {ri : ℚ → ℤ} {N L g G : ℕ} {κ : ℤ} {S E a b e : ℕ → ℤ}

theorem dblCol_spec (hr : Nearest rnd) (hf : DblFits N L g G κ S E)
    (hS : ∀ k < L, ∑ i ∈ range L,
      |mixWrap N L i ((k + L - i) % L) * (a i * b ((k + L - i) % L))| ≤ S k) {k : ℕ} (hk : k < L) :
    ∃ h l : ℤ, dblCol rnd N L (κ * 2 ^ g) a b k = ((κ : ℚ) * 2 ^ g + h * 2 ^ mixWidth N L k, (l : ℚ)) ∧
      Grid g (h * 2 ^ mixWidth N L k) ∧
      h * 2 ^ mixWidth N L k + l = mixMul N L a b k ∧ |l| ≤ L * 2 ^ (G - 1) ∧
      |h| * 2 ^ mixWidth N L k ≤ S k + L * 2 ^ (G - 1) := by
  obtain ⟨hL, gG, G1, g52, H⟩ := hf
  obtain ⟨w1, wg, c1, c2, c3, e0, c4⟩ := H k hk
  set ε : ℤ := 2 ^ (G - 1) with hε
  have ε0 : (0 : ℚ) < ε := by positivity
  have hε' : (2 : ℚ) ^ (G : ℤ) / 2 = ε := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' G1
    simp [hε, zpow_add_one₀]
  have len : (dblTerms ℚ N L a b k).length = L := by simp [dblTerms]
  have sm : (dblTerms ℚ N L a b k).sum = mixMul N L a b k := by
    rw [dblTerms, list_sum_range, mixMul, sumTo_eq]; push_cast; rfl
  have sa : ((dblTerms ℚ N L a b k).map (|·|)).sum ≤ S k := by
    rw [dblTerms, List.map_map, list_sum_range]
    simp only [Function.comp_def]; exact_mod_cast hS k hk
  have L1 : (1 : ℚ) ≤ L := by exact_mod_cast hL
  have Lε : (ε : ℚ) ≤ L * ε := by nlinarith
  have c1' : (2 : ℚ) ^ 52 * 2 ^ g + S k + L * ε ≤ κ * 2 ^ g := by rw [← pow_add]; exact_mod_cast c1
  have c2' : (κ : ℚ) * 2 ^ g + S k + L * ε ≤ 2 ^ 53 * 2 ^ G := by rw [← pow_add]; exact_mod_cast c2
  have c3' : (S k : ℚ) + L * ε ≤ 2 ^ 53 * 2 ^ g := by rw [← pow_add]; exact_mod_cast c3
  have room : (L : ℚ) * ε ≤ 2 ^ 53 := by
    obtain ⟨-, -, -, -, -, -, -⟩ := H k hk
    have s0 : 0 ≤ S (prevLimb L k) := (sum_nonneg fun _ _ => abs_nonneg _).trans (hS _ (prevLimb_lt hk))
    have : (L * ε + E k) * 2 ^ mixWidth N L (prevLimb L k) ≤ 2 ^ 53 * 2 ^ mixWidth N L (prevLimb L k) := by
      rw [← pow_add]; have : 0 ≤ L * ε := by positivity
      linarith
    have := le_of_mul_le_mul_right this (by positivity)
    have : L * ε ≤ 2 ^ 53 := by linarith
    exact_mod_cast this
  obtain ⟨t1, t2, ⟨l, t3⟩, t4⟩ := fmaChain_spec hr.faithful (f := 0) (g := g) (by omega)
    (T := 2 ^ 53 * 2 ^ (G : ℤ)) (ε := ε) (fun x hx => hε' ▸ hr.err hx) (dblTerms ℚ N L a b k)
    (H := κ * 2 ^ g) (L := 0) ⟨κ, by simp⟩ (Grid.zero 0)
    (fun P h => ⟨by obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact Grid.int _, by
      have h1 : |P| ≤ ((dblTerms ℚ N L a b k).map (|·|)).sum :=
        List.single_le_sum (by simp) _ (List.mem_map_of_mem h)
      rw [zpow_natCast]; linarith⟩)
    (fun n hn => by
      obtain ⟨p, q⟩ := abs_le.1 (abs_sum_take_le (dblTerms ℚ N L a b k) (n + 1))
      have : (n : ℚ) * ε ≤ L * ε :=
        mul_le_mul_of_nonneg_right (by rw [len] at hn; exact_mod_cast hn.le) ε0.le
      simp only [zpow_natCast]
      constructor <;> linarith)
    (by simpa [len] using room)
  have gh : Grid g ((dblCol rnd N L (κ * 2 ^ g) a b k).1 - κ * 2 ^ g) := t2.sub ⟨κ, by simp⟩
  obtain ⟨h, t5⟩ := gh.mono (f := mixWidth N L k) (by exact_mod_cast wg)
  rw [zpow_natCast] at t5
  simp only [zpow_zero, mul_one, sub_zero, add_zero, len] at t1 t3 t4
  change (dblCol rnd N L (κ * 2 ^ g) a b k).1 + (dblCol rnd N L (κ * 2 ^ g) a b k).2 = _ at t1
  change (dblCol rnd N L (κ * 2 ^ g) a b k).2 = _ at t3
  change |(dblCol rnd N L (κ * 2 ^ g) a b k).2| ≤ _ at t4
  have v : (h : ℚ) * 2 ^ mixWidth N L k + l = mixMul N L a b k := by linarith
  have sb : |(mixMul N L a b k : ℚ)| ≤ S k := by
    have := abs_sum_take_le (dblTerms ℚ N L a b k) L
    rw [List.take_of_length_le len.le, sm] at this; linarith
  rw [t3] at t4
  refine ⟨h, l, Prod.ext (by simp only; linarith) t3, t5 ▸ gh, by exact_mod_cast v,
    by exact_mod_cast t4, ?_⟩
  have : |(h : ℚ)| * 2 ^ mixWidth N L k ≤ S k + L * ε := by
    rw [← abs_of_pos (show (0 : ℚ) < 2 ^ mixWidth N L k by positivity), ← abs_mul]
    obtain ⟨_, _⟩ := abs_le.1 sb; obtain ⟨_, _⟩ := abs_le.1 t4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact_mod_cast this

theorem Faithful.exact_int (hr : Faithful rnd) {x : ℤ} (h : |x| ≤ 2 ^ 53) : rnd x = x :=
  hr.exact ⟨x, 0, h, by simp⟩

theorem move_eq (L : ℕ) (x h : ℕ → ℤ) (w : ℕ → ℕ) (i : ℕ) :
    (x i - h i * 2 ^ w i + if i = 0 then 1 * h (L - 1) else h (i - 1))
      = x i - h i * 2 ^ w i + h (prevLimb L i) := by
  unfold prevLimb; split <;> simp

theorem mix_move (hL : 0 < L) (x h : ℕ → ℤ) :
    mixVal N L (fun i => x i - h i * 2 ^ mixWidth N L i + h (prevLimb L i))
      ≡ mixVal N L x [ZMOD 2 ^ N - 1] := by
  have hp : mixPos N L L = N := by
    unfold mixPos
    rw [add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (by omega), zero_add]
  have := modEq_move (mixLayout (N := N) hL) hL (c := 1) (m := 2 ^ N - 1)
    (by rw [hp]; exact (Int.modEq_iff_dvd.2 (dvd_refl _)).symm) x h
  simpa only [move_eq, mixVal] using this

/-- What the end of the kernel needs: every column is `K` plus a multiple `h` of the limb's unit, and
an integer `l`; the sums stay within 53 bits. -/
structure Columns (N L : ℕ) (K : ℚ) (col : ℕ → ℚ × ℚ) (v E h l : ℕ → ℤ) : Prop where
  pos : 0 < L
  width : ∀ k < L, 1 ≤ mixWidth N L k ∧ mixWidth N L k ≤ 52
  eq : ∀ k < L, col k = (K + h k * 2 ^ mixWidth N L k, (l k : ℚ))
  val : ∀ k < L, h k * 2 ^ mixWidth N L k + l k = v k
  room : ∀ k < L, |l k| + |h (prevLimb L k)| + E k ≤ 2 ^ 53

/-- All that the end of the kernel asks of the rounding: integers of 53 bits times `2^0` to `2^52` are kept. -/
def KeepsInt (rnd : ℚ → ℚ) : Prop := ∀ (m : ℤ) (s : ℕ), |m| ≤ 2 ^ 53 → s ≤ 52 → rnd (m * 2 ^ s) = m * 2 ^ s

theorem Faithful.keepsInt (hr : Faithful rnd) : KeepsInt rnd := fun m s h _ => hr.exact ⟨m, s, h, by simp⟩

theorem KeepsInt.int (hr : KeepsInt rnd) {x : ℤ} (h : |x| ≤ 2 ^ 53) : rnd x = x := by
  simpa using hr x 0 h (by norm_num)

theorem dblSum_spec (hr : KeepsInt rnd) {K : ℚ} {col : ℕ → ℚ × ℚ} {v h l : ℕ → ℤ}
    (H : Columns N L K col v E h l) (hE : ∀ k < L, |e k| ≤ E k) :
    let c := fun k => l k + h (prevLimb L k) + e k
    (∀ k < L, dblSum rnd N L K e col k = c k ∧ |c k| ≤ 2 ^ 53) ∧
      mixVal N L c ≡ mixVal N L v + mixVal N L e [ZMOD 2 ^ N - 1] := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hj := prevLimb_lt hk
    have bb := H.room k hk
    have he := hE k hk
    unfold dblSum
    simp only [H.eq k hk, H.eq _ hj, add_sub_cancel_left]
    have wj := (H.width _ hj).2
    generalize prevLimb L k = j at *
    have e0 := abs_nonneg (e k)
    have x1 : rnd (h j * 2 ^ mixWidth N L j) = h j * 2 ^ mixWidth N L j :=
      hr _ _ (by have := abs_nonneg (l k); linarith) wj
    have b1 := abs_add_le (l k) (h j)
    have b2 : |l k + h j + e k| ≤ 2 ^ 53 := (abs_add_le _ _).trans (by linarith)
    rw [x1, mul_div_cancel_right₀ _ (by positivity), ← Int.cast_add,
      hr.int (by linarith), ← Int.cast_add, hr.int b2]
    exact ⟨rfl, b2⟩
  · have e1 : mixVal N L (fun k => l k + h (prevLimb L k) + e k) = mixVal N L (fun i =>
        v i - h i * 2 ^ mixWidth N L i + h (prevLimb L i)) + mixVal N L e := by
      unfold mixVal
      rw [← valAt_add]
      exact valAt_congr fun i hi => by have := H.val i hi; linarith
    rw [e1]
    exact (mix_move H.pos _ _).add_right _

theorem tail_key (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2) {w : ℕ} (hw : 1 ≤ w ∧ w ≤ 52) {c : ℤ} (hc : |c| ≤ 2 ^ 53) :
    2 * |c - ri (c / 2 ^ w) * 2 ^ w| ≤ 2 ^ w ∧ 2 * |ri (c / 2 ^ w)| ≤ 2 ^ (54 - w) + 1 ∧ (2 : ℤ) ^ w ≤ 2 ^ 52 ∧
      (2 : ℤ) ^ (54 - w) ≤ 2 ^ 53 := by
  obtain ⟨w1, wg⟩ := hw
  have hy := hri (c / 2 ^ w)
  have hb : |(c : ℚ)| ≤ 2 ^ 53 := by exact_mod_cast hc
  generalize ri (c / 2 ^ w) = z at *
  have wp : (0 : ℚ) < 2 ^ w := by positivity
  refine ⟨?_, ?_, pow_le_pow_right₀ (by norm_num) (by omega),
    pow_le_pow_right₀ (by norm_num) (by omega)⟩
  · have : (2 : ℚ) * |(c : ℚ) - z * 2 ^ w| ≤ 2 ^ w := by
      have : (c : ℚ) - z * 2 ^ w = -((z - c / 2 ^ w) * 2 ^ w) := by field_simp; ring
      rw [this, abs_neg, abs_mul, abs_of_pos wp]; nlinarith
    exact_mod_cast this
  · have : (2 : ℚ) * |(z : ℚ)| ≤ 2 ^ (54 - w) + 1 := by
      have h1 : |(c : ℚ) / 2 ^ w| * 2 ≤ 2 ^ (54 - w) := by
        rw [abs_div, abs_of_pos wp, div_mul_eq_mul_div, div_le_iff₀ wp, ← pow_add,
          show 54 - w + w = 54 by omega]
        linarith
      have := abs_sub_abs_le_abs_sub (z : ℚ) (c / 2 ^ w); linarith
    exact_mod_cast this

/-- The end of the kernel is exact and gives centred limbs. -/
theorem dblTail_eq (hr : KeepsInt rnd) (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2) {K : ℚ}
    {col : ℕ → ℚ × ℚ} {v h l : ℕ → ℤ} (H : Columns N L K col v E h l) (hE : ∀ k < L, |e k| ≤ E k) :
    let c := fun k => l k + h (prevLimb L k) + e k
    let q : ℕ → ℤ := fun k => ri (c k / 2 ^ mixWidth N L k)
    let r := fun i => c i - q i * 2 ^ mixWidth N L i + q (prevLimb L i)
    (∀ k < L, dblTail rnd ri N L K e col k = r k ∧
        2 * |r k| ≤ 2 ^ mixWidth N L k + 2 ^ (54 - mixWidth N L (prevLimb L k)) + 1) ∧
      mixVal N L r ≡ mixVal N L v + mixVal N L e [ZMOD 2 ^ N - 1] := by
  intro c q r
  obtain ⟨hc, hv⟩ : (∀ k < L, dblSum rnd N L K e col k = c k ∧ |c k| ≤ 2 ^ 53) ∧
      mixVal N L c ≡ mixVal N L v + mixVal N L e [ZMOD 2 ^ N - 1] := dblSum_spec hr H hE
  clear_value c
  have key : ∀ k < L, 2 * |c k - q k * 2 ^ mixWidth N L k| ≤ 2 ^ mixWidth N L k ∧
      2 * |q k| ≤ 2 ^ (54 - mixWidth N L k) + 1 ∧ (2 : ℤ) ^ mixWidth N L k ≤ 2 ^ 52 ∧
      (2 : ℤ) ^ (54 - mixWidth N L k) ≤ 2 ^ 53 := fun k hk => tail_key hri (H.width k hk) (hc k hk).2
  have low : ∀ k < L, dblLow rnd ri (mixWidth N L k) (c k)
      = ((c k - q k * 2 ^ mixWidth N L k : ℤ) : ℚ) := fun k hk => by
    obtain ⟨k1, -, k3, -⟩ := key k hk
    rw [← hr.int (x := c k - q k * 2 ^ mixWidth N L k) (by linarith)]
    unfold dblLow; push_cast; rfl
  refine ⟨fun k hk => ?_, (mix_move H.pos _ _).trans hv⟩
  have hj := prevLimb_lt hk
  obtain ⟨k1, -, k3, -⟩ := key k hk
  obtain ⟨-, j2, -, j4⟩ := key _ hj
  have bd := abs_add_le (c k - q k * 2 ^ mixWidth N L k) (q (prevLimb L k))
  refine ⟨?_, by simp only [r]; linarith⟩
  have wj := (H.width _ hj).2
  unfold dblTail
  simp only [(hc k hk).1, (hc _ hj).1, low k hk, low _ hj, r]
  generalize prevLimb L k = j at *
  have x1 : rnd (c j - ((c j - q j * 2 ^ mixWidth N L j : ℤ) : ℚ)) = q j * 2 ^ mixWidth N L j := by
    push_cast
    rw [sub_sub_cancel]
    exact hr _ _ (by omega) wj
  rw [x1, mul_div_cancel_right₀ _ (by positivity), ← Int.cast_add, hr.int (by linarith)]

theorem dblTail_spec (hr : Nearest rnd) (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2) {K : ℚ}
    {col : ℕ → ℚ × ℚ} {v h l : ℕ → ℤ} (H : Columns N L K col v E h l) (hE : ∀ k < L, |e k| ≤ E k) :
    ∃ r : ℕ → ℤ, (∀ k < L, dblTail rnd ri N L K e col k = r k ∧
        2 * |r k| ≤ 2 ^ mixWidth N L k + 2 ^ (54 - mixWidth N L (prevLimb L k)) + 1) ∧
      mixVal N L r ≡ mixVal N L v + mixVal N L e [ZMOD 2 ^ N - 1] :=
  ⟨_, dblTail_eq hr.faithful.keepsInt hri H hE⟩

theorem dblCol_columns (hr : Nearest rnd) (hf : DblFits N L g G κ S E)
    (hS : ∀ k < L, ∑ i ∈ range L,
      |mixWrap N L i ((k + L - i) % L) * (a i * b ((k + L - i) % L))| ≤ S k) :
    ∃ h l, Columns N L (κ * 2 ^ g) (dblCol rnd N L (κ * 2 ^ g) a b) (mixMul N L a b) E h l := by
  choose! h l H using fun k (hk : k < L) => dblCol_spec hr hf hS hk
  exact ⟨h, l, hf.1, fun k hk => by have := hf.2.2.2.2 k hk; have := hf.2.2.2.1; omega, fun k hk => (H k hk).1,
      fun k hk => (H k hk).2.2.1, fun k hk => by
        have p4 := (H k hk).2.2.2.1
        have q5 := (H _ (prevLimb_lt hk)).2.2.2.2
        have c4 := (hf.2.2.2.2 k hk).2.2.2.2.2.2
        have : L * 2 ^ (G - 1) + E k + |h (prevLimb L k)| ≤ 2 ^ 53 := by
          apply le_of_mul_le_mul_right _ (show (0 : ℤ) < 2 ^ mixWidth N L (prevLimb L k) by positivity)
          rw [← pow_add]; linarith
        linarith⟩

/-- STATUS: the product kernel in doubles, for any `N` and `L`: in round to nearest (ties in any way),
if the numeric side conditions `DblFits` hold for the sizes of the operands, every limb of the
result is an integer `r k` with `2 |r k| ≤ 2^(w k) + 2^(54 - w (k-1)) + 1`, and the limbs stand for
`a b + e` modulo `2^N - 1`. The limbs of the factors are taken as exact; only their products are bounded. -/
theorem dblMul_spec (hr : Nearest rnd) (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2)
    (hf : DblFits N L g G κ S E)
    (hS : ∀ k < L, ∑ i ∈ range L,
      |mixWrap N L i ((k + L - i) % L) * (a i * b ((k + L - i) % L))| ≤ S k)
    (hE : ∀ k < L, |e k| ≤ E k) :
    ∃ r : ℕ → ℤ, (∀ k < L, dblMul rnd ri N L (κ * 2 ^ g) a b e k = r k ∧
        2 * |r k| ≤ 2 ^ mixWidth N L k + 2 ^ (54 - mixWidth N L (prevLimb L k)) + 1) ∧
      mixVal N L r ≡ mixVal N L a * mixVal N L b + mixVal N L e [ZMOD 2 ^ N - 1] := by
  obtain ⟨h, l, C⟩ := dblCol_columns hr hf hS
  obtain ⟨r, h1, h2⟩ := dblTail_spec hr hri C hE
  exact ⟨r, h1, h2.trans ((mixVal_mixMul a b).add_right _)⟩

end Proof

/-! ## P-521 in eleven limbs of 47 and 48 bits -/

/-- A tight limb has size at most `2^(w-1) + 2^6`. -/
def tight11 (k : ℕ) : ℤ := 2 ^ (mixWidth 521 11 k - 1) + 2 ^ 6

theorem column_le {N L : ℕ} {a b T : ℕ → ℤ} {m : ℤ} (hL : 0 < L)
    (h : ∀ i < L, ∀ j < L, |a i * b j| ≤ m * (T i * T j)) (k : ℕ) :
    ∑ i ∈ range L, |mixWrap N L i ((k + L - i) % L) * (a i * b ((k + L - i) % L))|
      ≤ m * mixMul N L T T k := by
  rw [mixMul, sumTo_eq, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have := h i (mem_range.1 hi) _ (Nat.mod_lt (k + L - i) hL)
  rw [abs_mul]; unfold mixWrap
  split_ifs <;> norm_num at this ⊢ <;> linarith

/-- STATUS: closed bounds for P-521 in eleven doubles. If the products `|a i b j|` are at most `m` times
those of tight limbs and the addend has at most six units, the result `a b + e` is exact modulo `p` and
tight: for `m = 3` with the chains started at `24 · 2^96 = 1.5 · 2^100`, for `m = 4` at `26 · 2^96`, for
`m = 5` at `28 · 2^96`. The limbs of the factors are taken as exact; only their products are bounded. (In the proof the high parts stay in one binade in the first case and may use
two in the others.) -/
theorem dblMul521 {rnd : ℚ → ℚ} {ri : ℚ → ℤ} (hr : Nearest rnd) (hri : ∀ y, |(ri y : ℚ) - y| ≤ 1 / 2)
    {m κ : ℤ} (hm : (m = 3 ∧ κ = 24 * 2 ^ 48) ∨ (m = 4 ∧ κ = 26 * 2 ^ 48) ∨ (m = 5 ∧ κ = 28 * 2 ^ 48))
    {a b e : ℕ → ℤ}
    (hab : ∀ i < 11, ∀ j < 11, |a i * b j| ≤ m * (tight11 i * tight11 j))
    (he : ∀ k < 11, |e k| ≤ 6 * (2 ^ 47 + 2 ^ 6)) :
    ∃ r : ℕ → ℤ, (∀ k < 11, dblMul rnd ri 521 11 (κ * 2 ^ 48) a b e k = r k ∧ |r k| ≤ tight11 k) ∧
      mixVal 521 11 r ≡ mixVal 521 11 a * mixVal 521 11 b + mixVal 521 11 e [ZMOD 2 ^ 521 - 1] := by
  have ⟨G, hf⟩ : ∃ G, DblFits 521 11 48 G κ (fun k => m * mixMul 521 11 tight11 tight11 k)
      fun _ => 6 * (2 ^ 47 + 2 ^ 6) := by
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨48, by decide +kernel⟩
    · exact ⟨49, by decide +kernel⟩
    · exact ⟨49, by decide +kernel⟩
  obtain ⟨r, h1, h2⟩ := dblMul_spec hr hri hf (fun k _ => column_le (by norm_num) hab k) he
  refine ⟨r, fun k hk => ⟨(h1 k hk).1, ?_⟩, h2⟩
  have : ∀ k < 11, (2 : ℤ) ^ mixWidth 521 11 k + 2 ^ (54 - mixWidth 521 11 (prevLimb 11 k))
      ≤ 2 * tight11 k := by decide +kernel
  have := this k hk
  have := (h1 k hk).2
  omega

/-- With the start `1.5 · 2^100` four units do not meet the side conditions, nor five with `26 · 2^96`. -/
example : ¬ DblFits 521 11 48 48 (24 * 2 ^ 48) (fun k => 4 * mixMul 521 11 tight11 tight11 k)
    (fun _ => 0) ∧ ¬ DblFits 521 11 48 49 (26 * 2 ^ 48)
    (fun k => 5 * mixMul 521 11 tight11 tight11 k) (fun _ => 0) := by decide +kernel

/-- The model runs: the largest operands for `m = 4`, with the executable rounding. -/
example : let r := fun k => (dblMul rne roundEven 521 11 (26 * 2 ^ 96) (fun i => 2 * tight11 i)
      (fun i => -2 * tight11 i) (fun _ => 0) k).num
    (mixVal 521 11 r + 4 * mixVal 521 11 tight11 ^ 2) % (2 ^ 521 - 1) = 0 := by decide +kernel

end NistP.Limbs
