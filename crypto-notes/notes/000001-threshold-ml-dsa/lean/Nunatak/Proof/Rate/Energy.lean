import Nunatak.Proof.Rate.Link
import Nunatak.Proof.Rate.Gap
import Nunatak.Proof.Rate.Ideal
import Gyre.Online.Proof.RateCount
import Common.Regularity.Proof.FineEnv
import Common.LowBits.Proof.SignsSharp
/-! # The rate with no cut on `c t₀`

Given the windows, the coefficients of `w` fall in the ends that may take a hint independently. The share of draws with at most
55 of them falls at most linearly with the sum of the odds, and this sum is at most a linear function of the sum of the squares
of the coefficients of `c t₀`. So the bound holds for every whole challenge, and a mean over keys passes through it. -/
noncomputable section
namespace Nunatak.Protocol.RateProof
open Classical Function Common Common.Regularity
open Finset hiding image
open scoped BigOperators

/-- The share of draws with at most 55 hints that the sum of squares `E` leaves at least. -/
def fewHints (E : ℝ) : ℝ := 1.531 - 0.0221 * (30.38 + 5.21e-11 * E)

theorem odds_le {n h d : ℝ} (sum : n + h = 523301) (h0 : 0 ≤ h) (few : d ≤ 200704) (hd : h ≤ d) :
    h / n ≤ 20700 / 2 / 523301 + d ^ 2 * (1 / (2 * 20700 * 523301) + 1 / (523301 * 322597)) := by
  have n0 : 322597 ≤ n := by linarith
  have sq : h ^ 2 ≤ d ^ 2 := by gcongr
  have e : h / n = h / 523301 + h ^ 2 / (523301 * n) := by
    rw [show (523301 : ℝ) = n + h from sum.symm]
    field_simp
  have a : h ^ 2 / (523301 * n) ≤ d ^ 2 / (523301 * 322597) := by gcongr
  have b : h ≤ 20700 / 2 + h ^ 2 / (2 * 20700) := by nlinarith [sq_nonneg (h - 20700)]
  rw [e]
  linarith

section Product
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Draws in the windows with at most 55 coordinates in their ends. -/
theorem count_few (card : Fintype.card ι ≤ 1536) {W Z : ι → Finset Fq} (hW : ∀ k, #(W k) = 523301) {m : ι → ℕ}
    (hZ : ∀ k, #(Z k) ≤ m k) (hm : ∀ k, m k ≤ 200704) (S : Finset (ι → Fq))
    (hS : ∀ w, (∀ k, w k ∈ W k) → #{k | w k ∈ Z k} ≤ 55 → w ∈ S) :
    fewHints (∑ k, (m k : ℝ) ^ 2) * 523301 ^ Fintype.card ι ≤ #S := by
  rcases le_total (fewHints (∑ k, (m k : ℝ) ^ 2)) 0 with pos | pos
  · exact (mul_nonpos_of_nonpos_of_nonneg pos (by positivity)).trans (Nat.cast_nonneg _)
  set T : ι → Bool → Finset Fq := fun k b => if b then W k ∩ Z k else W k \ Z k with hT
  have t1 (k) : T k true = W k ∩ Z k := if_pos rfl
  have t0 (k) : T k false = W k \ Z k := if_neg Bool.false_ne_true
  have sum (k) : (#(T k false) : ℝ) + #(T k true) = 523301 := by
    rw [t0, t1]
    exact_mod_cast (card_sdiff_add_card_inter (W k) (Z k)).trans (hW k)
  have near (k) : (#(T k true) : ℝ) ≤ m k := by
    rw [t1]
    exact_mod_cast (card_le_card inter_subset_right).trans (hZ k)
  have few (k) : (m k : ℝ) ≤ 200704 := by exact_mod_cast hm k
  have s0 : (0 : ℝ) ≤ ∑ k, (m k : ℝ) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have key := LowBits.Sharp.few_hints (n := fun k => (#(T k false) : ℝ)) (h := fun k => (#(T k true) : ℝ))
    (O := 30.38 + 5.21e-11 * ∑ k, (m k : ℝ) ^ 2)
    (fun k => by linarith [sum k, few k, near k]) (fun k => Nat.cast_nonneg _) (by linarith) (by
      refine (sum_le_sum fun k _ => odds_le (sum k) (Nat.cast_nonneg _) (few k) (near k)).trans ?_
      rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
      have c : (Fintype.card ι : ℝ) ≤ 1536 := by exact_mod_cast card
      linarith) pos
  simp only [sum, prod_const, card_univ] at key
  have pick (k) (b : Bool) : (if b = true then (#(T k true) : ℝ) else #(T k false)) = #(T k b) := by cases b <;> rfl
  simp only [LowBits.Poisson.weigh, pick] at key
  refine key.trans (LowBits.le_count T (fun b => #{k | b k} ≤ 55) (fun k => ?_) fun w b hb hw => ?_)
  · rw [t0, t1]
    exact disjoint_left.2 fun s h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
  · have at' (k) : w k ∈ W k ∧ (w k ∈ Z k → b k = true) := by
      have := hw k
      cases e : b k
      · rw [e, t0, mem_sdiff] at this
        exact ⟨this.1, fun h => absurd h this.2⟩
      · rw [e, t1, mem_inter] at this
        exact ⟨this.1, fun _ => rfl⟩
    refine hS w (fun k => (at' k).1) (le_trans (card_le_card fun k hk => ?_) hb)
    exact mem_filter.2 ⟨mem_univ _, (at' k).2 (mem_filter.1 hk).2⟩

/-- The same as a chance. -/
theorem expect_few (card : Fintype.card ι ≤ 1536) {W Z : ι → Finset Fq} (hW : ∀ k, #(W k) = 523301) {m : ι → ℕ}
    (hZ : ∀ k, #(Z k) ≤ m k) (hm : ∀ k, m k ≤ 200704) (F : (ι → Fq) → Prop) [DecidablePred F]
    (hF : ∀ w, (∀ k, w k ∈ W k) → #{k | w k ∈ Z k} ≤ 55 → F w) :
    fewHints (∑ k, (m k : ℝ) ^ 2) * (523301 / 8380417) ^ Fintype.card ι ≤ 𝔼 w, if F w then (1 : ℝ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Nat.cast_pow, Band.RateProof.card_fq, div_pow,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (count_few card hW hZ hm _ fun w h1 h2 => mem_filter.2 ⟨mem_univ _, hF w h1 h2⟩)
    (by positivity)

omit [DecidableEq ι] [Fintype ι] in
/-- If each term vanishes off its own cell, the means of the terms add up. -/
theorem sum_cells_eq {β κ : Type} [Fintype β] [Fintype κ] (cells : β → κ) (G : κ → β → ℝ)
    (h : ∀ a x, a ≠ cells x → G a x = 0) : ∑ a, 𝔼 x, G a x = 𝔼 x, G (cells x) x := by
  rw [← expect_sum_comm]
  exact expect_congr rfl fun x _ => sum_eq_single (cells x) (fun a _ ha => h a x ha) fun g => absurd (mem_univ _) g
end Product

/-- The share of good high bits, each weighed by the share of draws with few hints. -/
def Windows.weighed (V : Windows) : ℝ := 𝔼 a, if V.good a then fewHints (∑ k, (V.m a k : ℝ) ^ 2) else 0

theorem mean_w_energy {V : Windows} (hV : V.Placed) (hm : ∀ a k, V.m a k ≤ 200704) :
    16 ^ 1536 * (523301 / 8380417) ^ 1536 * V.weighed ≤ 𝔼 w, if V.FitsW w then (1 : ℝ) else 0 := by
  have c6 : Fintype.card (Fin (6 * 256)) = 1536 := Fintype.card_fin _
  have ca : (Fintype.card (Vec 6 (ZMod 16)) : ℝ) = 16 ^ 1536 := by
    rw [Fintype.card_fun, ZMod.card, c6, Nat.cast_pow, Nat.cast_ofNat]
  have e := sum_cells_eq (β := Vec 6 Fq) highBits
    (fun a w => if V.good a ∧ (∀ k, w k ∈ span (V.start a k) 523301) ∧
      #{k | w k ∈ endSpan (V.start a k) (V.m a k) (V.up a k)} ≤ 55 then (1 : ℝ) else 0)
    fun a w ha => if_neg fun g => ha (funext fun k => (hi_of_window hV a k (g.2.1 k)).symm)
  refine le_trans ?_ (e.le.trans (expect_le_expect fun w _ => ?_))
  · rw [← ca, mul_right_comm, Windows.weighed, Fintype.card_mul_expect, sum_mul]
    refine sum_le_sum fun a _ => ?_
    by_cases ha : V.good a
    · have hW : ∀ k, #(span (V.start a k) 523301) = 523301 := fun k => card_span _ (by norm_num [q])
      rw [if_pos ha, ← c6]
      exact expect_few (Z := fun k => endSpan (V.start a k) (V.m a k) (V.up a k)) c6.le hW
        (fun k => card_endSpan _ _ _) (hm a) _ fun w h1 h2 => ⟨ha, h1, h2⟩
    · rw [if_neg ha, zero_mul]
      exact expect_nonneg fun x _ => by split_ifs <;> norm_num
  · by_cases g : V.FitsW w
    · exact (if_pos g).trans_le (if_pos g).ge
    · exact (if_neg g).trans_le (if_neg g).ge

/-- **With a uniform `w`, a fit has chance at least `0.147` times the weighed share, over `κ`.** -/
theorem ideal_energy {V : Windows} (hV : V.Placed) (hm : ∀ a k, V.m a k ≤ 200704) :
    147 / 1000 * V.weighed ≤ Gyre.Online.kappa * 𝔼 y ∈ box, 𝔼 w, if V.Fits y w then (1 : ℝ) else 0 := by
  have swap : (𝔼 y ∈ box, 𝔼 w, if V.Fits y w then (1 : ℝ) else 0) =
      (1047125 / 1048576) ^ 1280 * 𝔼 w, if V.FitsW w then (1 : ℝ) else 0 :=
    (Finset.expect_comm _ _ _).trans ((Finset.expect_congr rfl fun w _ => mean_y hV w).trans
      (Finset.mul_expect _ _ _).symm)
  rw [swap]
  have hw := mean_w_energy hV hm
  have t0 : 0 ≤ 𝔼 w, if V.FitsW w then (1 : ℝ) else 0 := expect_nonneg fun _ _ => by split_ifs <;> norm_num
  generalize V.weighed = S at hw ⊢
  generalize (𝔼 w, if V.FitsW w then (1 : ℝ) else 0) = T at hw t0 ⊢
  have e1 : Gyre.Online.kappa * (1047125 / 1048576) ^ 1280 = (8377000 / 8380417 : ℝ) ^ 1280 := by
    rw [Gyre.Online.kappa, ← mul_pow]
    congr 1
    norm_num [q]
  have e2 : (16 : ℝ) ^ 1536 * (523301 / 8380417) ^ 1536 = (8372816 / 8380417 : ℝ) ^ 1536 := by
    rw [← mul_pow]
    congr 1
    norm_num
  rw [e2] at hw
  rw [← mul_assoc, e1]
  have n := windows_ge
  have a0 : (0 : ℝ) ≤ (8377000 / 8380417) ^ 1280 := by positivity
  generalize ((8377000 / 8380417 : ℝ)) ^ 1280 = a at n a0 ⊢
  generalize ((8372816 / 8380417 : ℝ)) ^ 1536 = b at n hw ⊢
  rcases le_total 0 S with s0 | s0
  · have h1 := mul_le_mul_of_nonneg_left hw a0
    have h2 := mul_le_mul_of_nonneg_right n s0
    linarith [mul_assoc a b S]
  · linarith [mul_nonneg a0 t0]

variable {H : Bytes → Out} {A : Mat} {s : Pair} {mu : Bytes} {P : Piece → AttemptPiece}

/-- The same windows, with another choice of good high bits. -/
def Windows.withGood (V : Windows) (good : Vec 6 (ZMod 16) → Prop) : Windows := { V with good := good }
theorem Windows.Placed.withGood {V : Windows} (h : V.Placed) (good : Vec 6 (ZMod 16) → Prop) : (V.withGood good).Placed :=
  ⟨h.z, h.r, h.m⟩
/-- The windows of an attempt, where each whole challenge counts as good. -/
def wide (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) (P : Piece → AttemptPiece) : Windows :=
  (windows H A s mu P).withGood fun a => Whole (cOf H mu a)

theorem wide_placed (hs : Gyre.Online.Short s) : (wide H A s mu P).Placed := (windows_valid hs).toPlaced.withGood _

theorem wide_ends (hs : Gyre.Online.Short s) (a : Vec 6 (ZMod 16)) (k : Fin (6 * 256)) : (wide H A s mu P).m a k ≤ 200704 := by
  have hb : Gyre.Online.Bounds (cOf H mu a) s (image A s) := Gyre.Online.bounds _ hs _
  have := abs_le.1 (hb.low k)
  simp only [wide, Windows.withGood, windows]
  omega

set_option linter.constructorNameAsVariable false in
theorem draw_of_wide (hs : Gyre.Online.Short s) (J : Piece) (X : Piece → NoncePiece) (g u : Vec 5 (ZMod 8)) {y : Vec 5 Fq}
    (hf : (wide H A s mu P).Fits y (A.app y)) :
    ∃ x, gOf (update X J x) = g ∧ dither x = u ∧ nonceOf (update X J x) P = y ∧ Good H A s mu (update X J x) P := by
  obtain ⟨Z, hcount, hZ⟩ := hf.ends
  obtain ⟨hgood, hz, hr, -⟩ := hf
  generalize highBits (A.app y) = a at hgood hz hr hZ
  simp only [wide, Windows.withGood, windows, Windows.start] at hgood hz hr hZ
  have hb : Gyre.Online.Bounds (cOf H mu a) s (image A s) := Gyre.Online.bounds _ hs _
  obtain ⟨x, h1, h2, h3, h4, h5, h6⟩ := draw_core hb J X g u hz hr hcount hZ
  refine ⟨x, h1, h2, h3, ?_⟩
  unfold Good
  rw [h4]
  exact ⟨hgood, h5, h6⟩

theorem cast_natAbs_sq {ι : Type} [Fintype ι] (v : ι → ℤ) : ∑ k, ((v k).natAbs : ℝ) ^ 2 = ((∑ k, v k ^ 2 : ℤ) : ℝ) := by
  rw [Int.cast_sum]
  exact sum_congr rfl fun k _ => by rw [← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]

/-- **The rate for fixed attempt pieces, with no cut on `c t₀`.** -/
theorem good_rate_energy {H : Bytes → Out} {A : Mat} {s : Pair} (hs : Gyre.Online.Short s) (mu : Bytes) (J : Piece)
    (X : Piece → NoncePiece) (P : Piece → AttemptPiece) :
    147 / 1000 * (𝔼 w1 : Vec 6 (ZMod 16), if Whole (cOf H mu w1) then
        fewHints ((∑ k, scale (cOf H mu w1) (low (image A s)) k ^ 2 : ℤ) : ℝ) else 0) -
      7 / 2 * (Regularity.eps A / 2) ≤ 𝔼 x : NoncePiece, if Good H A s mu (update X J x) P then (1 : ℝ) else 0 := by
  have h1 := ideal_energy (wide_placed (H := H) (A := A) (mu := mu) (P := P) hs) (wide_ends hs)
  have h2 := gap_placed A _ (wide_placed (H := H) (A := A) (mu := mu) (P := P) hs)
  have h3 := count_of_draws J X (fun y => (wide H A s mu P).Fits y (A.app y)) fun g u _ hy => draw_of_wide hs J X g u hy
  have e : (wide H A s mu P).weighed = 𝔼 w1 : Vec 6 (ZMod 16), if Whole (cOf H mu w1) then
      fewHints ((∑ k, scale (cOf H mu w1) (low (image A s)) k ^ 2 : ℤ) : ℝ) else 0 := by
    unfold Windows.weighed
    refine expect_congr rfl fun a _ => ?_
    rw [← cast_natAbs_sq]
    simp only [wide, Windows.withGood, windows]
    exact ite_congr rfl (fun _ => rfl) fun _ => rfl
  rw [← e]
  have k := Gyre.Online.kappaRange
  have p : 0 ≤ eps A := (fineLe A).1.trans (fineLe A).2
  have h4 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans k.1)
  have h5 := mul_le_mul_of_nonneg_right k.2 p
  rw [mul_sub] at h4
  linarith
end Nunatak.Protocol.RateProof
