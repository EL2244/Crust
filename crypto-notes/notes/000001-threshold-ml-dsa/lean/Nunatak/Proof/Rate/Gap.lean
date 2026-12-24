import Nunatak.Proof.Rate.Defs
import Nunatak.Proof.Rate.Envelope
import Common.Regularity.Main
import Common.Regularity.Proof.CellsPieces
/-! # `A y` may be replaced by a uniform vector

A fit reads, for each coefficient of `y`, whether it lies in its window, and for each coefficient of `w`, its cell, whether it
lies in its window and whether it lies in the end that may take a hint. These marks cut the range of the nonce and the cells
into intervals and differences of intervals, so `Pieces` applies with the envelopes `psiY` and `psiW`. -/
noncomputable section
namespace Nunatak.Protocol.RateProof
open Classical Finset Common Common.Regularity
open scoped BigOperators

/-- The mark on a coefficient of `y`: it lies in the window from `b`. -/
def markZ (b : ℤ) (s : Fq) : Bool := decide (s ∈ span b 1047125)
/-- The mark on a coefficient of `w`: outside the window from `b`, or inside it, and then whether in the end. -/
def markR (b : ℤ) (m : ℕ) (up : Bool) (s : Fq) : Option Bool :=
  if s ∈ span b 523301 then some (decide (s ∈ endSpan b m up)) else none

theorem span_sub {a b : ℤ} {m n : ℕ} (h0 : a ≤ b) (h1 : b + m ≤ a + n) : span b m ⊆ span a n := fun s hs => by
  obtain ⟨j, j0, j1, rfl⟩ := mem_span.1 hs
  exact mem_span.2 ⟨j, by omega, by omega, rfl⟩

/-- A value of a window lies in its lower part or in its upper part, and not in both. -/
theorem span_split {b : ℤ} {n₁ n₂ : ℕ} (hn : n₁ + n₂ = 523301) (s : Fq) :
    (s ∈ span b 523301 ∧ s ∉ span b n₁ ↔ s ∈ span (b + n₁) n₂) ∧
      (s ∈ span b 523301 ∧ s ∉ span (b + n₁) n₂ ↔ s ∈ span b n₁) := by
  have apart : s ∈ span b n₁ → s ∈ span (b + n₁) n₂ → False := fun h1 h2 => by
    obtain ⟨i, i0, i1, rfl⟩ := mem_span.1 h1
    obtain ⟨j, j0, j1, e⟩ := mem_span.1 h2
    obtain ⟨k, hk⟩ := dvd_of_cast e
    omega
  have cover : s ∈ span b 523301 → s ∈ span b n₁ ∨ s ∈ span (b + n₁) n₂ := fun h => by
    obtain ⟨j, j0, j1, rfl⟩ := mem_span.1 h
    by_cases c : j < b + n₁
    · exact .inl (mem_span.2 ⟨j, j0, c, rfl⟩)
    · exact .inr (mem_span.2 ⟨j, by omega, by omega, rfl⟩)
  have s1 : s ∈ span b n₁ → s ∈ span b 523301 := fun h => span_sub le_rfl (by omega) h
  have s2 : s ∈ span (b + n₁) n₂ → s ∈ span b 523301 := fun h => span_sub (by omega) (by omega) h
  exact ⟨⟨fun h => (cover h.1).resolve_left h.2, fun h => ⟨s2 h, fun h' => apart h' h⟩⟩,
    ⟨fun h => (cover h.1).resolve_right h.2, fun h => ⟨s1 h, fun h' => apart h h'⟩⟩⟩

theorem endSpan_sub {b : ℤ} {m : ℕ} (hm : m ≤ 523301) (up : Bool) : endSpan b m up ⊆ span b 523301 := by
  unfold endSpan
  split_ifs
  · exact span_sub (by omega) (by omega)
  · exact span_sub le_rfl (by omega)

theorem markR_none (b : ℤ) (m : ℕ) (up : Bool) (s : Fq) : markR b m up s = none ↔ s ∉ span b 523301 := by
  unfold markR
  split_ifs with h <;> simp [h]
theorem markR_true {b : ℤ} {m : ℕ} (hm : m ≤ 523301) (up : Bool) (s : Fq) :
    markR b m up s = some true ↔ s ∈ endSpan b m up := by
  have := @endSpan_sub b m hm up s
  unfold markR
  split_ifs with h
  · simp
  · simpa using fun e => h (this e)
theorem markR_false (b : ℤ) (m : ℕ) (up : Bool) (s : Fq) :
    markR b m up s = some false ↔ s ∈ span b 523301 ∧ s ∉ endSpan b m up := by
  unfold markR
  split_ifs with h <;> simp [h]

theorem markZ_envelope {b : ℤ} (h0 : -524287 ≤ b) (h1 : b + 1047125 ≤ 524289) :
    Envelope psiY (span (-524287) 1048576) (markZ b) := by
  have hb : span b 1047125 ⊆ span (-524287) 1048576 := span_sub h0 (by push_cast; omega)
  have e1 : piece (span (-524287) 1048576) (markZ b) true = span b 1047125 :=
    piece_eq fun s => by simp only [markZ, decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨hb h, h⟩⟩
  have e2 : piece (span (-524287) 1048576) (markZ b) false = span (-524287) 1048576 \ span b 1047125 :=
    piece_eq fun s => by simp only [markZ, decide_eq_false_iff_not, mem_sdiff]
  intro x
  show ∑ c, ‖hat (piece _ (markZ b) c) x‖ ≤ _
  rw [Fintype.sum_bool, e1, e2, card_span _ (by norm_num [q])]
  exact_mod_cast envZ _ _ hb x

theorem markR_envelope {S : Finset Fq} {a : ZMod 16} (hS : ∀ s, s ∈ S ↔ hi s = a) {r : ℤ} (h0 : -261887 ≤ r)
    (h1 : r + 523301 ≤ 261889) {m : ℕ} (hm : m ≤ 523301) (up : Bool) :
    Envelope psiW S (markR (523776 * (a.val : ℤ) + r) m up) := by
  have hl := least_cases a
  have hC : (261889 - least a).toNat = 523776 ∨ (261889 - least a).toNat = 523777 := by omega
  obtain rfl : S = span (523776 * a.val + least a) (261889 - least a).toNat :=
    Finset.ext fun s => (hS s).trans (cell_iff a s)
  generalize hb : 523776 * (a.val : ℤ) + r = b
  have hsub : span b 523301 ⊆ span (523776 * a.val + least a) (261889 - least a).toNat :=
    span_sub (by omega) (by omega)
  have p0 : piece (span (523776 * a.val + least a) (261889 - least a).toNat) (markR b m up) none =
      span (523776 * a.val + least a) (261889 - least a).toNat \ span b 523301 :=
    piece_eq fun s => by rw [markR_none, mem_sdiff]
  have p1 : piece (span (523776 * a.val + least a) (261889 - least a).toNat) (markR b m up) (some true) =
      endSpan b m up :=
    piece_eq fun s => by
      rw [markR_true hm]
      exact ⟨fun h => h.2, fun h => ⟨hsub (endSpan_sub hm up h), h⟩⟩
  have p2 {T : Finset Fq} (hT : ∀ s, s ∈ span b 523301 ∧ s ∉ endSpan b m up ↔ s ∈ T) :
      piece (span (523776 * a.val + least a) (261889 - least a).toNat) (markR b m up) (some false) = T :=
    piece_eq fun s => by
      rw [markR_false, ← hT]
      exact ⟨fun h => h.2, fun h => ⟨hsub h.1, h⟩⟩
  intro x
  show ∑ c, ‖hat (piece _ (markR b m up) c) x‖ ≤ _
  rw [Fintype.sum_option, Fintype.sum_bool, p0, p1, card_span _ (by unfold q; omega)]
  cases up
  · have e : endSpan b m false = span b m := if_neg (by simp)
    have key := envR _ b _ m (523301 - m) hC (by omega) hsub x
    rw [p2 fun s => by rw [e]; exact (span_split (n₂ := 523301 - m) (by omega) s).1, e]
    linarith
  · have e : endSpan b m true = span (b + ((523301 - m : ℕ) : ℤ)) m := by
      rw [endSpan, if_pos rfl, Nat.cast_sub hm]
      congr 1
      push_cast
      ring
    have key := envR _ b _ (523301 - m) m hC (by omega) hsub x
    rw [p2 fun s => by rw [e]; exact (span_split (n₁ := 523301 - m) (by omega) s).2, e]
    linarith

/-- The marks show a fit. -/
def Windows.Marked (V : Windows) (x : Vec 6 (ZMod 16) × Vec 5 Bool × Vec 6 (Option Bool)) : Prop :=
  V.good x.1 ∧ (∀ i, x.2.1 i = true) ∧ (∀ k, x.2.2 k ≠ none) ∧ #{k | x.2.2 k = some true} ≤ 55
/-- The test on the marks. -/
def Windows.test (V : Windows) (x : Vec 6 (ZMod 16) × Vec 5 Bool × Vec 6 (Option Bool)) : ℝ :=
  if V.Marked x then 1 else 0

theorem marked_iff (V : Windows) (hV : V.Placed) (y : Vec 5 Fq) (w : Vec 6 Fq) :
    V.Marked (highBits w, fun i => markZ (V.z (highBits w) i) (y i), fun k => markR (V.start (highBits w) k)
      (V.m (highBits w) k) (V.up (highBits w) k) (w k)) ↔ V.Fits y w := by
  unfold Windows.Marked Windows.Fits
  generalize highBits w = a
  dsimp only
  refine and_congr_right' (and_congr (forall_congr' fun i => ?_) (and_congr (forall_congr' fun k => ?_) ?_))
  · simp only [markZ, decide_eq_true_eq]
  · rw [ne_eq, markR_none, not_not]
  · refine Iff.of_eq (congrArg (· ≤ 55) (congrArg card (Finset.ext fun k => ?_)))
    simp only [mem_filter, markR_true (hV.m _ _)]

theorem test_view (V : Windows) (hV : V.Placed) (y : Vec 5 Fq) (w : Vec 6 Fq) :
    V.test (view hi (fun a i => markZ (V.z a i)) (fun a k => markR (V.start a k) (V.m a k) (V.up a k)) y w) =
      if V.Fits y w then 1 else 0 := by
  have e : view hi (fun a i => markZ (V.z a i)) (fun a k => markR (V.start a k) (V.m a k) (V.up a k)) y w =
      (highBits w, fun i => markZ (V.z (highBits w) i) (y i), fun k => markR (V.start (highBits w) k)
        (V.m (highBits w) k) (V.up (highBits w) k) (w k)) := rfl
  rw [e, Windows.test]
  by_cases h : V.Fits y w
  · rw [if_pos h, if_pos ((marked_iff V hV y w).2 h)]
  · rw [if_neg h, if_neg (mt (marked_iff V hV y w).1 h)]

/-- **`A y` may be replaced by a uniform vector**, at a loss of half of `eps A`. -/
theorem gap_placed (A : Mat) (V : Windows) (hV : V.Placed) :
    (𝔼 y ∈ box, 𝔼 w, if V.Fits y w then (1 : ℝ) else 0) - eps A / 2 ≤
      𝔼 y ∈ box, if V.Fits y (A.app y) then (1 : ℝ) else 0 := by
  have hD : ∀ x, 0 ≤ V.test x ∧ V.test x ≤ 1 := fun x => by unfold Windows.test; split_ifs <;> norm_num
  have key := Common.Regularity.Main.pieces _ _ _ A (span (-524287) 1048576) hi (fun a i => markZ (V.z a i))
    (fun a k => markR (V.start a k) (V.m a k) (V.up a k)) psiY psiW V.test
    ⟨((0 : ℤ) : Fq), mem_span.2 ⟨0, by norm_num, by norm_num, rfl⟩⟩
    (fun a i => markZ_envelope (hV.z a i).1 (hV.z a i).2)
    (fun a k => markR_envelope (mem_cell hi (a k)) (hV.r a k).1 (hV.r a k).2 (hV.m a k) (V.up a k)) hD
  simp only [test_view V hV] at key
  have := (abs_le.1 key).1
  unfold eps
  linarith

theorem gap : Gap := fun A V hV => gap_placed A V hV.toPlaced
end Nunatak.Protocol.RateProof
