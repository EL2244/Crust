import Refine.SeedEngine.Proof.Ring.Cross2
/-! # Lanes of entries -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

/-- The left and the right point in lane a of entry j. -/
def laneL (p : ℕ → ℕ → R) (es : List check.Entry) (j a : ℕ) : R := rd (fun e : check.Entry => p e.left.val (256 * e.group.val + a)) es j
def laneR (p : ℕ → ℕ → R) (es : List check.Entry) (j a : ℕ) : R := rd (fun e : check.Entry => p e.right.val (256 * e.group.val + a)) es j
theorem place_split (k size i a : ℕ) (ha : a < 256) :
    (k * (256 * size) + (i * 256 + a)) / 256 = k * size + i ∧ (k * (256 * size) + (i * 256 + a)) % 256 = a := by
  have : k * (256 * size) = 256 * (k * size) := by ring
  omega
theorem leftAt_eq (ω : ℕ → R) (p : ℕ → ℕ → R) (es : List check.Entry) (k size i : ℕ) {a : ℕ} (ha : a < 256) :
    leftAt x ω p es (k * (256 * size) + (i * 256 + a)) = weightAt ω es (k * size + i) * x ^ a * laneL p es (k * size + i) a := by
  rw [leftAt, (place_split k size i a ha).1, (place_split k size i a ha).2, rd_mul]; rfl
theorem rightAt_eq (p : ℕ → ℕ → R) (es : List check.Entry) (k size i : ℕ) {a : ℕ} (ha : a < 256) :
    rightAt p es (k * (256 * size) + (i * 256 + a)) = laneR p es (k * size + i) a := by
  rw [rightAt, (place_split k size i a ha).1, (place_split k size i a ha).2]; rfl
theorem Col.left {z : R} {cnt s es m size i K} {l : List (Poly W)} (h : Col φ (onLeft R cnt s) es m size i K l) {k a : ℕ} (hk : k < K) (ha : a < 256) :
    pointAt φ z m l k a = laneL (pts z m cnt s) es (k * size + i) a := by
  rw [pointAt, sm_congr fun c hc => h k hk c hc a ha, rd_sm z m fun e c => onLeft R cnt s e c a]
  simp only [onLeft, sm_planeAt]; rfl
theorem Col.right {z : R} {cnt s es m size i K} {l : List (Poly W)} (h : Col φ (onRight R cnt s) es m size i K l) {k a : ℕ} (hk : k < K) (ha : a < 256) :
    pointAt φ z m l k a = laneR (pts z m cnt s) es (k * size + i) a := by
  rw [pointAt, sm_congr fun c hc => h k hk c hc a ha, rd_sm z m fun e c => onRight R cnt s e c a]
  simp only [onRight, sm_planeAt]; rfl
theorem Squares.lane {es size i K} (h : Squares es size i K) (p : ℕ → ℕ → R) {k : ℕ} (hk : k < K) (a : ℕ) :
    laneL p es (k * size + i) a = laneR p es (k * size + i) a := by
  unfold laneL laneR rd
  cases e : es[k * size + i]? with
  | none => rfl
  | some y => simp [h k hk y e]
/-- The product of the blocks k and o at place i. -/
def atPlace (x : R) (ω : ℕ → R) (p : ℕ → ℕ → R) (es : List check.Entry) (size i k o : ℕ) : R :=
  weightAt ω es (k * size + i) * sm x 256 fun a => laneL p es (k * size + i) a * laneR p es (o * size + i) a
theorem crs_places (ω : ℕ → R) (p : ℕ → ℕ → R) (es : List check.Entry) (size k o : ℕ) :
    crs (leftAt x ω p es) (rightAt p es) (256 * size) k o = ∑ i ∈ range size, atPlace x ω p es size i k o := by
  rw [crs, Nat.mul_comm 256 size, SeedEngine.Proof.Check.sum_blocks, Nat.mul_comm size 256]
  refine sum_congr rfl fun i _ => ?_
  rw [atPlace, sm, mul_sum]
  exact sum_congr rfl fun a ha => by rw [leftAt_eq _ _ _ _ _ _ (mem_range.1 ha), rightAt_eq _ _ _ _ _ (mem_range.1 ha)]; ring
/-- What a lane gains on the diagonal and at a pair. -/
theorem gain_pair {sq : Bool} {ω : ℕ → R} {Q D : ℕ → ℕ → R} (h : ∀ k < 8, ∀ o < 8, D k o = ω k * Q k o)
    (hs : sq = true → ∀ k < 8, ∀ o < 8, ω k * Q k o = ω k * Q o k) :
    (∀ k < 8, laneGain sq ω Q k k = D k k) ∧ ∀ o < 8, ∀ k < o, laneGain sq ω Q k o + laneGain sq ω Q o k = D k o + D o k := by
  refine ⟨fun k hk => by simp [laneGain, h k hk k hk], fun o ho k hk => ?_⟩
  rw [h k (by omega) o ho, h o ho k (by omega)]
  cases sq
  · simp [laneGain]
  · rw [laneGain, laneGain, if_neg (by omega), if_pos ⟨rfl, hk⟩, if_pos ⟨rfl, hk⟩, hs rfl o ho k (by omega)]; ring
/-- A sum over planes of blocks. -/
theorem sum_planes {z : R} {m K : ℕ} (h0 : 0 < m) (l : List (Poly W)) (a : ℕ) (f : ℕ → R) (g : ℕ → R) (h : ∀ j < m * K, g j = f (j / m) * z ^ (j % m)) :
    ∑ j ∈ range (m * K), rd (cell φ a) l j * g j = ∑ k ∈ range K, f k * pointAt φ z m l k a := by
  rw [Nat.mul_comm, SeedEngine.Proof.Check.sum_blocks]
  refine sum_congr rfl fun k hk => ?_
  rw [pointAt, sm, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  have := Nat.mul_le_mul_left m (show k + 1 ≤ K from mem_range.1 hk)
  rw [Nat.mul_succ] at this
  rw [Nat.mul_comm k m, h _ (by omega), Nat.mul_add_div h0, Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, Nat.add_zero]; ring
theorem sum_here {K : ℕ} (hK : K ≤ 8) {f g : ℕ → R} (h : ∀ k < K, f k = g k) (h' : ∀ k, K ≤ k → g k = 0) : ∑ k ∈ range K, f k = ∑ k ∈ range 8, g k := by
  rw [sum_congr rfl fun k hk => h k (mem_range.1 hk)]
  exact sum_subset (range_subset_range.2 hK) fun k _ hk => h' k (by simpa using hk)

end Refine.SeedEngine.Polys.Ring
