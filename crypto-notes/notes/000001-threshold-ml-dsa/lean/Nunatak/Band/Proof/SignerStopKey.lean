import Nunatak.Band.Proof.SignerSeen
/-! # The refined view of a signer's stopped attempt

A stopped attempt shows the high bits, the offsets and the coarse cells of the hidden part's sent value, and no fine cells.
The refinement reads, on each coefficient of `ψ`, the sent value less its offset within the coarse cell, that is the cell and the
residue modulo 8. Over the offsets in the cell the window's value climbs in steps of 8, and where it passes the end of the
window it falls by `q`; so the nonce takes one interval of values, or two, the second shifted by about `q/8`. The split and the
shift read the window's value at the cell's start and the sent value, and not the shift of the commitment.

On `ψ'` the refinement reads the cell and the residue modulo 16. Where the window's values over the cell pass the end of the
commitment's window, the refinement reads the whole sent value, so that the coefficient of the commitment is opened whole.
Given the refinement, the nonce is its base point plus the hidden offsets, and so is the commitment. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

/-! ## One interval or two -/

/-- The number of steps `h < L` at which `N + 8h` lies below the end `a + q` of the window. -/
def splitZ (a N : ℤ) (L : ℕ) : ℕ := min L ((a + q - N + 7) / 8).toNat
/-- The shift of the nonce where the window's value falls by `q`: `⌊(K - q)/8⌋ - ⌊K/8⌋`, which is `-1047552` or `-1047553`. -/
def shiftZ (K : ℤ) : ℤ := (K - q) / 8 - K / 8
/-- The offset of the nonce at step `h`, for the length, the split and the shift in `z`. -/
def offZ (z : ℕ × ℕ × ℤ) (h : ℕ) : Fq := ((h + if h < z.2.1 then 0 else z.2.2 : ℤ) : Fq)
/-- The values that the nonce takes over the steps of a coarse cell, less its base point: one interval, or two. -/
def twoShape (z : ℕ × ℕ × ℤ) : Finset Fq := (range z.1).image (offZ z)

theorem lt_splitZ_iff {a N : ℤ} {L h : ℕ} (hh : h < L) : h < splitZ a N L ↔ N + 8 * h < a + q := by
  unfold splitZ
  rw [Nat.lt_min, Int.lt_toNat]
  omega

theorem splitZ_le (a N : ℤ) (L : ℕ) : splitZ a N L ≤ L := min_le_left _ _

theorem shiftZ_cases (K : ℤ) : shiftZ K = -1047552 ∨ shiftZ K = -1047553 := by
  unfold shiftZ
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  rw [hq]
  omega

theorem offZ_injOn {z : ℕ × ℕ × ℤ} (hL : z.1 ≤ 32768) (hs : z.2.2 = -1047552 ∨ z.2.2 = -1047553) :
    Set.InjOn (offZ z) (range z.1) := by
  intro h hh h' hh' e
  have a := mem_range.1 (mem_coe.1 hh)
  have b := mem_range.1 (mem_coe.1 hh')
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 e
  simp only [Nat.cast_ofNat] at hk
  split_ifs at hk <;> omega

theorem card_twoShape {z : ℕ × ℕ × ℤ} (hL : z.1 ≤ 32768) (hs : z.2.2 = -1047552 ∨ z.2.2 = -1047553) :
    #(twoShape z) = z.1 := by
  rw [twoShape, card_image_of_injOn (offZ_injOn hL hs), card_range]

theorem offZ_mem {z : ℕ × ℕ × ℤ} {h : ℕ} (hh : h < z.1) : offZ z h ∈ twoShape z :=
  mem_image_of_mem _ (mem_range.2 hh)

theorem winZ0_le (b : ℕ) : winZ0 b ≤ 32768 := by
  unfold winZ0
  have := min_le_left (2 ^ 18 * (b / 2 ^ 18 + 1)) q
  omega

theorem winR0_le (b : ℕ) : winR0 b ≤ 8192 := by
  unfold winR0
  have := min_le_left (2 ^ 17 * (b / 2 ^ 17 + 1)) q
  omega

theorem hid_lt_winZ0 {v : ℕ} (hv : v < q) : v % 2 ^ 18 / 8 < winZ0 (v - 8 * (v % 2 ^ 18 / 8)) := by
  unfold winZ0
  have hq : q = 8380417 := rfl
  rw [hq] at hv ⊢
  omega

theorem hid_lt_winR0 {v : ℕ} (hv : v < q) : v % 2 ^ 17 / 16 < winR0 (v - 16 * (v % 2 ^ 17 / 16)) := by
  unfold winR0
  have hq : q = 8380417 := rfl
  rw [hq] at hv ⊢
  omega

/-- The lift of a value that lies a step `d` above a value of the window. -/
theorem liftW_wrap {a N : ℤ} (h0 : a ≤ N) (h1 : N < a + q) {d : ℕ} (hd : d < q) :
    liftW a ((N : Fq) + d) = if N + d < a + q then N + d else N + d - q := by
  split_ifs with h
  · have e : ((N + d : ℤ) : Fq) = (N : Fq) + d := by push_cast; rfl
    rw [← e]
    exact liftW_eq (by omega) h
  · have e : ((N + d - q : ℤ) : Fq) = (N : Fq) + d := by
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero, Int.cast_add, Int.cast_natCast]
    rw [← e]
    exact liftW_eq (by omega) (by omega)

section Key
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

/-! ## The refinement -/

/-- The offset of the hidden part's sent value within its coarse cell, in steps of 8. -/
def hidZs (ω : Draw n × Offsets) (i : Fin (5 * 256)) : ℕ := vZ H mu A s n ω i % 2 ^ 18 / 8
/-- The sent value less that offset: the cell's start plus the residue modulo 8. -/
def baseZs (ω : Draw n × Offsets) (i : Fin (5 * 256)) : ℕ := vZ H mu A s n ω i - 8 * hidZs H mu A s n ω i
/-- The window's value at the base. -/
def n0Z (ω : Draw n × Offsets) (i : Fin (5 * 256)) : ℤ := nZ H mu A s n ω i (baseZs H mu A s n ω i)
/-- The length, the split and the shift of the nonce's values over the cell. -/
def zZs (ω : Draw n × Offsets) (i : Fin (5 * 256)) : ℕ × ℕ × ℤ :=
  (winZ0 (baseZs H mu A s n ω i), splitZ (aZ n i) (n0Z H mu A s n ω i) (winZ0 (baseZs H mu A s n ω i)),
    shiftZ (n0Z H mu A s n ω i + (n.g i).val - dZ n i))
/-- The base point of the nonce. -/
def cYs (ω : Draw n × Offsets) : Vec 5 Fq := fun i =>
  (((n0Z H mu A s n ω i + (n.g i).val - dZ n i) / 8 - G : ℤ) : Fq)

/-- The offset of the hidden part's sent value within its coarse cell of `ψ'`, in steps of 16. -/
def hidR0 (ω : Draw n × Offsets) (k : Fin (6 * 256)) : ℕ := vR H mu A s n ω k % 2 ^ 17 / 16
/-- The cell's start plus the residue modulo 16. -/
def baseR0 (ω : Draw n × Offsets) (k : Fin (6 * 256)) : ℕ := vR H mu A s n ω k - 16 * hidR0 H mu A s n ω k
/-- The window's values over the cell pass the end of the commitment's window. -/
def CrossS (ω : Draw n × Offsets) (k : Fin (6 * 256)) : Prop :=
  aR A n k + q ≤ nR H mu A s n ω k (baseR0 H mu A s n ω k) + 16 * ((winR0 (baseR0 H mu A s n ω k) : ℤ) - 1)
/-- The type of a coefficient of `ψ'`: its cell inside the window (0), or opened whole (1). -/
def typeS (ω : Draw n × Offsets) (k : Fin (6 * 256)) : Fin 2 := if CrossS H mu A s n ω k then 1 else 0
/-- The hidden offset of the commitment: none where the coefficient is opened whole. -/
def hidRs (ω : Draw n × Offsets) (k : Fin (6 * 256)) : ℕ :=
  if CrossS H mu A s n ω k then 0 else hidR0 H mu A s n ω k
/-- The sent value less its hidden offset. -/
def baseRs (ω : Draw n × Offsets) (k : Fin (6 * 256)) : ℕ := vR H mu A s n ω k - 16 * hidRs H mu A s n ω k
/-- The base point of the commitment. -/
def cWs (ω : Draw n × Offsets) : Vec 6 Fq := fun k =>
  (((G : ℤ) * ((sView H mu A s n ω).1 k).val +
    (nR H mu A s n ω k (baseRs H mu A s n ω k) + ((sView H mu A s n ω).1 k).val - 8 * G - dR n k) / 16 : ℤ) : Fq)

/-- The refined view of a stopped attempt: the high bits, the offsets, the base of each coefficient of `ψ`, and the type
and base of each coefficient of `ψ'`. -/
def stopKey (ω : Draw n × Offsets) :
    Vec 6 (ZMod 16) × Offsets × (Fin (5 * 256) → ℕ) × (Fin (6 * 256) → Fin 2 × ℕ) :=
  ((sView H mu A s n ω).1, ω.2, baseZs H mu A s n ω, fun k => (typeS H mu A s n ω k, baseRs H mu A s n ω k))

/-- What the shapes read: the length, split and shift of each coefficient of the nonce, and the length of the cell of each
coefficient of the commitment. -/
def zS (ω : Draw n × Offsets) : (Fin (5 * 256) → ℕ × ℕ × ℤ) × (Fin (6 * 256) → ℕ) :=
  (zZs H mu A s n ω, fun k => winR0 (baseR0 H mu A s n ω k))

/-- The run of a stopped attempt. The nonce has one type, whose shape is one interval or two; the commitment has two, a window
of the cell's length or one point. -/
def stoppedRun : Run (Draw n × Offsets) ((Fin (5 * 256) → ℕ × ℕ × ℤ) × (Fin (6 * 256) → ℕ)) (Fin 2) where
  z := zS H mu A s n
  pattern ω := (fun _ => 0, typeS H mu A s n ω)
  centre ω := A.app (cYs H mu A s n ω) - cWs H mu A s n ω
  shapeY z i τ := if τ = 0 then twoShape (z.1 i) else ∅
  shapeW z k τ := Regularity.span 0 (if τ = 0 then z.2 k else 1)

end Key

section Split
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named)

theorem hidZs_lt (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    hidZs H mu A s n ω i < winZ0 (baseZs H mu A s n ω i) :=
  hid_lt_winZ0 (vZ_lt H mu A s n ω i)

theorem vZ_eq_baseZs (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    vZ H mu A s n ω i = baseZs H mu A s n ω i + 8 * hidZs H mu A s n ω i := by
  unfold baseZs hidZs; omega

theorem hidR0_lt (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    hidR0 H mu A s n ω k < winR0 (baseR0 H mu A s n ω k) :=
  hid_lt_winR0 (vR_lt H mu A s n ω k)

theorem vR_eq_baseRs (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    vR H mu A s n ω k = baseRs H mu A s n ω k + 16 * hidRs H mu A s n ω k := by
  unfold baseRs hidRs hidR0; split_ifs <;> omega

theorem n0Z_mem (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    aZ n i ≤ n0Z H mu A s n ω i ∧ n0Z H mu A s n ω i < aZ n i + q := liftW_mem _ _

/-- The window's value at a step of the cell. -/
theorem nZ_step (ω : Draw n × Offsets) (i : Fin (5 * 256)) (h : ℕ) :
    nZ H mu A s n ω i (baseZs H mu A s n ω i + 8 * h) = liftW (aZ n i) ((n0Z H mu A s n ω i : Fq) + ((8 * h : ℕ) : Fq)) := by
  have e := liftW_cast (aZ n i)
    ((baseZs H mu A s n ω i : Fq) - tZ H mu A s n ω i - 8 * scale (sChal H mu A s n ω) (modq s.1) i)
  unfold n0Z
  unfold nZ at e ⊢
  rw [e]
  refine congrArg (liftW (aZ n i)) ?_
  push_cast
  ring

/-- **Over the steps of the cell the window's value climbs by 8, and falls by `q` after the split.** -/
theorem nZ_off (ω : Draw n × Offsets) (i : Fin (5 * 256)) {h : ℕ} (hh : h < winZ0 (baseZs H mu A s n ω i)) :
    nZ H mu A s n ω i (baseZs H mu A s n ω i + 8 * h) = n0Z H mu A s n ω i + 8 * (h : ℤ) -
      (if h < splitZ (aZ n i) (n0Z H mu A s n ω i) (winZ0 (baseZs H mu A s n ω i)) then (0 : ℤ) else (q : ℤ)) := by
  have hL := winZ0_le (baseZs H mu A s n ω i)
  obtain ⟨m0, m1⟩ := n0Z_mem H mu A s n ω i
  have hd : 8 * h < q := by
    have hq : q = 8380417 := rfl
    rw [hq]; omega
  rw [nZ_step, liftW_wrap m0 m1 hd]
  have hc : n0Z H mu A s n ω i + ((8 * h : ℕ) : ℤ) < aZ n i + q ↔
      h < splitZ (aZ n i) (n0Z H mu A s n ω i) (winZ0 (baseZs H mu A s n ω i)) := by
    rw [lt_splitZ_iff hh]; push_cast; exact Iff.rfl
  by_cases hs : h < splitZ (aZ n i) (n0Z H mu A s n ω i) (winZ0 (baseZs H mu A s n ω i))
  · rw [if_pos (hc.2 hs), if_pos hs]; push_cast; ring
  · rw [if_neg (mt hc.1 hs), if_neg hs]; push_cast; ring

theorem split_arith (N g d G' : ℤ) (h s : ℕ) :
    (N + 8 * (h : ℤ) - (if h < s then (0 : ℤ) else (q : ℤ)) + g - d) / 8 - G' =
      ((N + g - d) / 8 - G') + ((h : ℤ) + if h < s then 0 else shiftZ (N + g - d)) := by
  unfold shiftZ
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  rw [hq]
  split_ifs <;> omega

/-- **The nonce is the base point plus the offset of its step.** -/
theorem y_split_s (ω : Draw n × Offsets) (i : Fin (5 * 256)) :
    drawY n ω.1 i = cYs H mu A s n ω i + offZ (zZs H mu A s n ω i) (hidZs H mu A s n ω i) := by
  rw [yZ_eq H mu A s n ω i, vZ_eq_baseZs H mu A s n ω i, nZ_off H mu A s n ω i (hidZs_lt H mu A s n ω i), split_arith]
  simp only [cYs, offZ, zZs, Int.cast_add]
  rfl

theorem w_arith (N h w G' d : ℤ) :
    (N + 16 * h + w - 8 * G' - d) / 16 = (N + w - 8 * G' - d) / 16 + h := by omega

/-- **The commitment is the base point plus the hidden offset.** -/
theorem w_split_s (ω : Draw n × Offsets) (k : Fin (6 * 256)) :
    drawW A n ω.1 k = cWs H mu A s n ω k + (hidRs H mu A s n ω k : Fq) := by
  rw [wR_eq H mu A s n ω k, cWs, vR_eq_baseRs H mu A s n ω k]
  by_cases hc : CrossS H mu A s n ω k
  · have e1 : hidRs H mu A s n ω k = 0 := if_pos hc
    simp only [e1, mul_zero, add_zero, Nat.cast_zero]
  · have e1 : hidRs H mu A s n ω k = hidR0 H mu A s n ω k := if_neg hc
    have e2 : baseRs H mu A s n ω k = baseR0 H mu A s n ω k := by unfold baseRs baseR0; rw [e1]
    have hl := hidR0_lt H mu A s n ω k
    unfold CrossS at hc
    have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
    have step := nR_add H mu A s n ω k (baseR0 H mu A s n ω k) (16 * hidR0 H mu A s n ω k) (by push_cast; omega)
    have step' : nR H mu A s n ω k (baseR0 H mu A s n ω k + 16 * hidR0 H mu A s n ω k) =
        nR H mu A s n ω k (baseR0 H mu A s n ω k) + 16 * (hidR0 H mu A s n ω k : ℤ) := by
      rw [step]; push_cast; ring
    rw [e1, e2, step', w_arith]
    simp only [Int.cast_add, Int.cast_natCast]
    ring

end Split
end Nunatak.Band
