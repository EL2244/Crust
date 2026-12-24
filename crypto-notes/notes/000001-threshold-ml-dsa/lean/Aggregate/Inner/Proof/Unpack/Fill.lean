import Aggregate.Circuit.Proof.Compact.Top
import Aggregate.Inner.Proof.Unpack.Phase
import Aggregate.Inner.Proof.Unpack.Ring

open Finset Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Iop.Decode

theorem exists_planes (g : ℕ → ℕ → Bool) :
    ∃ L : ℕ → W, ∀ π, ∀ u < 256, plane L π u = bit (g π u) := by
  obtain ⟨L, h⟩ := exists_block fun p => g (4 * (p / 1024) + p % 4) (16 * (p / 64 % 16) + p % 64 / 4)
  refine ⟨L, fun π u hu => ?_⟩
  have := h (64 * (16 * (π / 4) + u / 16) + (4 * (u % 16) + π % 4))
  unfold pbit at this
  rw [show (64 * (16 * (π / 4) + u / 16) + (4 * (u % 16) + π % 4)) / 64 = 16 * (π / 4) + u / 16 by omega,
    show (64 * (16 * (π / 4) + u / 16) + (4 * (u % 16) + π % 4)) % 64 = 4 * (u % 16) + π % 4 by omega]
    at this
  unfold plane
  rw [this]
  congr 2 <;> omega

theorem bits_of_testBit {L : ℕ → W} {π u m s : ℕ} (n : ℕ)
    (h : ∀ e < n, plane L (π + e) u = bit (m.testBit (s + e))) :
    bits L π n u = ((m / 2 ^ s % 2 ^ n : ℕ) : ℤ) := by
  induction n with
  | zero => simp [bits, Nat.mod_one]
  | succ n ih =>
    have := ih fun e he => h e (by omega)
    unfold bits at this ⊢
    rw [sum_range_succ, this, h n (by omega), Nat.mod_pow_succ, ← toNat_bit, Nat.toNat_testBit,
      Nat.div_div_eq_div_mul, ← pow_add]
    push_cast
    ring

def ranged (m e : ℕ) : Bool :=
  if e = 19 then decide (524288 ≤ m) else (if 524288 ≤ m then m - 523895 else m).testBit e

theorem exists_values (val : ℕ → ℕ → ℕ) (hv : ∀ m u, val m u ≤ 1048182)
    (h0 : ∀ u, val 0 u < 524288) : ∃ L : ℕ → W, ∀ u < 256, (∀ m, Z L m u = val m u) ∧
      loD L 0 u = (val 0 u % 1024 : ℕ) ∧ hiD L 0 u = (val 0 u / 1024 : ℕ) := by
  obtain ⟨L, h⟩ := exists_planes fun π u => ranged (val (π / 20) u) (π % 20)
  refine ⟨L, fun u hu => ?_⟩
  have hp : ∀ m, ∀ e < 20, plane L (20 * m + e) u = bit (ranged (val m u) e) := by
    intro m e he
    rw [h _ u hu, show (20 * m + e) / 20 = m by omega, show (20 * m + e) % 20 = e by omega]
  have top : plane L (20 * 0 + 19) u = 0 := by
    have := h0 u
    rw [hp 0 19 (by omega), ranged, if_pos rfl, decide_eq_false (by omega)]; rfl
  have low : ∀ e < 19, plane L (20 * 0 + e) u = bit ((val 0 u).testBit e) := by
    intro e he
    have := h0 u
    rw [hp 0 e (by omega), ranged, if_neg (by omega), if_neg (by omega)]
  refine ⟨fun m => ?_, ?_, ?_⟩
  · have hb := bits_of_testBit (L := L) (π := 20 * m) (u := u) (s := 0)
      (m := if 524288 ≤ val m u then val m u - 523895 else val m u) 19 fun e he => by
        rw [hp m e (by omega), ranged, if_neg (by omega), Nat.zero_add]
    have := hv m u
    rw [Z, hb, hp m 19 (by omega), ranged, if_pos rfl]
    by_cases hc : 524288 ≤ val m u
    · rw [if_pos hc, decide_eq_true hc, bit, if_pos rfl]; omega
    · rw [if_neg hc, decide_eq_false hc, bit, if_neg (by simp)]; omega
  · rw [loD, top, bits_of_testBit (m := val 0 u) (s := 0) 10 fun e he => by
      rw [low e (by omega), Nat.zero_add]]
    omega
  · have := h0 u
    rw [hiD, top, bits_of_testBit (L := L) (π := 20 * 0 + 10) (u := u) (m := val 0 u) (s := 10) 9
      fun e he => (congrArg (plane L · u) (Nat.add_assoc _ _ _)).trans (low (10 + e) (by omega))]
    omega

theorem exists_spare (r1 r2 : ℕ → ℤ) :
    ∃ L : ℕ → W, ∀ u < 256, c1 L u = r1 u % P ∧ c2 L u = r2 u % P := by
  have hr : ∀ r : ℤ, (r % P).toNat < 69201603452929 ∧ ((r % P).toNat : ℤ) = r % P := by
    intro r; rw [P_eq]; omega
  obtain ⟨L, h⟩ := exists_values (fun m u =>
    if m = 0 then (r1 u % P).toNat % 64 + 1024 * ((r2 u % P).toNat % 64)
    else if m = 1 then (r1 u % P).toNat % 67083712 / 64
    else if m = 2 then (r1 u % P).toNat / 67083712
    else if m = 3 then (r2 u % P).toNat % 67083712 / 64
    else (r2 u % P).toNat / 67083712)
    (fun m u => by have := (hr (r1 u)).1; have := (hr (r2 u)).1; split_ifs <;> omega)
    (fun u => by rw [if_pos rfl]; omega)
  refine ⟨L, fun u hu => ?_⟩
  obtain ⟨hz, hl, hh⟩ := h u hu
  have z1 := hz 1
  have z2 := hz 2
  have z3 := hz 3
  have z4 := hz 4
  rw [c1, c2, hl, hh, z1, z2, z3, z4, ← (hr (r1 u)).2, ← (hr (r2 u)).2, RX]
  simp only [Int.toNat_natCast, if_true, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero,
    if_false, Nat.reduceEqDiff]
  omega

theorem qHalf_dvd (π : ℕ) : qHalf π ∣ P := by
  unfold P
  by_cases h : π = 0
  · rw [h]; exact dvd_mul_right _ _
  · rw [show qHalf π = qHalf 1 by simp [qHalf, h]]; exact dvd_mul_left _ _

theorem exists_digest (l : InnerStmt) (a b : ℕ → ℕ → ℤ) (z : ℕ → ℕ → W)
    (hR : ∀ π < 2, ∀ i ∈ l.bm, ∀ t < 16, ∀ u < 256,
      l.R π i (37 + t) u = part (a i) t u % qHalf π ∧ l.R π i (53 + t) u = part (b i) t u % qHalf π) :
    ∃ T : ℕ → ℕ → W, (∀ j, 16 ≤ j → T j = z j) ∧ l.DigestRows T := by
  choose L hL using fun k => exists_spare
    (part (fun c => ∑ j ∈ l.bm, mulX 4096 (a j) (ofParts (digit (blk (z (l.slot j))))) c) k)
    (part (fun c => ∑ j ∈ l.bm, mulX 4096 (b j) (ofParts (digit (blk (z (l.slot j))))) c) k)
  refine ⟨fun j => if j < 16 then fun x => L j (x - 7168) else z j,
    fun j hj => if_neg (by omega), fun π hπ u hu => ?_⟩
  have hs : ∀ i, ¬ l.slot i < 16 := fun i => by unfold InnerStmt.slot; omega
  have hb : ∀ k, blk (fun x => L k (x - 7168)) = L k := fun k => funext fun x => by simp [blk]
  have key : ∀ (f : ℕ → ℕ → ℤ) (o : ℕ), (∀ i ∈ l.bm, ∀ t < 16, ∀ u < 256,
      l.R π i (o + t) u = part (f i) t u % qHalf π) → ∀ k < 16,
      ∑ j ∈ l.bm, ∑ i ∈ range 11, mulX 256 (turn (l.R π j) o k i) (digit (blk (z (l.slot j))) i) u ≡
        part (fun c => ∑ j ∈ l.bm, mulX 4096 (f j) (ofParts (digit (blk (z (l.slot j))))) c) k u % P
        [ZMOD qHalf π] := by
    intro f o hf k hk
    refine Int.ModEq.trans ?_ ((Int.mod_modEq _ _).of_dvd (qHalf_dvd π)).symm
    unfold part
    refine Int.ModEq.sum fun j hj => ?_
    rw [mulX_parts _ _ (fun i hi u => by
      unfold digit; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) (by omega),
      show (16 * u + k) % 16 = k by omega, show (16 * u + k) / 16 = u by omega]
    exact Int.ModEq.sum fun i hi => mulX_modEq hu
      (fun x hx => turn_modEq (hf j hj) hk (mem_range.1 hi) hx) fun _ _ => Int.ModEq.refl _
  simp only [if_neg (hs _)]
  constructor
  · intro k hk
    rw [if_pos hk, hb, (hL k u hu).1]
    exact key a 37 (fun i hi t ht u hu => (hR π hπ i hi t ht u hu).1) k hk
  · intro k hk
    rw [if_pos (by omega), hb, (hL k u hu).2]
    exact key b 53 (fun i hi t ht u hu => (hR π hπ i hi t ht u hu).2) k (by omega)

end Aggregate.Iop.Decode
