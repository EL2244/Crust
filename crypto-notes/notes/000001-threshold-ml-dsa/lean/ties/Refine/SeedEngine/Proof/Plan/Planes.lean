import Refine.SeedEngine.Proof.Plan.Calls
import Refine.SeedEngine.Proof.Fields
import Refine.SeedEngine.Proof.K
import Refine.SeedEngine.Proof.Fq
import Refine.SeedEngine.Proof.Terms.Math
/-! # Bits in K and planes of words -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof
open Common (Bytes)
variable {m planes count : ℕ} {ring : Ring} {d d' : store.Data} {v v' : Vec} {l l' : List U64} {x x' : List K}

/-! ## Bits in K -/
theorem sum_inE (m planes : ℕ) (f : ℕ → Bool) :
    ∑ c ∈ Finset.range planes, bitK (f c) * zeta m ^ c = inE m (Nat.ofBits fun c : Fin planes => f c) := by
  rw [inE, digits_eq _ (Nat.ofBits_lt_two_pow _)]
  exact Finset.sum_congr rfl fun c hc => by rw [Nat.testBit_ofBits_lt _ _ (Finset.mem_range.1 hc)]; rfl
theorem ofBits_lt (h : planes ≤ m) (f : Fin planes → Bool) : Nat.ofBits f < 2 ^ m :=
  (Nat.ofBits_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by norm_num) h)
/-- Sums of powers of the image of z under the degree fix their bits. -/
theorem sum_inj (h : Degree m) (h2 : planes ≤ m) {f g : ℕ → Bool}
    (e : ∑ c ∈ Finset.range planes, bitK (f c) * zeta m ^ c = ∑ c ∈ Finset.range planes, bitK (g c) * zeta m ^ c) :
    ∀ c < planes, f c = g c := by
  rw [sum_inE, sum_inE] at e
  intro c hc
  have := congrArg (·.testBit c) (inE_inj h (ofBits_lt h2 _) (ofBits_lt h2 _) e)
  simpa only [Nat.testBit_ofBits_lt _ _ hc] using this
/-- pr reads the first coefficient. -/
theorem pr_first (h : Degree m) (h1 : 1 ≤ planes) (h2 : planes ≤ m) (f : ℕ → Bool) :
    pr m (∑ c ∈ Finset.range planes, bitK (f c) * zeta m ^ c) = f 0 := by
  rw [sum_inE, pr_inE h (ofBits_lt h2 _), Nat.testBit_ofBits_lt _ _ h1]
theorem pr_bitK (h : Degree m) (b : Bool) : pr m (bitK b) = b := by
  simpa using pr_first h le_rfl (by have := h.bounds; omega) fun _ => b

end Refine.SeedEngine.Batch.Proof
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {m planes count : ℕ} {ring : Ring} {d d' : store.Data} {v v' : Vec} {l l' : List U64} {x x' : List K}

/-! ## Planes -/
theorem Planes.words (h : Planes m planes count l x) : l.length = planes * ((count + 63) / 64) := h.1
/-- With all m planes, the values are the lanes, and the lanes past count are zero. -/
theorem Planes.lanes (h : Planes m m count l x) : x = (List.range count).map (lane m ((count + 63) / 64) l) := h.2.2
theorem Planes.lane_past (h : Planes m m count l x) {i : ℕ} (h1 : count ≤ i) (h2 : i < 64 * ((count + 63) / 64)) :
    lane m ((count + 63) / 64) l i = 0 := by
  exact Finset.sum_eq_zero fun c hc => by rw [h.2.1 c (Finset.mem_range.1 hc) i h1 h2]; simp
theorem Planes.lane_getD (h : Planes m m count l x) {i : ℕ} (h2 : i < 64 * ((count + 63) / 64)) :
    lane m ((count + 63) / 64) l i = x.getD i 0 := by
  by_cases c : i < count
  · rw [h.lanes]; simp [List.getD_eq_getElem?_getD, c]
  · rw [h.lane_past (by omega) h2, List.getD_eq_default _ _ (by rw [h.length]; omega)]
theorem Planes.of_lanes (hm : Degree m) (hl : l.length = m * ((count + 63) / 64)) (hx : x.length = count)
    (h : ∀ i < 64 * ((count + 63) / 64), lane m ((count + 63) / 64) l i = x.getD i 0) : Planes m m count l x := by
  refine ⟨hl, fun c hc i h1 h2 => ?_, List.ext_getElem (by simp [hx]) fun i a b => ?_⟩
  · have e := h i h2
    rw [List.getD_eq_default _ _ (by omega)] at e
    exact sum_inj hm le_rfl (f := fun c => bit l (64 * (c * ((count + 63) / 64)) + i)) (g := fun _ => false) (e.trans (by simp)) c hc
  · have e := h i (by omega)
    rw [List.getD_eq_getElem _ _ a] at e
    rw [← e, List.getElem_map, List.getElem_range]; rfl
theorem Planes.bits (h : Planes m 1 count l x) : x = (List.range count).map fun i => bitK (bit l i) := by
  rw [h.eq]; exact List.map_congr_left fun i _ => pt_one ..
/-- One plane holds the bits of a number under 2^count. -/
theorem planes_one : Planes m 1 count l x ↔ l.length = (count + 63) / 64 ∧ wide l < 2 ^ count ∧ Vec.k x = bitsOf count (wide l) := by
  refine ⟨fun h => ⟨by simpa using h.1, Nat.lt_pow_two_of_testBit _ fun i hi => h.high hi, congrArg Vec.k h.bits⟩, fun ⟨a, b, c⟩ => ?_⟩
  refine ⟨by simpa using a, fun e he i h1 _ => ?_, (Vec.k.inj c).trans (List.map_congr_left fun i _ => (pt_one ..).symm)⟩
  exact Nat.testBit_lt_two_pow (b.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
theorem Planes.zero (m planes count : ℕ) :
    Planes m planes count (List.replicate (planes * ((count + 63) / 64)) 0#u64) (List.replicate count 0) := by
  exact planes_zero
theorem Planes.xor (h : Planes m planes count l x) (h' : Planes m planes count l' x') :
    Planes m planes count (List.zipWith (· ^^^ ·) l l') (List.zipWith (· + ·) x x') := by
  have e : l.length = l'.length := h.1.trans h'.1.symm
  exact planes_xor h h' (by simp [e]) fun i => by rw [bit, wide_xor e, Nat.testBit_xor]; rfl
theorem Planes.inj (hm : Degree m) (hp : planes ≤ m) (h : Planes m planes count l x) (h' : Planes m planes count l' x) : l = l' := by
  refine ext_bits (h.1.trans h'.1.symm) fun t ht => ?_
  rw [h.words] at ht
  obtain ⟨w, hw⟩ : ∃ w, w = (count + 63) / 64 := ⟨_, rfl⟩
  rw [← hw] at ht
  have w0 : 0 < 64 * w := by rcases Nat.eq_zero_or_pos w with rfl | _ <;> omega
  have hc : t / (64 * w) < planes := (Nat.div_lt_iff_lt_mul w0).2 (by nlinarith)
  have hi := Nat.mod_lt t w0
  have et : 64 * (t / (64 * w) * w) + t % (64 * w) = t := by
    have := Nat.div_add_mod t (64 * w); nlinarith
  rw [← et]
  generalize t / (64 * w) = c at *
  generalize t % (64 * w) = i at *
  subst hw
  by_cases a : i < count
  · have e := List.map_inj_left.1 (h.eq.symm.trans h'.eq) i (List.mem_range.2 a)
    exact sum_inj hm hp (f := fun c => bit l (64 * (c * ((count + 63) / 64)) + i))
      (g := fun c => bit l' (64 * (c * ((count + 63) / 64)) + i)) e c hc
  · rw [h.2.1 c hc i (by omega) hi, h'.2.1 c hc i (by omega) hi]
theorem ofDigits_bits (c n : ℕ) : Nat.ofDigits 2 ((List.range c).map fun i => (n.testBit i).toNat) = n % 2 ^ c := by
  induction c with
  | zero => simp [Nat.mod_one]
  | succ c ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Nat.mod_pow_succ]
    simp [Nat.toNat_testBit]
/-- The bytes of the first plane, as put_bits writes them. -/
theorem Planes.encode (hm : Degree m) (h1 : 1 ≤ planes) (h2 : planes ≤ m) (h : Planes m planes count l x) :
    encode m .Bit (.k x) = le ((count + 7) / 8) (wide l) := by
  have e : x.map (fun y => (pr m y).toNat) = (List.range count).map fun i => ((wide l).testBit i).toNat := by
    rw [h.eq, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have := pr_first hm h1 h2 fun c => bit l (64 * (c * ((count + 63) / 64)) + i)
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at this
    exact congrArg Bool.toNat this
  simp only [Batch.encode, Vec.ks, e, pack, pow_one, ofDigits_bits, List.length_map, List.length_range, Nat.mul_one]
  rw [← Naming.le_mod_pow _ (wide l)]
  congr 1
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases a : i < count
  · simp [a, show i < 8 * ((count + 7) / 8) by omega]
  · by_cases b : i < 8 * ((count + 7) / 8)
    · have := h.2.1 0 h1 i (by omega) (by omega)
      simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, bit] at this
      simp [this]
    · simp [a, b]

end Refine.SeedEngine.Batch
