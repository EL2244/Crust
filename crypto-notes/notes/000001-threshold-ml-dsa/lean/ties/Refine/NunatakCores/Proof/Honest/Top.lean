import Refine.NunatakCores.Proof.Honest.Base
import Refine.SeedEngine.Proof.Bundle.Read
/-! # The top -/
noncomputable section
namespace Refine.NunatakCores.Proof.Honest
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ntt intt multiplyNTT)
open Refine.Mldsa (rq read)
open Sign (Of pr_add of_zero pr_zero)

/-- A bit as an element of the field with two elements. -/
def two (b : Bool) : ZMod 2 := b.toNat
theorem two_xor (a b : Bool) : two (a ^^ b) = two a + two b := by cases a <;> cases b <;> decide
theorem two_inj {a b : Bool} (h : two a = two b) : a = b := by revert h; cases a <;> cases b <;> decide
theorem sign_two (P : Pads) (l : ℕ) : (P.sign l : ZMod 2) = 1 := by unfold Pads.sign; split <;> decide

theorem fold_bits (f : ℕ → ℕ) (b : ℕ) : ∀ (L : List ℕ) (x : ℕ),
    two ((L.foldl (fun x l => x ^^^ f l) x).testBit b) = two (x.testBit b) + (L.map fun l => two ((f l).testBit b)).sum
  | [], _ => by simp
  | l :: L, x => by rw [List.foldl_cons, fold_bits f b L, Nat.testBit_xor, two_xor, List.map_cons, List.sum_cons, add_assoc]
theorem fold_xor (n b : ℕ) : ∀ (L : List Bytes) (x : Bytes), x.length = n → (∀ y ∈ L, y.length = n) →
    (L.foldl xorBytes x).length = n ∧ two ((number (L.foldl xorBytes x)).testBit b) =
      two ((number x).testBit b) + (L.map fun y => two ((number y).testBit b)).sum
  | [], _, hx, _ => by simp [hx]
  | y :: L, x, hx, h => by
    have hy := h y (by simp)
    obtain ⟨h1, h2⟩ := fold_xor n b L (xorBytes x y) (by simp [xorBytes, hx, hy]) fun z hz => h z (by simp [hz])
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, Batch.Proof.Codes.number_xor (hx.trans hy.symm), Nat.testBit_xor, two_xor, List.map_cons, List.sum_cons, add_assoc]

/-- The sum of messages of bits. -/
theorem sum_bits {S P} (h : Paired S P) (label : String) (i n : ℕ) (x : ℕ → ℕ) (y : ℕ)
    (hy : ∀ b < 8 * n, two (y.testBit b) = ∑ j ∈ members S, two ((x j).testBit b)) :
    ((listed S).map fun j => (P j).bits label i n (x j)).foldl xorBytes (List.replicate n 0) = le n y := by
  have len : ∀ z ∈ (listed S).map fun j => (P j).bits label i n (x j), z.length = n := fun z hz => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    simp [Pads.bits]
  have l := (fold_xor n 0 _ (List.replicate n 0) (by simp) len).1
  have pow : 256 ^ n = 2 ^ (8 * n) := by rw [pow_mul]; rfl
  rw [← Batch.Proof.Codes.le_number (List.foldl _ _ _), ← Batch.Proof.Codes.le_number (le n y), l, le_length]
  refine congrArg (le n) (Nat.eq_of_testBit_eq fun b => ?_)
  by_cases hb : b < 8 * n
  swap
  · have big : ∀ z : Bytes, z.length = n → (number z).testBit b = false := fun z hz =>
      Nat.testBit_lt_two_pow ((number_lt z).trans_le (by rw [hz, pow]; exact Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [big _ l, big _ (le_length ..)]
  have low (v : ℕ) : (number (le n v)).testBit b = v.testBit b := by rw [number_le, pow, Nat.testBit_mod_two_pow]; simp [hb]
  have zero : number (List.replicate n (0 : Fin 256)) = 0 := by simpa [number] using number_zeros [] n
  refine two_inj ?_
  rw [(fold_xor n b _ _ (by simp) len).2, low, hy b hb, zero, Nat.zero_testBit, List.map_map, sum_listed]
  have c := cancel h (fun j l => two ((number (read ((P j).tape label i l) 0 n)).testBit b)) fun j hj l hl => by rw [h.tape j hj l hl]
  rw [show two false = 0 from rfl, zero_add, ← add_zero (∑ j ∈ members S, two ((x j).testBit b)), ← c, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp, Pads.bits, low, fold_bits, sign_two, one_mul]

theorem Of.mul {m x y} (h : Degree m) (hx : Of m x) (hy : Of m y) : Of m (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, -, rfl⟩ := hy
  exact ⟨_, Rings.mulE_lt h ha b, Rings.inE_mulE h a b⟩
theorem Of.sub {m x y} (hx : Of m x) (hy : Of m y) : Of m (x - y) := by rw [CharTwo.sub_eq_add]; exact hx.add hy
theorem Of.inv {m x} (h : Degree m) (hx : Of m x) : Of m (Ring.inverse x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨c, hc, e⟩ := Rings.inverse_inE h ha
  exact ⟨c, hc, e.symm⟩
theorem of_one {m} (h : Degree m) : Of m 1 := ⟨1, by rcases h with rfl | rfl | rfl <;> norm_num, by simp [inE, digits, Finset.sum_filter]⟩
theorem of_lane (m w : ℕ) (l : List U64) (i : ℕ) : Of m (lane m w l i) := by
  refine ⟨Nat.ofBits fun c : Fin m => bit l (64 * (c * w) + i), Nat.ofBits_lt_two_pow _, ?_⟩
  rw [inE, digits_eq _ (Nat.ofBits_lt_two_pow _)]
  exact Finset.sum_congr rfl fun c hc => by rw [Nat.testBit_ofBits_lt _ _ (Finset.mem_range.1 hc)]
theorem of_weight {m S j : ℕ} {z : K} (h : Degree m) (hz : Of m z) (hS : ∀ l ∈ members S, l + 1 < 2 ^ m) (hj : j ∈ members S) :
    Of m (weight (pointE m) z S j) := by
  have pt : ∀ l ∈ members S, Of m (pointE m l) := fun l hl => ⟨l + 1, hS l hl, rfl⟩
  refine Finset.prod_induction _ (Of m) (fun _ _ => Of.mul h) (of_one h) fun l hl => ?_
  have := pt l (Finset.mem_of_mem_erase hl)
  exact Of.mul h (Of.sub hz this) (Of.inv h (Of.sub (pt j hj) this))
theorem pr_sum {m : ℕ} (h : Degree m) (s : Finset ℕ) (y : ℕ → K) (hy : ∀ j ∈ s, Of m (y j)) :
    Of m (∑ j ∈ s, y j) ∧ two (pr m (∑ j ∈ s, y j)) = ∑ j ∈ s, two (pr m (y j)) := by
  induction s using Finset.induction_on with
  | empty => simp [of_zero, pr_zero h, two]
  | insert a s ha ih =>
    obtain ⟨i1, i2⟩ := ih fun j hj => hy j (by simp [hj])
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pr_add h (hy a (by simp)) i1, two_xor, i2]
    exact ⟨(hy a (by simp)).add i1, rfl⟩

theorem _root_.Refine.NunatakCores.Team.lt {g S sh layer} (h : Team g S sh layer) {j : ℕ} (hj : j ∈ members S) : j < g.profile.n.val := by
  by_contra c
  have := Nat.testBit_lt_two_pow (h.signers.2.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))
  simp [(mem_members.1 hj).2] at this

theorem top_sum {g S sh layer} (h : Team g S sh layer) (d : Bytes) (a : ℕ → items.Attempt) :
    ((listed S).map fun j => topMessage (sh j) (layer j) S d (a j)).foldl xorBytes (List.replicate 768 0) =
      le 768 (Nat.ofBits fun b : Fin 6144 => pr (deg g.profile) (sharedDigit g.profile S a b)) := by
  obtain ⟨dg, big⟩ := h.row.degree
  have sl := h.row.slots_le
  refine sum_bits (h.paired d) _ 0 768 _ _ fun b hb => ?_
  have hb : b < 6144 := hb
  have slot : Of (deg g.profile) (slotE g.profile (slotOf g.profile (block g.profile) (b % 1536 % block g.profile))) := by
    have := h.row.slotOf_lt (.inr rfl) (b % 1536 % block g.profile)
    unfold slotE
    split
    · exact of_zero _
    · exact ⟨_, by omega, rfl⟩
  rw [Nat.testBit_ofBits_lt _ _ hb, sharedDigit, atE, (pr_sum dg _ _ fun j hj => Of.mul dg
    (of_weight dg slot (fun l hl => by have := h.lt hl; omega) hj) (of_lane ..)).2]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [topBits, Nat.testBit_ofBits_lt _ _ hb, (h.own j hj).1, (h.own j hj).2]

end Refine.NunatakCores.Proof.Honest
