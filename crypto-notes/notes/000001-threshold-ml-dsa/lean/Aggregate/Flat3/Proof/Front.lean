import Aggregate.Flat3.Proof.Bool
import Aggregate.Flat3.Proof.Fields
import Aggregate.Inner.Proof.Verifier.Samples
open Aggregate.Flat.DigestRing Aggregate.Iop Aggregate.Iop.Fields

/-! # Category 3: the join over the list of tables -/

noncomputable section
namespace Aggregate.Flat3
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner Aggregate.Iop.Inner.Sum Aggregate.Iop.Inner.BoolProof Aggregate.Flat
open Aggregate.Flat.Boolean (chance_two)
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Iop.Fields (K E4)

variable {y : Sys}

theorem slot_bit (a : Tab K) (j : ℕ) {i : ℕ} (hi : i < 2 ^ 13) (b : Fin 64) :
    (wb (y.slot a j) i b : E4) = bitE Fields.β (a (j / 2 ^ y.lo) (j % 2 ^ y.lo + 2 ^ y.lo * i)) b := by
  rw [bitE, wb, Sys.slot, if_pos hi, BitVec.getLsbD_ofNat, testBit_word]
  simp [Chi.bit]

/-- The claim that the second tree leaves speaks of the bits of the slots. -/
theorem holds_iff (hl : y.lo ≤ y.n) (a : Tab K) (zo q : ℕ → E4) (v : E4) :
    PointClaim.Holds Fields.β y.group ⟨drop y.lo zo, drop 13 q, cat y.lo zo q, v⟩ a ↔ zh y.n (y.slot a) zo q = v :=
  Zero.holds_slot rfl hl a (fun _ _ h => if_pos h) zo q v

theorem word_slot (a : Tab K) (j : ℕ) {i : ℕ} (hi : i < 2 ^ 13) :
    algebraMap K E4 (Fields.word (y.slot a j i).toNat) = algebraMap K E4 (a (j / 2 ^ y.lo) (j % 2 ^ y.lo + 2 ^ y.lo * i)) := by
  rw [← word_bits, word_sum Fields.β β_apply, ← Fin.sum_univ_eq_sum_range (fun b =>
    algebraMap K E4 (Fields.word (2 ^ b)) * if (y.slot a j i).getLsbD b then 1 else 0)]
  exact sum_congr rfl fun b _ => by rw [← slot_bit _ _ hi, Flat.Boolean.word_pow b.2, map_pow, wb, Chi.bit]

/-- The value of the sample on a table. -/
def valueAt (n : ℕ) (y : Sys) (a : Tab K) (d : Fin (n + 13) → E4) : E4 := ∑ i ∈ range (2 ^ 13),
  eqv 13 (drop n (point d)) i * ∑ j ∈ range (2 ^ n), eqv n (point d) j * algebraMap K E4 (Fields.word (y.slot a j i).toNat)

theorem chance_value {n : ℕ} (hn : n = y.n) (hl : y.lo ≤ y.n) {s : ℕ} (hs : s + y.spare ≤ 2 ^ y.n) {f a a' : Tab K} (ha : a ∈ y.near s f)
    (ha' : a' ∈ y.near s f) (hne : a ≠ a') :
    Compressed.chance {d | valueAt n y a d = valueAt n y a' d} ≤ ((n + 13 : ℕ) : ℚ) / Fintype.card E4 := by
  subst hn
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hc
  have inside : c < y.cols s ∧ k < 2 ^ (y.lo + 13) := by
    by_contra hn
    have : c ∉ range (y.cols s) ∨ 2 ^ y.group.logMsg ≤ k := by
      rw [mem_range]; show _ ∨ 2 ^ (y.lo + 13) ≤ k; omega
    exact hk ((ha.1 c k this).trans (ha'.1 c k this).symm)
  obtain ⟨hi, e⟩ : ∃ hi, y.n = y.lo + hi := ⟨y.n - y.lo, by omega⟩
  have p0 : 0 < 2 ^ y.lo := by positivity
  have c1 : c < 2 ^ hi := inside.1.trans_le (by
    rw [Sys.cols, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul p0, Nat.succ_mul, ← pow_add, add_comm hi, ← e]; omega)
  have m := Nat.mod_lt k p0
  have i1 : k / 2 ^ y.lo < 2 ^ 13 := by rw [Nat.div_lt_iff_lt_mul p0, ← pow_add, add_comm]; exact inside.2
  have j1 : 2 ^ y.lo * c + k % 2 ^ y.lo < 2 ^ y.n := by
    rw [e, pow_add]; nlinarith [Nat.mul_le_mul_left (2 ^ y.lo) (Nat.succ_le_of_lt c1)]
  let T (x : ℕ) : E4 := algebraMap K E4 (Fields.word (y.slot a (x % 2 ^ y.n) (x / 2 ^ y.n)).toNat) -
    algebraMap K E4 (Fields.word (y.slot a' (x % 2 ^ y.n) (x / 2 ^ y.n)).toNat)
  refine le_trans (chance_mono fun d hd => ?_) (chance_table (k := y.n + 13) T
    (x := 2 ^ y.n * (k / 2 ^ y.lo) + (2 ^ y.lo * c + k % 2 ^ y.lo)) (by
      rw [pow_add]; nlinarith [Nat.mul_le_mul_left (2 ^ y.n) (Nat.succ_le_of_lt i1)]) ?_)
  · rw [Set.mem_setOf_eq, sum_eqv_add, ← sub_eq_zero.2 (show valueAt _ y a d = valueAt _ y a' d from hd), valueAt, valueAt,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    simp only [T, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div (show 0 < 2 ^ y.n by positivity),
      Nat.div_eq_of_lt hj, add_zero]
    show eqv y.n (point d) j * eqv 13 (drop y.n (point d)) i * _ = _
    ring
  · simp only [T, Nat.mul_add_mod, Nat.mod_eq_of_lt j1, Nat.mul_add_div (show 0 < 2 ^ y.n by positivity),
      Nat.div_eq_of_lt j1, add_zero, word_slot _ _ i1, Nat.mul_add_div p0, Nat.div_eq_of_lt m, Nat.mod_mod,
      Nat.mod_add_div, sub_ne_zero]
    exact fun e => hk ((algebraMap K E4).injective e)

theorem front_of (ring : DigestRingSound) : FrontSound := by
  intro S y f ⟨hS, hn, hl, hsl⟩ hL hW
  have hA := nine_ok
  have hB := five_ok
  have eA := nine_small
  have eB := five_small
  obtain ⟨-, -, -, -, n10, hs⟩ := sizes hS
  have hfin : (y.near S.s f).Finite := Set.finite_of_encard_le_coe (k := 2 ^ 20) (by exact_mod_cast hL)
  have hcard : hfin.toFinset.card ≤ 2 ^ 20 := by
    rw [hfin.encard_eq_coe_toFinset_card] at hL; exact_mod_cast hL
  let Bad (c : Carried) : Prop := ∃ a ∈ y.near S.s f, OnBlock S.n c.planes (y.slot a) ∧ OnBlock S.n c.mu (y.slot a) ∧
    Sampled S.n c.point c.value (y.slot a) ∧ ∀ j < S.s, circuit.check (y.slot a j)
  refine Doomed.bind (R := Bad) (fun c hc => ?_) ?_
  · refine (Doomed.list hfin.toFinset (fun _ => κ₀) (fun a => True' S.toPub (y.slot a) y.lo) fun a ha =>
      second_doomed S.toPub _ n10 hs (fun _ _ h => if_neg (not_lt.2 h)) _ c fun h => hc ⟨a, hfin.mem_toFinset.1 ha, h⟩).mono
      ?_ fun o ⟨a, ha, h⟩ => ⟨a, hfin.mem_toFinset.2 ha, fun zo q e1 e2 e3 => ?_⟩
    · rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (hfin.toFinset.card : ℝ) ≤ 2 ^ 20 := by exact_mod_cast hcard
      push_cast
      nlinarith
    · obtain ⟨a1, a2, a3, a4⟩ := o
      obtain rfl : a1 = _ := e1
      obtain rfl : a2 = _ := e2
      obtain rfl : a3 = _ := e3
      exact hn ▸ (holds_iff hl a zo q a4).1 h
  unfold first
  have hs' : S.s + y.spare ≤ 2 ^ y.n := hsl ▸ hn ▸ hS.2.2
  refine doomed_draw_of _ ((chance_pair_le _ (L := 2 ^ 20) (by exact_mod_cast hL) (valueAt S.n y) (by positivity)
    fun a ha a' ha' hne => chance_value hn hl hs' ha ha' hne).trans ?_) fun d hd v => ?_
  · refine le_trans ?_ (small (2 ^ 40 * 23))
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : (2 ^ 20).choose 2 ≤ 2 ^ 40 := (Nat.choose_le_pow _ _).trans_eq (by norm_num)
    exact_mod_cast Nat.mul_le_mul this (show S.n + 13 ≤ 23 from Nat.add_le_add_right n10 13)
  by_cases hv : ∃ a ∈ y.near S.s f, valueAt S.n y a d = v
  swap
  · exact all_bind _ fun _ => all_bind _ fun _ ⟨a, ha, h⟩ => hv ⟨a, ha, h.2.2.1⟩
  obtain ⟨a, ha, rfl⟩ := hv
  have only : ∀ a' ∈ y.near S.s f, Sampled S.n (point d) (valueAt S.n y a d) (y.slot a') → a' = a := fun a' ha' e =>
    by_contra fun hne => hd ⟨a', ha', a, ha, hne, e⟩
  by_cases h1 : (∃ j < S.s, ¬ S.Ring j (y.slot a j)) ∨ ¬ S.Opens (y.slot a)
  · have pass : Iop.pass 11 = 1 / 2 ^ 11 := by norm_num [Iop.pass, eighths]
    refine Doomed.bind (fun o ho => (link_sound nine five hS hA hB le_rfl o (y.slot a) (by_contra fun e => ho fun b => (e b).elim)
      fun e => ho fun _ => e).map fun l ⟨a', ha', h⟩ => by
        dsimp only at h
        exact only a' ha' h.2.2.1 ▸ h.1)
      ((ring nine five S (y.slot a) (1 / 2 ^ 203) 11 0 none hA hB hS (by norm_num) (by norm_num) (by simp)
        (by rw [passing, Option.elim]; linarith [show (2 : ℚ) * (1 / 2 ^ 206) ≤ 1 / 2 ^ 203 by norm_num])
        (by linarith [show (2 : ℚ) * (1 / 2 ^ 204) ≤ 1 / 2 ^ 203 by norm_num]) h1).2
        (by rw [pass]; linarith [show (18 : ℚ) * (1 / 2 ^ 206) * (1 / 2 ^ 11) ≤ 1 / 2 ^ 203 by norm_num])
        (by rw [pass]; linarith [show (4095 : ℚ) * (1 / 2 ^ 204) * (1 / 2 ^ 11) ≤ 1 / 2 ^ 203 by norm_num]))
  push Not at h1
  by_cases h2 : ∀ j < S.s, circuit.check (y.slot a j)
  swap
  · exact all_bind _ fun _ => all_bind _ fun _ ⟨a', ha', h⟩ => by
      dsimp only at h
      exact h2 (only a' ha' h.2.2.1 ▸ h.2.2.2)
  obtain ⟨j, hj, hm⟩ : ∃ j < S.s, ¬ S.Mu j (y.slot a j) := by
    by_contra hm
    push Not at hm
    exact hW a ha ⟨fun j hj => ⟨h2 j hj, hm j hj, h1.1 j hj⟩, h1.2⟩
  refine all_bind _ fun o => (link_last nine five o (R := fun l => OnBlock S.n l (y.slot a))
    ((chance_mu S.toPub hs _ hj hm).trans ?_)).map fun l ⟨a', ha', h⟩ => by
      dsimp only at h
      exact only a' ha' h.2.2.1 ▸ h.2.1
  rw [← add_div]
  exact_mod_cast small (S.n + 4) (by omega)

theorem Proof.frontSound : FrontSound := front_of digestRingSound
theorem Proof.frontShaped : FrontShaped := fun S lo h => ⟨follows_draw (els_uniform _) fun _ => follows_send el_onto fun _ =>
  follows_bind (fun o => follows_map (follows_link nine five h o) _) (follows_ringOne nine five S 11 none),
  follows_second _ lo⟩

end Aggregate.Flat3
