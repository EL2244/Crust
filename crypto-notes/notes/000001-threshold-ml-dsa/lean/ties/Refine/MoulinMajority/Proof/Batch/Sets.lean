import Refine.MoulinMajority.Proof.Batch.CoinModel
import Refine.MoulinMajority.Proof.Batch.HotMath
import Refine.MoulinMajority.Proof.Batch.Tools
import Rust.MoulinMajority.Funs.Coins
open Moulin
/-! # The sets of top bits: the pairs that each step joins, and the one-hot map -/
noncomputable section
namespace Refine.Moulin
open Rust
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Circ Refine.Moulin.Hot

@[step] theorem top_bits_spec : dist.TOP_BITS ⦃ r => r.val = 7 ⦄ := by
  unfold dist.TOP_BITS dist.CANDIDATE_BITS dist.CELL_LOG; step*
theorem shift_one (i : Usize) (hi : i.val ≤ 7) : (1#usize <<< i : Result Usize) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  have : i.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨b, hb, _⟩
  have : 2 ^ i.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) hi
  rw [hb, Nat.one_shiftLeft, Nat.mod_eq_of_lt (by scalar_tac)]
@[step] theorem sets_spec : coins.SETS ⦃ r => r.val = 128 ⦄ := by
  unfold coins.SETS
  step as ⟨i, hi⟩
  exact spec_mono (shift_one i (by omega)) fun r e => by rw [e, hi]; rfl

/-- The products of all sets of seven bits become the bits that name one value. -/
theorem one_hot_spec (x : Slice U64) (a : ℕ → Fp) (h : Fps x.val 128 a) : coins.one_hot x ⦃ r =>
    Fps r.val 128 fun j => ∑ s ∈ range 128 with s &&& j = j, (-1 : Fp) ^ Nonce.pop (s ^^^ j) 7 * a s ⦄ := by
  unfold coins.one_hot coins.one_hot_loop
  step as ⟨i, hi⟩; step as ⟨i1, h1⟩; step as ⟨n, hn⟩
  have hn' : n.val = 896 := by rw [hn, hi, h1]
  refine span_loop _ (fun k (s : Slice U64) => Fps s.val 128 fun j => if j < k % 128 then hotStage a (k / 128 + 1) j else hotStage a (k / 128) j)
    _ _ _ _ (by simp) (h.congr fun j hj => by simp [hot_zero a hj]) (fun k it it' s _ hk e hs => ?_) fun it it' s e hs => ?_
  · have len := hs.1
    have ht : k.val / 128 < 7 := by omega
    have hj : k.val % 128 < 128 := by omega
    obtain ⟨b1, b2⟩ := bit_facts _ ht _ hj
    have next : ∀ {l : List U64}, (Fps l 128 fun j => if j < k.val % 128 + 1 then hotStage a (k.val / 128 + 1) j else hotStage a (k.val / 128) j) →
        Fps l 128 fun j => if j < (k.val + 1) % 128 then hotStage a ((k.val + 1) / 128 + 1) j else hotStage a ((k.val + 1) / 128) j := fun h =>
      h.congr fun j hj => by
        by_cases c : k.val % 128 = 127
        · rw [if_pos (by omega), if_neg (by omega), show (k.val + 1) / 128 = k.val / 128 + 1 by omega]
        · rw [show (k.val + 1) / 128 = k.val / 128 by omega, show (k.val + 1) % 128 = k.val % 128 + 1 by omega]
    unfold coins.one_hot_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨p, hp⟩; step as ⟨t, ht'⟩
    have et : t.val = k.val / 128 := by rw [ht', hp]
    refine spec_bind (shift_one t (by omega)) fun bit hb => ?_
    step as ⟨p', hp'⟩; step as ⟨u, hu⟩
    have eu : u.val = k.val % 128 := by rw [hu, hp']
    step as ⟨z, hz, _⟩
    split
    · next c =>
      have c : k.val % 128 &&& 2 ^ (k.val / 128) = 0 := by rw [← et, ← hb, ← eu, ← UScalar.val_and, ← hz, c]; rfl
      refine spec_bind (fps_slice hs u (by omega)) fun f hf => ?_
      step as ⟨o, ho, _⟩
      have eo : o.val = k.val % 128 ||| 2 ^ (k.val / 128) := by rw [ho, UScalar.val_or, hb, eu, et]
      refine spec_bind (fps_slice hs o (by omega)) fun g hg => ?_
      have same : hotStage a (k.val / 128 + 1) o.val = hotStage a (k.val / 128) o.val := by rw [eo, hot_step a ht b1, if_neg b2]
      simp only [same, ite_self] at hg
      simp only [eu, lt_self_iff_false, if_false] at hf
      refine spec_bind (sub_spec _ _ _ _ hf hg) fun w hw => ?_
      step as ⟨s', hs'⟩
      refine ⟨_, rfl, next ?_⟩
      rw [hs', Slice.set_val_eq]
      refine hs.put ?_ fun j _ c' => ?_
      · rw [eu, if_pos (by omega), hot_step a ht hj, if_pos c, ← eo]; exact hw
      · simp only [show j < k.val % 128 + 1 ↔ j < k.val % 128 by omega]
    · next c =>
      have c : k.val % 128 &&& 2 ^ (k.val / 128) ≠ 0 := fun c' => c (UScalar.eq_of_val_eq (by rw [hz, UScalar.val_and, hb, eu, et, c']; rfl))
      refine (spec_ok _).2 ⟨_, rfl, next (hs.congr fun j _ => ?_)⟩
      by_cases c' : j = k.val % 128
      · rw [if_neg (by omega), if_pos (by omega), c', hot_step a ht hj, if_neg c]
      · simp only [show j < k.val % 128 + 1 ↔ j < k.val % 128 by omega]
  · unfold coins.one_hot_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hs.congr fun j hj => ?_⟩
    rw [hn', if_neg (by omega)]; exact hot_all a hj

/-- The pairs that a list of arrays holds. -/
def pairsIn (l : List (Array Usize 2#usize)) : List (ℕ × ℕ) := l.map fun x => ((x.val.getD 0 0#usize).val, (x.val.getD 1 0#usize).val)
def subsetsUpTo (a n : ℕ) : List ℕ := (List.range n).filter fun x => 0 < x ∧ x &&& a = x
theorem subsetsUpTo_succ (a n : ℕ) : subsetsUpTo a (n + 1) = subsetsUpTo a n ++ if 0 < n ∧ n &&& a = n then [n] else [] := by
  rw [subsetsUpTo, List.range_succ, List.filter_append, subsetsUpTo]
  by_cases c : 0 < n ∧ n &&& a = n <;> simp [c]
theorem subsetsUpTo_le (a n : ℕ) : (subsetsUpTo a n).length ≤ n := (List.length_filter_le ..).trans (by simp)
theorem inner_subsets (b x e : Usize) (out : alloc.vec.Vec (Array Usize 2#usize)) (he : 1 ≤ e.val) (room : out.val.length + e.val ≤ 2 ^ 31) :
    coins.subsets_loop0_loop0 ⟨1#usize, e⟩ b out x ⦃ r => pairsIn r.val = pairsIn out.val ++ (subsetsUpTo b.val e.val).map (x.val, ·) ⦄ := by
  unfold coins.subsets_loop0_loop0
  refine span_loop _ (fun k (s : alloc.vec.Vec _) => pairsIn s.val = pairsIn out.val ++ (subsetsUpTo b.val k).map (x.val, ·)) _ _ _ _
    (by simpa using he) (by simp [subsetsUpTo]) (fun y it it' s h1 hy en hs => ?_) fun it it' s en hs => ?_
  · have len : s.val.length ≤ out.val.length + y.val := by
      have := congrArg List.length hs; have := subsetsUpTo_le b.val y.val
      simp only [pairsIn, List.length_map, List.length_append] at *; omega
    have h1 : 0 < y.val := h1
    unfold coins.subsets_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨i, hi, _⟩
    split
    · next c =>
      have c : y.val &&& b.val = y.val := by rw [← UScalar.val_and, ← hi, c]
      step as ⟨o, ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [subsetsUpTo_succ, if_pos ⟨h1, c⟩, ho, pairsIn, List.map_append, ← pairsIn, hs]; simp [Array.make]
    · next c =>
      have c : ¬ y.val &&& b.val = y.val := fun c' => c (UScalar.eq_of_val_eq (by rw [hi, UScalar.val_and, c']))
      exact (spec_ok _).2 ⟨_, rfl, by rw [subsetsUpTo_succ, if_neg (by simp [c]), List.append_nil]; exact hs⟩
  · unfold coins.subsets_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem subsets_spec (a b : Usize) (out : alloc.vec.Vec (Array Usize 2#usize)) (ha : a.val < 128) (hb : b.val < 128)
    (room : out.val.length ≤ 2 ^ 20) : coins.subsets a b out ⦃ r =>
      pairsIn r.val = pairsIn out.val ++ (subsetsUpTo a.val (a.val + 1)).product (subsetsUpTo b.val (b.val + 1)) ⦄ := by
  unfold coins.subsets coins.subsets_loop0
  step as ⟨e, he⟩
  refine span_loop _ (fun k (s : alloc.vec.Vec _) => pairsIn s.val = pairsIn out.val ++ (subsetsUpTo a.val k).product (subsetsUpTo b.val (b.val + 1)))
    _ _ _ _ (by simp; omega) (by simp [subsetsUpTo, List.product]) (fun x it it' s h1 hx en hs => ?_) fun it it' s en hs => ?_
  · have len : s.val.length ≤ 2 ^ 20 + 128 * 128 := by
      have := congrArg List.length hs
      have l1 := subsetsUpTo_le a.val x.val; have l2 := subsetsUpTo_le b.val (b.val + 1)
      have l3 := Nat.mul_le_mul (l1.trans (show x.val ≤ 128 by omega)) (l2.trans (show b.val + 1 ≤ 128 by omega))
      have l4 := List.length_product (subsetsUpTo a.val x.val) (subsetsUpTo b.val (b.val + 1))
      simp only [pairsIn, List.length_map, List.length_append] at this
      change _ = _ + (subsetsUpTo a.val x.val ×ˢ subsetsUpTo b.val (b.val + 1)).length at this
      omega
    have h1 : 0 < x.val := h1
    unfold coins.subsets_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨i, hi, _⟩
    split
    · next c =>
      have c : x.val &&& a.val = x.val := by rw [← UScalar.val_and, ← hi, c]
      step as ⟨i1, h1'⟩
      refine spec_bind (inner_subsets b x i1 s (by omega) (by omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ho, hs, h1', subsetsUpTo_succ a.val, if_pos ⟨h1, c⟩]; simp [List.product]
    · next c =>
      have c : ¬ x.val &&& a.val = x.val := fun c' => c (UScalar.eq_of_val_eq (by rw [hi, UScalar.val_and, c']))
      simp only [bind_tc_ok]
      refine spec_bind (inner_subsets b x 1#usize s (by simp) (by simp; omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [ho, hs, subsetsUpTo_succ a.val, if_neg (by simp [c])]; simp [subsetsUpTo]
  · unfold coins.subsets_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, he ▸ hs⟩
/-- The pairs of sets that step s joins. -/
theorem joins_spec (s : Usize) : coins.joins s ⦃ r => pairsIn r.val = stageSets s.val ⦄ := by
  unfold coins.joins
  split
  · next c =>
    refine spec_bind (subsets_spec _ _ _ (by simp) (by simp) (by simp)) fun o ho => ?_
    have : o.val.length ≤ 2 ^ 20 := by
      have := congrArg List.length ho
      rw [pairsIn, List.length_map] at this; rw [this]; decide +kernel
    refine spec_mono (subsets_spec _ _ _ (by simp) (by simp) this) fun r hr => ?_
    rw [hr, ho, c]; decide +kernel
  · next c1 =>
    split
    · next c =>
      refine spec_mono (subsets_spec _ _ _ (by simp) (by simp) (by simp)) fun r hr => ?_
      rw [hr, c]; decide +kernel
    · next c2 =>
      refine (spec_ok _).2 ?_
      have d1 : ¬ s.val = 1 := fun e => c1 (UScalar.eq_of_val_eq e)
      have d2 : ¬ s.val = 2 := fun e => c2 (UScalar.eq_of_val_eq e)
      rw [stageSets, if_neg d1, if_neg d2]; rfl
/-- The pairs of a step lie below 128, and each pair is the first with its union. -/
theorem stage_facts (s : ℕ) : (stageSets s).length ≤ 105 ∧ ∀ j (h : j < (stageSets s).length),
    (stageSets s)[j].1 < 128 ∧ (stageSets s)[j].2 < 128 ∧ (stageSets s)[j].1 ||| (stageSets s)[j].2 < 128 ∧
    (stageSets s).findIdx? (fun x => x.1 ||| x.2 = (stageSets s)[j].1 ||| (stageSets s)[j].2) = some j := by
  by_cases c1 : s = 1
  · subst c1; decide +kernel
  · by_cases c2 : s = 2
    · subst c2; decide +kernel
    · simp [stageSets, c1, c2]
theorem stage_one : (stageSets 1).length = 12 := by decide +kernel
theorem stage_two : (stageSets 2).length = 105 := by decide +kernel
end Refine.Moulin
