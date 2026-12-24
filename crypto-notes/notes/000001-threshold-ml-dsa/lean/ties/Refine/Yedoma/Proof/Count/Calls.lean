import Refine.Yedoma.Statement.Count
import Rust.Std.Spec
/-! # The count and the test of Band -/
namespace Refine.Yedoma.Proof
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust yedoma Classical

theorem hcast32 (x : U32) (h : x.val < 2 ^ 31) : (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)

@[step] theorem hints_spec (u w : U32) (e : I32) (hu : u.val < 2 ^ 31) :
    count.hints u e w ⦃ b => b = hinted u.val e.val w.val ⦄ := by
  unfold count.hints hinted
  have g : profile.G.val = 523776 := by simp [profile.G]
  have a := hcast32 u hu
  have b : (UScalar.hcast .I32 profile.G).val = 523776 := by rw [hcast32 _ (by omega), g]; rfl
  have c : (IScalar.cast_fromBool .I32 (decide (w = 0#u32))).val = if w.val = 0 then 1 else 0 := by
    by_cases z : w = 0#u32
    · subst z; rfl
    · rw [if_neg (by scalar_tac), decide_eq_false z]; rfl
  split
  · rename_i p
    have p : 0 < e.val := by scalar_tac
    simp only [lift, bind_tc_ok, spec_ok, if_pos p]
    rw [decide_eq_decide, ← a]; scalar_tac
  · rename_i p
    have p : ¬ 0 < e.val := by scalar_tac
    rw [if_neg p]
    split
    · rename_i n
      have n : e.val < 0 := by scalar_tac
      simp only [lift, bind_tc_ok]
      step as ⟨i2, h2⟩
      have : -1 ≤ (IScalar.cast_fromBool .I32 (decide (w = 0#u32))).val ∧ (IScalar.cast_fromBool .I32 (decide (w = 0#u32))).val ≤ 1 := by
        rw [c]; split <;> omega
      step as ⟨i4, h4⟩
      rw [decide_eq_decide, ← a, ← c]
      simp only [ExactSeeds.G]
      scalar_tac
    · rename_i n
      have n : ¬ e.val < 0 := by scalar_tac
      simp [n]

theorem least_eq : ∃ x : U32, count.LEAST = ok x ∧ x.val = 197 := by
  have b : profile.BETA.val = 196 := by simp [profile.BETA]
  have : count.LEAST ⦃ x => x.val = 197 ⦄ := by unfold count.LEAST; step as ⟨x, hx⟩; omega
  exact spec_imp_exists this
theorem count_top : ∃ x : U32, count.TOP = ok x ∧ x.val = 523579 := by
  have b : profile.BETA.val = 196 := by simp [profile.BETA]
  have g : profile.G.val = 523776 := by simp [profile.G]
  have : count.TOP ⦃ x => x.val = 523579 ⦄ := by unfold count.TOP; step as ⟨y, hy⟩; step as ⟨x, hx⟩; omega
  exact spec_imp_exists this

theorem outside_spec (v R : U32) (hR : R.val < 2 ^ 30) :
    count.outside v R ⦃ b => b = decide (v.val < 197 ∨ 523579 + R.val < v.val) ⦄ := by
  obtain ⟨l, el, hl⟩ := least_eq
  obtain ⟨t, et, ht⟩ := count_top
  unfold count.outside
  simp only [el, et, bind_tc_ok]
  split
  · simp only [spec_ok]; rw [eq_comm, decide_eq_true_eq]; scalar_tac
  · step as ⟨i, hi⟩
    rw [decide_eq_decide]; scalar_tac

theorem ends_spec (v w R : U32) (e : I32) (hv : v.val < 2 ^ 31) (hR : R.val < 2 ^ 30) : count.ends v e w R ⦃ r =>
    r = (hinted (max (v.val - R.val) 197) e.val w.val, hinted (min v.val 523579) e.val w.val) ⦄ := by
  obtain ⟨l, el, hl⟩ := least_eq
  obtain ⟨t, et, ht⟩ := count_top
  unfold count.ends
  simp only [el, et, bind_tc_ok]
  step as ⟨i1, h1⟩
  have a : (if v < i1 then ok l else v - R) ⦃ x => x.val = max (v.val - R.val) 197 ⦄ := by
    split
    · simp only [spec_ok]; scalar_tac
    · step as ⟨x, hx⟩; scalar_tac
  have b : (if v > t then ok t else ok v) ⦃ x => x.val = min v.val 523579 ⦄ := by
    split <;> simp only [spec_ok] <;> scalar_tac
  step with a as ⟨low, hlow⟩
  step with b as ⟨high, hhigh⟩
  have : low.val < 2 ^ 31 := by omega
  have : high.val < 2 ^ 31 := by omega
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  rw [hx, hy, hlow, hhigh]; exact ⟨rfl, rfl⟩

theorem nats_at {ty : UScalarTy} (l : List (UScalar ty)) (i : ℕ) (h : i < l.length) : (nats l)[i]! = l[i].val := by
  simp [nats, h]
theorem ints_at {ty : IScalarTy} (l : List (IScalar ty)) (i : ℕ) (h : i < l.length) : (ints l)[i]! = l[i].val := by
  simp [ints, h]
theorem bool_word (q : Bool) : (UScalar.cast_fromBool .Usize q).val = if q then 1 else 0 := by
  rw [UScalar.cast_fromBool_val_eq]; cases q <;> rfl

section
variable (v w : Slice U32) (e : Slice I32) (R : U32)
/-- What count has made after k places. -/
def CountUpTo (k : ℕ) (s : Usize × alloc.vec.Vec Usize × Bool) : Prop :=
  let f := ends (nats v.val) (ints e.val) (nats w.val) R.val
  s.1.val = (List.range k).countP (fun i => (f i).1 && (f i).2) ∧
  nats s.2.1.val = (List.range k).filter (fun i => (f i).1 != (f i).2) ∧ s.1.val + s.2.1.val.length ≤ k ∧
  (s.2.2 = true ↔ ∃ i < k, (nats v.val)[i]! < 197 ∨ 523579 + R.val < (nats v.val)[i]!)

theorem count_loop_spec (hv : ∀ x ∈ v.val, x.val < 2 ^ 31) (hR : R.val < 2 ^ 30) (he : v.val.length ≤ e.val.length)
    (hw : v.val.length ≤ w.val.length) :
    count.count_loop ⟨0#usize, v.len⟩ v e w R 0#usize (alloc.vec.Vec.new Usize) false ⦃ s => CountUpTo v w e R v.val.length s ⦄ := by
  unfold count.count_loop
  refine index_loop (σ := Usize × alloc.vec.Vec Usize × Bool) _ (CountUpTo v w e R) _ _ _ _ (by simp)
    ⟨by simp, by simp [nats], by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨sure, doubt, out⟩ hi ei ⟨h1, h2, h3, h4⟩
    have hi : i.val < v.val.length := by simpa using hi
    have big := v.property
    dsimp only at h1 h2 h3 h4
    simp only [count.count_loop.body, ei, bind_tc_ok]
    step as ⟨x, hx⟩
    step with outside_spec as ⟨b, hb⟩
    step as ⟨x', hx'⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have := hv x' (hx' ▸ List.getElem_mem _)
    step with ends_spec as ⟨a, b1, hab⟩
    have f : ends (nats v.val) (ints e.val) (nats w.val) R.val i.val = (a, b1) := by
      rw [hab, ends, nats_at _ _ hi, ints_at _ _ (by omega), nats_at _ _ (by omega), hx', hy, hz]
    have o : (out || b) = true ↔ ∃ j < i.val + 1, (nats v.val)[j]! < 197 ∨ 523579 + R.val < (nats v.val)[j]! := by
      rw [Bool.or_eq_true, h4, hb, decide_eq_true_eq, hx, ← nats_at _ _ hi, Nat.exists_lt_succ_right]
    simp only [lift, bind_tc_ok]
    have q := bool_word (a && b1)
    have q' : (UScalar.cast_fromBool .Usize (a && b1)).val ≤ 1 := by rw [q]; split <;> omega
    step as ⟨sure', hs⟩
    have s1 : sure'.val = (List.range (i.val + 1)).countP fun j => (ends (nats v.val) (ints e.val) (nats w.val) R.val j).1 &&
        (ends (nats v.val) (ints e.val) (nats w.val) R.val j).2 := by
      rw [List.range_succ, List.countP_append, ← h1, hs, q]; simp [f]
    split
    · rename_i d
      step as ⟨doubt', hd⟩
      refine ⟨_, rfl, s1, ?_, ?_, o⟩
      · rw [List.range_succ, List.filter_append, ← h2, hd, List.filter_singleton, f]; simp [nats, d]
      · have : (a && b1) = false := by cases a <;> cases b1 <;> simp_all
        simp only [hd, hs, this, List.length_append]; simp; omega
    · rename_i d
      simp only [spec_ok]
      refine ⟨_, rfl, s1, ?_, by dsimp only; omega, o⟩
      rw [List.range_succ, List.filter_append, ← h2]; simp [f, d]
  · rintro it it' ⟨sure, doubt, out⟩ ei h
    simp only [count.count_loop.body, ei, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h⟩

@[step] theorem count_spec (most : Usize) (hv : ∀ x ∈ v.val, x.val < 2 ^ 31) (hR : R.val < 2 ^ 30) (he : v.val.length ≤ e.val.length)
    (hw : v.val.length ≤ w.val.length) :
    count.count v e w R most ⦃ c => Tally.of c = tally (nats v.val) (ints e.val) (nats w.val) R.val most.val ⦄ := by
  obtain ⟨⟨sure, doubt, out⟩, el, h1, h2, h3, h4⟩ := spec_imp_exists (count_loop_spec v w e R hv hR he hw)
  dsimp only at h1 h2 h3 h4
  have big := v.property
  have n : (nats v.val).length = v.val.length := by simp [nats]
  have o : (∃ x ∈ nats v.val, x < 197 ∨ 523579 + R.val < x) ↔ out = true := by
    rw [h4, ← n]
    constructor
    · rintro ⟨x, hx, p⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨i, hi, by rwa [getElem!_pos _ i hi]⟩
    · rintro ⟨i, hi, p⟩
      exact ⟨_, List.getElem_mem hi, by rwa [getElem!_pos _ i hi] at p⟩
  have l : doubt.val.length = (nats doubt.val).length := by simp [nats]
  have goal : tally (nats v.val) (ints e.val) (nats w.val) R.val most.val = if out = true ∨ most.val < sure.val then .closed
      else if sure.val + doubt.val.length ≤ most.val then .decided else .band sure.val (nats doubt.val) := by
    simp only [tally, n, ← h1, ← h2, o, l]
  rw [goal]
  unfold count.count
  simp only [el, bind_tc_ok, uncurry_apply_pair]
  by_cases p' : out = true
  · simp [Tally.of, p']
  · by_cases p : most.val < sure.val
    · have : sure > most := by scalar_tac
      simp [Tally.of, p, p']
    · rw [if_neg p', if_neg (by scalar_tac), if_neg (by simp [p, p'])]
      step as ⟨i2, hi2⟩
      by_cases z : sure.val + doubt.val.length ≤ most.val
      · rw [if_pos (by scalar_tac), if_pos z]; simp [Tally.of]
      · rw [if_neg (by scalar_tac), if_neg z]; simp [Tally.of]

variable (doubt : Slice Usize) (m : Slice U32) (sure : Usize)
/-- What band has made after k places in doubt. -/
def BandUpTo (k : ℕ) (s : Usize × Bool) : Prop :=
  let d := nats doubt.val
  s.1.val ≤ sure.val + k ∧
  (s.2 = true ↔ ∀ j < k, (nats m.val)[j]! ≤ R.val ∧ (nats m.val)[j]! ≤ (nats v.val)[d[j]!]!) ∧
  (s.2 = true → s.1.val = sure.val + (List.range k).countP fun j =>
    hinted ((nats v.val)[d[j]!]! - (nats m.val)[j]!) (ints e.val)[d[j]!]! (nats w.val)[d[j]!]!)

theorem band_loop_spec (hv : ∀ x ∈ v.val, x.val < 2 ^ 31) (he : v.val.length ≤ e.val.length) (hw : v.val.length ≤ w.val.length)
    (hd : ∀ i ∈ doubt.val, i.val < v.val.length) (hm : doubt.val.length ≤ m.val.length) (hs : sure.val + doubt.val.length ≤ Usize.max) :
    count.band_loop ⟨0#usize, doubt.len⟩ m R v e w doubt sure true ⦃ s => BandUpTo v w e R doubt m sure doubt.val.length s ⦄ := by
  unfold count.band_loop
  refine index_loop (σ := Usize × Bool) _ (BandUpTo v w e R doubt m sure) _ _ _ _ (by simp) ⟨by simp, by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨all, good⟩ hk ek ⟨h1, h2, h3⟩
    have hk : k.val < doubt.val.length := by simpa using hk
    dsimp only at h1 h2 h3
    simp only [count.band_loop.body, ek, bind_tc_ok]
    step as ⟨i, hi⟩
    have li := hd i (hi ▸ List.getElem_mem _)
    step as ⟨mask, hmask⟩
    step as ⟨x, hx⟩
    have small := hv x (hx ▸ List.getElem_mem _)
    have di : (nats doubt.val)[k.val]! = i.val := by rw [nats_at _ _ hk, hi]
    have dm : (nats m.val)[k.val]! = mask.val := by rw [nats_at _ _ (by omega), hmask]
    have dx : (nats v.val)[i.val]! = x.val := by rw [nats_at _ _ li, hx]
    have fits : count.fits mask R x ⦃ b => (b = true ↔ mask.val ≤ R.val ∧ mask.val ≤ x.val) ⦄ := by
      unfold count.fits; split <;> simp only [spec_ok, decide_eq_true_eq] <;> scalar_tac
    step with fits as ⟨b, hb⟩
    have next : (good && b) = true ↔ ∀ j < k.val + 1,
        (nats m.val)[j]! ≤ R.val ∧ (nats m.val)[j]! ≤ (nats v.val)[(nats doubt.val)[j]!]! := by
      rw [Bool.and_eq_true, h2, hb, Nat.forall_lt_succ_right, di, dm, dx]
    split
    · rename_i g
      have g' := Bool.and_eq_true_iff.1 g
      have := hb.1 g'.2
      step as ⟨x', hx'⟩
      step as ⟨u, hu⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨b2, hb2⟩
      simp only [lift, bind_tc_ok]
      have q := bool_word b2
      have q' : (UScalar.cast_fromBool .Usize b2).val ≤ 1 := by rw [q]; split <;> omega
      step as ⟨all', ha⟩
      refine ⟨_, rfl, by dsimp only; omega, by simpa using next.1 g, fun _ => ?_⟩
      rw [List.range_succ, List.countP_append, ← Nat.add_assoc, ← h3 g'.1, ha, q]
      have : hinted ((nats v.val)[(nats doubt.val)[k.val]!]! - (nats m.val)[k.val]!) (ints e.val)[(nats doubt.val)[k.val]!]!
          (nats w.val)[(nats doubt.val)[k.val]!]! = b2 := by
        rw [di, dm, dx, ints_at _ _ (by omega), nats_at _ _ (by omega), hb2, hu, hx', ← hx, hy, hz]
      rw [List.countP_singleton, this]
    · rename_i g
      simp only [lift, bind_tc_ok]
      have q : (UScalar.cast_fromBool .Usize false).val = 0 := bool_word false
      step as ⟨all', ha⟩
      exact ⟨_, rfl, by dsimp only; omega, by simpa using fun x => g (next.2 x), by simp⟩
  · rintro it it' ⟨all, good⟩ ek h
    simp only [count.band_loop.body, ek, bind_tc_ok]
    exact ⟨_, rfl, by simpa using h⟩

@[step] theorem band_spec (most : Usize) (hv : ∀ x ∈ v.val, x.val < 2 ^ 31) (he : v.val.length ≤ e.val.length)
    (hw : v.val.length ≤ w.val.length) (hd : ∀ i ∈ doubt.val, i.val < v.val.length) (hm : doubt.val.length ≤ m.val.length)
    (hs : sure.val + doubt.val.length ≤ Usize.max) : count.band (v, e, w) (sure, doubt) m R most ⦃ b => (b = true ↔
      Banded (nats v.val) (ints e.val) (nats w.val) sure.val (nats doubt.val) (nats m.val) R.val most.val) ⦄ := by
  obtain ⟨⟨all, good⟩, el, -, h2, h3⟩ := spec_imp_exists (band_loop_spec v w e R doubt m sure hv he hw hd hm hs)
  dsimp only at h2 h3
  have n : (nats doubt.val).length = doubt.val.length := by simp [nats]
  unfold count.band Banded
  simp only [uncurry_apply_pair, el, bind_tc_ok, n, ← h2]
  split
  · rename_i g
    simp only [spec_ok, decide_eq_true_eq, ← h3 g, g, true_and]; scalar_tac
  · rename_i g; simp [g]
end
end Refine.Yedoma.Proof
