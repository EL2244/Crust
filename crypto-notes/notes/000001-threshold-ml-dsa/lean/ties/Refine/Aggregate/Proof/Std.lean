import Rust.AggregateVerify.Funs.Lib
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open Aeneas Aeneas.Std Result

@[simp] theorem aggregate_verify.base.demand_eq {T : Type} (b : Bool) (e : T) :
    base.demand b e = ok (if b then .Ok () else .Err e) := by
  cases b <;> rfl

def core.num.lowBit (w n : ℕ) : ℕ := ((List.range w).find? n.testBit).getD w

theorem core.num.findIdx_range (w : ℕ) (p : ℕ → Bool) :
    (List.range w).findIdx p = ((List.range w).find? p).getD w := by
  cases h : (List.range w).find? p with
  | none =>
    have := (List.findIdx_eq_length (p := p) (xs := List.range w)).2 (by simpa using h)
    simpa using this
  | some i =>
    obtain ⟨hp, hi, hl⟩ := List.find?_range_eq_some.1 h
    have hi : i < w := by simpa using hi
    simp only [Option.getD_some]
    rw [List.findIdx_eq (by simpa using hi)]
    exact ⟨by simpa using hp, fun j hj => by simpa using hl j hj⟩

theorem core.num.U64.trailing_zeros_eq (x : U64) :
    core.num.U64.trailing_zeros x = ok ⟨BitVec.ofNat 32 (core.num.lowBit 64 x.val)⟩ := by
  rw [core.num.U64.trailing_zeros, core.num.findIdx_range]; rfl

@[step] theorem aggregate_verify.base.number_spec (x) : base.number x ⦃ r => r = x.val ⦄ := by
  simp [base.number]

@[step] theorem core.slice.Slice.split_at_checked_some {T : Type} (s : Slice T) (n : Usize) (h : n.val ≤ s.length) :
    core.slice.Slice.split_at_checked s n ⦃ o => ∃ s0 s1 : Slice T, o = some (s0, s1) ∧ s0.length = n.val ∧
      s1.length = s.length - n.val ∧ s0.val = s.val.take n.val ∧ s1.val = s.val.drop n.val ⦄ := by
  refine WP.spec_mono (core.slice.Slice.split_at_checked_spec s n) fun o ho => ?_
  rcases o with _ | ⟨a, r⟩
  · exact absurd ho (by simpa using h)
  · exact ⟨a, r, rfl, by have := ho.1; simp_all [Slice.length], by simp [Slice.length, ho.2.2], ho.2.1, ho.2.2⟩

theorem core.slice.Slice.split_at_checked_none {T : Type} (s : Slice T) (n : Usize) (h : s.length < n.val) :
    core.slice.Slice.split_at_checked s n = ok none := by
  rw [core.slice.Slice.split_at_checked, if_neg (by simpa using h)]
