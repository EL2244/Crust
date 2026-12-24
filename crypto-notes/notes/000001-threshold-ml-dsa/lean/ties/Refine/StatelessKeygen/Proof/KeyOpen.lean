import Refine.StatelessKeygen.Proof.KeyFactors
import Refine.StatelessKeygen.Proof.EngineBaseShares
import Refine.StatelessKeygen.Proof.Copies
import Refine.Stateless.Proof.Tags
/-! # Robust openings -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives xor)
open Refine.Nunatak (RustTag)

theorem toKeys_at (a : Std.Array (Option (Std.Array U8 32#usize)) 4#usize) {i : ℕ} (h : i < 4) :
    toKeys a i = (a.val[i]!).map (bytes ·.val) := by
  simp [toKeys, h]
theorem countP_range_succ (p : ℕ → Bool) (n : ℕ) :
    (List.range (n + 1)).countP p = (List.range n).countP p + if p n then 1 else 0 := by
  rw [List.range_succ, List.countP_append, List.countP_singleton]

variable [Outside] {C : Calls} (law : Laws C)
include law
theorem tag_on_line_spec (o : keygen.key.Opening) (own : Slice U32) (other : Usize × alloc.vec.Vec U32) (i : Usize) (tag)
    (hm : o.me.val < 4) (lo : Low own.val) (h : own.val.length ≤ 2 ^ 14) (lo' : Low other.2.val) (hb : other.1.val < 4)
    (hi : i.val < 4) : keygen.key.tag_on_line o own other i tag ⦃ r => r = true ↔ i.val ≠ o.me.val ∧
      ∃ key ∈ toKeys o.pair i.val, C.openMac key (bytes o.kd0.val) o.step.val (bytes o.view.val) i.val o.me.val
        (line o.me.val (vals own.val) other.1.val (vals other.2.val) (point i.val)) = bytes tag.val ⦄ := by
  obtain ⟨b, v⟩ := other
  unfold keygen.key.tag_on_line
  refine key_ite (fun c => by simp [c]) fun c => ?_
  have ne : i.val ≠ o.me.val := by scalar_tac
  step as ⟨k, ek⟩
  have ek' : o.pair.val[i.val]! = k := by rw [ek, getElem!_pos]
  rw [toKeys_at _ hi, ek']
  cases k with
  | none => simp
  | some k =>
    simp only
    step as ⟨s, es⟩
    step as ⟨s2, es2⟩
    step as ⟨x, lx, ex⟩
    step with interpolate_two s s2 x o.me b own v.deref (by simp [es]) (by simp [es2]) hm hb lo
      (by rw [Stateless.deref_val]; exact lo') lx as ⟨w, lw, ew, nw⟩
    step with open_tag_spec law k o.kd0 o.step o.view i o.me w.deref hi hm (by rw [Stateless.deref_val]; exact lw)
      (by rw [Stateless.deref_val]; omega) as ⟨a, ea⟩
    step as ⟨s4, es4⟩
    step as ⟨s5, es5⟩
    refine spec_mono (Stateless.code_same_spec s4 s5) fun r er => ?_
    rw [Stateless.deref_val] at ea ew
    rw [er, es4, es5, Array.val_to_slice, Array.val_to_slice, ea, ew, ex]
    simp [ne]
theorem accept_opening_spec (o : keygen.key.Opening) (own : Slice U32) (other : Usize × alloc.vec.Vec U32) (tags)
    (hm : o.me.val < 4) (lo : Low own.val) (h : own.val.length ≤ 2 ^ 14) (lo' : Low other.2.val) :
    keygen.key.accept_opening o own other tags ⦃ r =>
      Gives r (C.opening o.me.val (toKeys o.pair) (bytes o.kd0.val) o.step.val (bytes o.view.val) (vals own.val)
        (other.1.val, vals other.2.val) (strings tags.val)) fun a b =>
          vals a.val = b ∧ Low a.val ∧ a.val.length = own.val.length ⦄ := by
  have h4 := parties; have big := usize_big
  obtain ⟨b, v⟩ := other
  unfold keygen.key.accept_opening Calls.opening
  dsimp only at lo' ⊢
  simp only [vals_length]
  refine key_ite (fun c => ?_) fun c => key_ite (fun d => ?_) fun d => key_ite (fun l => ?_) fun l => ?_
  · rw [if_pos (.inl (by rw [c]))]; exact (spec_ok _).2 rfl
  · rw [if_pos (.inr (.inl (by scalar_tac)))]; exact (spec_ok _).2 rfl
  · rw [if_pos (.inr (.inr (by scalar_tac)))]; exact (spec_ok _).2 rfl
  have hb : b.val < 4 := by scalar_tac
  have ll : v.val.length = own.val.length := by scalar_tac
  rw [if_neg (by scalar_tac)]
  let p (i : ℕ) : Bool := decide (i ≠ o.me.val ∧ ∃ key ∈ toKeys o.pair i,
    C.openMac key (bytes o.kd0.val) o.step.val (bytes o.view.val) i o.me.val
      (line o.me.val (vals own.val) b.val (vals v.val) (point i)) = (strings tags.val)[i]!)
  have count : keygen.key.tags_on_line o.me o.pair o.kd0 o.step o.view own (b, v) tags ⦃ n =>
      n.val = (List.range 4).countP p ⦄ := by
    unfold keygen.key.tags_on_line keygen.key.tags_on_line_loop
    refine index_loop _ (fun k (n : Usize) => n.val = (List.range k).countP p ∧ n.val ≤ k) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' n hi e ⟨h1, h2⟩
      simp only [keygen.key.tags_on_line_loop.body, e, bind_tc_ok]
      step as ⟨t, et⟩
      step with tag_on_line_spec law ⟨o.me, o.pair, o.kd0, o.step, o.view⟩ own (b, v) i t hm lo h lo' hb (by omega) as ⟨y, ey⟩
      have pt : p i.val = y := by
        rw [Bool.eq_iff_iff, ey, decide_eq_true_eq, strings_getElem! (by simp; omega), et, getElem!_pos]
      refine key_ite (fun z => ?_) fun z => (spec_ok _).2 ⟨_, rfl, by rw [countP_range_succ, pt, if_neg z, h1]; rfl, by omega⟩
      step as ⟨n', en⟩
      exact ⟨_, rfl, by rw [countP_range_succ, pt, if_pos z, en, h1], by omega⟩
    · rintro it it' n e ⟨h1, -⟩
      simp only [keygen.key.tags_on_line_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h4 ▸ h1⟩
  have same : (List.range 4).countP p = (others o.me.val o.me.val).countP fun i => ∃ key ∈ toKeys o.pair i,
      C.openMac key (bytes o.kd0.val) o.step.val (bytes o.view.val) i o.me.val
        (line o.me.val (vals own.val) b.val (vals v.val) (point i)) = (strings tags.val)[i]! := by
    rw [others, List.countP_filter]
    exact List.countP_congr fun i _ => by simp only [p, decide_eq_true_eq, Bool.and_eq_true, and_self]; exact and_comm
  step with count as ⟨n, en⟩
  rw [faults]
  step as ⟨two, e2⟩
  rw [← same, ← en]
  refine key_ite (fun z => ?_) fun z => ?_
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac)]
  step as ⟨s, es⟩
  step as ⟨s2, es2⟩
  step with interpolate_two s s2 0#u32 o.me b own v.deref (by simp [es]) (by simp [es2]) hm hb lo
    (by rw [Stateless.deref_val]; exact lo') (by decide) as ⟨w, lw, ew, nw⟩
  rw [Stateless.deref_val] at ew nw
  exact ⟨by simpa using ew, lw, by omega⟩

end Refine.StatelessKeygen
