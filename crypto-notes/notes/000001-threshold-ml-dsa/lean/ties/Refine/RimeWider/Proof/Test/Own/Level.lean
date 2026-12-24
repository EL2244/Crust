import Refine.Rime.Proof.Arith
import Rust.RimeWider.Funs
/-! # The constants of ML-DSA-65 in the crate rime -/
noncomputable section
namespace Refine.RimeWider.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_wider
open Rime.Tie (array_index slice_index)
scoped instance : Rime.Tie.Form := { mode := .plain }


theorem set_val : own.SET = 65#u8 := by unfold own.SET; rfl
variable [X : rime_wider.Ext]
theorem level_found : rime.params.find rime.params.STOCK_65.to_slice 2#u16 2#u16 ⦃ r => r.map (·.val) = some 9 ⦄ := by
  have h : ∀ a < 19, ((rime.params.STOCK_65.val[a]!).val[0]! = 2#i64 ∧ (rime.params.STOCK_65.val[a]!).val[1]! = 2#i64) ↔ a = 9 := by
    unfold rime.params.STOCK_65; decide +kernel
  unfold rime.params.find rime.params.find_loop
  refine index_loop _ (fun m (o : Option Usize) => o.map (·.val) = if 9 < m then some 9 else none) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < 19 := by simpa using hi
    have h := h i hi
    unfold rime.params.find_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index _ i (by simpa using hi)) fun a ha => spec_bind (array_index a 0#usize (by simp)) fun u hu => ?_
    rw [to_slice_val] at ha
    rw [← ha] at h
    have c : UScalar.hcast .I64 2#u16 = 2#i64 := by decide
    rw [c]
    have off (n : ¬ i.val = 9) : x.map (·.val) = if 9 < i.val + 1 then some 9 else none := by
      rw [hx]; split_ifs <;> first | rfl | omega
    split
    · rename_i k
      refine spec_bind (slice_index _ i (by simpa using hi)) fun a' ha' => spec_bind (array_index a' 1#usize (by simp)) fun w hw => ?_
      rw [to_slice_val, ← ha] at ha'
      subst ha'
      split
      · rename_i k'
        have := h.1 ⟨hu ▸ k, hw ▸ k'⟩
        exact (spec_ok _).2 ⟨_, rfl, by simp [this]⟩
      · rename_i k'
        exact (spec_ok _).2 ⟨_, rfl, off fun n => k' (hw.trans (h.2 n).2)⟩
    · rename_i k
      exact (spec_ok _).2 ⟨_, rfl, off fun n => k (hu.trans (h.2 n).1)⟩
  · intro it it' x e hx
    unfold rime.params.find_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
theorem level_spec : rime.parts.level own.SET ⦃ l => Rime.Tie.Is65 l ⦄ := by
  unfold rime.parts.level
  rw [if_pos set_val, bind_tc_ok]
  unfold rime.params.Row.find
  simp only [lift, bind_tc_ok]
  rw [if_pos (by decide)]
  refine spec_bind (Pₘ := fun o => ∃ r, o = some r ∧ Rime.Tie.Is65 r.level) ?_ (by rintro _ ⟨r, rfl, h⟩; simpa [core.option.Option.expect] using h)
  refine spec_bind level_found fun o ho => ?_
  obtain ⟨w, rfl, hw⟩ := Option.map_eq_some_iff.1 ho
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (array_index _ w (by simp [hw])) fun a ha => ?_
  have g (m : Usize) (hm : m.val < 13) : a.to_slice.index_usize m ⦃ y => m.val < 2 → y = 2#i64 ⦄ :=
    spec_mono (slice_index _ m (by simpa using hm)) fun y hy h => by
      rw [hy, to_slice_val, ha, hw]
      have : ∀ m < 2, (rime.params.STOCK_65.val[9]!).val[m]! = 2#i64 := by unfold rime.params.STOCK_65; decide +kernel
      exact this _ h
  refine spec_bind (Pₘ := fun r => Rime.Tie.Is65 r.level) ?_ fun r h => (spec_ok _).2 ⟨r, rfl, h⟩
  unfold rime.params.basic
  simp only [rime.params.Suite.set, bind_tc_ok, if_true, lift]
  refine spec_bind (g 0#usize (by decide)) fun t ht => spec_bind (g 1#usize (by decide)) fun n hn =>
    spec_bind (g 5#usize (by decide)) fun v hv => spec_bind (g 7#usize (by decide)) fun m hm =>
    spec_bind (g 8#usize (by decide)) fun o ho => spec_bind (g 11#usize (by decide)) fun b hb =>
    spec_bind (g 2#usize (by decide)) fun p hp => spec_bind (g 3#usize (by decide)) fun p' hp' =>
    spec_bind (g 4#usize (by decide)) fun k hk => spec_bind (g 6#usize (by decide)) fun h hh =>
    spec_bind (g 9#usize (by decide)) fun l hl => spec_bind (g 10#usize (by decide)) fun f hf => ?_
  obtain rfl := ht (by decide)
  obtain rfl := hn (by decide)
  rw [show IScalar.hcast .U16 2#i64 = 2#u16 by decide]
  step as ⟨a, ha⟩
  step as ⟨a', ha'⟩
  step as ⟨c, hc⟩
  have ec : UScalar.cast .U64 c = 1#u64 := by scalar_tac
  rw [ec]
  refine spec_bind (Pₘ := fun _ => True) ((spec_ok _).2 trivial) fun d _ => (spec_ok _).2 ?_
  unfold rime.params.ML_DSA_65; constructor <;> rfl
end Refine.RimeWider.Own
