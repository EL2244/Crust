import Refine.Ogive.Proof.Stage.Tools
import Refine.Ogive.Proof.Blocks.Keeper
/-! # A step on a list, and Reclaim -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed
open Fips204 (part)
open Refine.Mldsa (read)
variable [X : ogive.Ext] {φ : Fns}
variable {x : keeper.Keeper} {K : Keeper}

/-- The result and the keeper after a step on a list that left K. -/
def After {α β : Type} (R : α → β → Prop) (K : Keeper) (s : Step (Keeper × β)) (r : Res α) (x : keeper.Keeper) : Prop :=
  match s with
  | .ok (K', v) => Gave R r (.ok v) ∧ IsKeeper x K'
  | .error w => Gave R r (.error w) ∧ IsKeeper x K
/-- The start of each call on a list: the name is read, and the list is taken out. -/
theorem stage_on_list {α β : Type} {R : α → β → Prop} (h : IsKeeper x K) (b : Slice U8) (step : Keeper → Listing → Step (Keeper × β))
    (body : keeper.Keeper → list.List → Result (Res α × keeper.Keeper))
    (hb : ∀ x' K' y l, 16 ≤ b.length → IsKeeper x' K' → IsListing K'.s.g.τ y l → K'.lists.length < 16 →
      K'.load + l.attempts.length ≤ 1024 → body x' y ⦃ r x'' => After R K' (step K' l) r x'' ⦄) :
    (do let r ← keeper.head b
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue val => do
          let (r1, self1) ← keeper.Keeper.take_list x val
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue val1 => body self1 val1
          | .Break residual => do
            let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame Abort) residual
            ok (r2, self1)
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame Abort) residual
          ok (r1, x)) ⦃ r x' => Gave R r (K.onList (bytes b.val) step).2 ∧ IsKeeper x' (K.onList (bytes b.val) step).1 ⦄ := by
  refine spec_bind (head_spec b) fun r hr => ?_
  unfold Keeper.onList
  rw [bytes_length]
  split at hr
  · rename_i c
    subst hr
    rw [if_pos c]
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rename_i c
  obtain ⟨id, rfl, e⟩ := hr
  rw [if_neg c, ← e]
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (take_list_spec h id) fun ⟨r1, x1⟩ h1 => ?_
  revert h1
  cases takeOut K.lists (·.id = bytes id.val) with
  | none =>
    rintro ⟨rfl, rfl⟩
    simp only [Std.uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  | some p =>
    rintro ⟨y, rfl, h2, h3, h4, h5⟩
    simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine spec_mono (hb x1 _ y p.1 (by simpa using c) h3 h2 h4 h5) ?_
    rintro ⟨r2, x2⟩
    cases step { K with lists := p.2 } p.1 <;> exact fun h => h
theorem reclaim_spec (h : IsKeeper x K) (b : Slice U8) : stage.Keeper.reclaim x b ⦃ r x' =>
    Gave (fun _ _ => True) r (K.reclaim (bytes b.val)).2 ∧ IsKeeper x' (K.reclaim (bytes b.val)).1 ⦄ := by
  unfold stage.Keeper.reclaim Keeper.reclaim
  refine stage_on_list h b _ (fun self1 val1 => _) fun x K y l h16 h hl room load => ?_
  rw [bytes_length]
  by_cases c : b.val.length = 48
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv] using c), need_neg c]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [if_neg (by simpa [UScalar.eq_equiv] using c), need_pos c, step_ne, hl.names.2.2.2.2.2.2, bind_tc_ok]
  simp only [decide_eq_true_eq]
  by_cases d : l.last = .released
  swap
  · rw [if_pos (show l.last ≠ last .Released from d), need_neg d]
    exact (spec_ok _).2 ⟨rfl, h⟩
  rw [if_neg (show ¬ l.last ≠ last .Released from fun n => n d), need_pos d]
  step as ⟨s, hs, hs'⟩
  simp only [full_at, bind_tc_ok, kept_eq, lift, if_true]
  refine spec_bind (same_spec _ _) fun t ht => ?_
  rw [hs, bytes_drop, to_slice_val, hl.stage.1.names.2.2.1] at ht
  have cl := hl.stage.2.2 d
  have := hl.attempts.2
  split
  · rename_i k
    rw [need_pos (by simpa [ht] using k)]
    refine spec_bind (size_add _ _ (by rw [hl.stage.1.names.2.2.2]; simp [core.convert.num.FromUsizeBool.from]; omega)) fun i hi => ?_
    have hi : i.val = l.stage.called + 1 := by rw [hi, hl.stage.1.names.2.2.2]; rfl
    refine spec_bind (split_off_spec _ _ _ (by rw [hl.attempts.1.length_eq]; omega)) fun ⟨later, _⟩ ⟨e1, _⟩ => ?_
    have lf := h.free.length_eq
    have : K.free.length ≤ K.load := by unfold Keeper.load; omega
    have := usize_big
    refine spec_bind (append_spec _ _ _ (by rw [e1, List.length_drop, hl.attempts.1.length_eq]; omega)) fun ⟨v, _⟩ ⟨e2, _⟩ => ?_
    refine (spec_ok _).2 ⟨trivial, h.setFree ?_ (by simp; omega)⟩
    rw [e2, e1, hi]
    exact List.rel_append h.free (List.forall₂_drop _ hl.attempts.1)
  · rename_i k
    rw [need_neg (by simpa [ht] using k)]
    exact (spec_ok _).2 ⟨rfl, h⟩
end Refine.Ogive
