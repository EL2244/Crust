import Refine.RimeEarned.Proof.States
import Refine.RimeEarned.Proof.Frame
/-! # Small facts for the steps of a session -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

/-! ## Small facts -/
theorem branch_ok {α : Type} (v : α) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : Res α) = ok (.Continue v) := rfl
theorem branch_err {α : Type} (e : Abort) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res α) = ok (.Break (.Err e)) := rfl
theorem residual_err (α : Type) (e : Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α (core.convert.FromSame Abort) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
theorem _root_.Refine.RimeEarned.Gives.cases {α β : Type} {P : α → β → Prop} {r : Res α} {s : Except Why β} (h : Gives P r s) :
    (∃ v z, r = .Ok v ∧ s = .ok z ∧ P v z) ∨ ∃ e, r = .Err e ∧ s = .error (why e) := by
  cases r <;> cases s
  · exact h.elim
  · exact .inl ⟨_, _, rfl, rfl, h⟩
  · exact .inr ⟨_, rfl, by rw [← gives_err.1 h]⟩
  · exact h.elim
theorem ok_bind {α β : Type} (v : α) (f : α → Except Why β) : (Except.ok v >>= f) = f v := rfl
theorem err_bind {α β : Type} (w : Why) (f : α → Except Why β) : (Except.error w >>= f) = .error w := rfl
theorem pure_ok {α : Type} (v : α) : (pure v : Except Why α) = .ok v := rfl
theorem of_must {α : Type} {o : Option α} {w z} (h : must w o = .ok z) : o = some z := by cases o <;> cases h; rfl
theorem full_index {T : Type} {N : Usize} (z : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) z () = ok z.to_slice := rfl
theorem full_index_mut {T : Type} {N : Usize} (z : Array T N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) z () = ok (z.to_slice, z.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut]
theorem same_list (l m : List U8) : core.cmp.sameList core.cmp.PartialEqU8 l m = ok (decide (l = m)) := by
  unfold core.cmp.sameList
  split
  · exact core.cmp.listEq_lawful _ (fun x y => by simp) l m
  · next h => rw [decide_eq_false fun e => h (by rw [e])]
theorem slice_array_eq {N : Usize} (s : Slice U8) (b : Array U8 N) :
    Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s b = ok (decide (s.val = b.val)) := same_list _ _
theorem slice_array_ne {N : Usize} (s : Slice U8) (b : Array U8 N) :
    Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s b = ok (decide (s.val ≠ b.val)) := by
  unfold Slice.Insts.CoreCmpPartialEqArray.ne; rw [same_list, map_eq_pure_bind, bind_tc_ok]; simp [pure]
theorem array_val_inj {T : Type} {N : Usize} {p q : Array T N} : p.val = q.val ↔ p = q := ⟨Aeneas.Std.Array.ext p q, fun h => h ▸ rfl⟩
/-- The first 65 bytes of a request name a step and a digest. -/
theorem head_names_iff (l : List U8) (hl : 0 < l.length) (step : U8) (z : List U8) :
    (bytes l).take 65 = le 1 step.val ++ bytes z ↔ l[0]! = step ∧ l.slice 1 65 = z := by
  obtain ⟨w, l, rfl⟩ := List.exists_cons_of_length_pos hl
  rw [le_one, show [byte step] = bytes [step] from rfl, ← bytes_append, ← bytes_take, bytes_inj]
  simp [List.slice]
theorem pad_inverse_spec (m : U32) (hm : 0 < m.val) : session.inverse m ⦃ r => r.val = 2 ^ 32 / m.val + 1 ⦄ := by
  unfold session.inverse
  step as ⟨i, hi⟩
  replace hi : i.val = 2 ^ 32 := by rw [hi]; simp [U64.size, U64.numBits]
  rw [lift, bind_tc_ok]
  have ej : (core.convert.num.FromU64U32.from m).val = m.val := by simp
  step as ⟨k, hk⟩
  have : k.val ≤ 2 ^ 32 := by rw [hk, hi]; exact (Nat.div_le_self _ _).trans (by norm_num)
  step as ⟨l, hl⟩
  rw [hl, hk, hi, ej]
theorem reciprocal (v m : ℕ) (hm : 0 < m) (h : v * m < 2 ^ 32) : v * (2 ^ 32 / m + 1) / 2 ^ 32 = v / m := by
  have e1 := Nat.div_add_mod (2 ^ 32) m
  have e2 := Nat.mod_lt (2 ^ 32) hm
  have e3 := Nat.div_add_mod v m
  have e4 := Nat.mod_lt v hm
  generalize 2 ^ 32 / m = d at *
  generalize 2 ^ 32 % m = r at *
  generalize v / m = k at *
  generalize v % m = s at *
  generalize (2 : ℕ) ^ 32 = N at *
  have hN : 0 < N := by omega
  refine Nat.div_eq_of_lt_le ?_ ?_
  · subst e1 e3; nlinarith [Nat.zero_le (k * (m - r)), Nat.mul_le_mul_left k e2.le]
  · refine Nat.lt_of_mul_lt_mul_left (a := m) ?_
    have : m * (v * (d + 1)) = v * (N - r) + v * m := by rw [← e1, Nat.add_sub_cancel]; ring
    rw [this]
    have h1 : v * (N - r) ≤ v * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2 : (v + 1) * N ≤ m * (k + 1) * N := Nat.mul_le_mul_right _ (by rw [← e3]; nlinarith)
    nlinarith
theorem residue_spec (v m : U32) {inv} (hi : session.inverse m = ok inv) (hm : 0 < m.val ∧ m.val < 2 ^ 16) (hv : v.val < 2 ^ 16) :
    session.residue v m inv ⦃ r => r.val = v.val % m.val ⦄ := by
  have ei : inv.val = 2 ^ 32 / m.val + 1 := by have := pad_inverse_spec m hm.1; rwa [hi, spec_ok] at this
  have hb : inv.val ≤ 2 ^ 32 + 1 := by rw [ei]; exact Nat.succ_le_succ (Nat.div_le_self _ _)
  have hr := reciprocal v.val m.val hm.1 (by nlinarith [hm.2])
  have hd := Nat.div_add_mod v.val m.val
  have hmod := Nat.mod_lt v.val hm.1
  unfold session.residue
  rw [lift, bind_tc_ok]
  have e0 : (core.convert.num.FromU64U32.from v).val = v.val := by simp
  step as ⟨j, hj⟩
  have e1 : j.val = v.val * inv.val := by
    rw [hj, core.num.U64.wrapping_mul_val_eq, e0, Scalar.size_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; nlinarith)
  step as ⟨k, hk⟩
  have e2 : k.val = v.val / m.val := by rw [hk, e1, ei, Nat.shiftRight_eq_div_pow, hr]
  have hk' : v.val / m.val ≤ v.val := Nat.div_le_self _ _
  step as ⟨w, hw⟩
  have e3 : w.val = v.val / m.val := by rw [hw, UScalar.cast_val_eq, e2]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  step as ⟨s, hs⟩
  have e4 : s.val = m.val * (v.val / m.val) := by
    rw [hs, core.num.U32.wrapping_mul_val_eq, e3, Scalar.size_eq, Nat.mul_comm]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  step as ⟨t, ht⟩
  have e5 : t.val = v.val % m.val := by
    rw [ht, core.num.U32.wrapping_sub_val_eq, e4, Scalar.size_eq]; show (_ + (2 ^ 32 - _)) % 2 ^ 32 = _; omega
  rw [UScalar.cast_val_eq, e5]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 16; omega)
theorem inverse_returns (m : U32) (hm : 0 < m.val) : ∃ inv, session.inverse m = ok inv :=
  let ⟨r, e, _⟩ := spec_imp_exists (pad_inverse_spec m hm); ⟨r, e⟩
end Refine.RimeEarned
