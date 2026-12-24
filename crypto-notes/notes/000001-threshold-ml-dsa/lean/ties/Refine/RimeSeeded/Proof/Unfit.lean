import Refine.RimeSeeded.Proof.Describe
import Refine.Rime.Proof.Unfit
/-! # Sizes with no row -/
noncomputable section
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Sess
open Rime.Encoding hiding entryBytes publicBytes
open Common hiding fixed

theorem suite_name : ∀ ρ ∈ Estimates.rows, (suiteName ρ = .Estimates65 → (suite ρ).val = 7) ∧ (suiteName ρ = .Seeded65 → (suite ρ).val = 11) :=
  fun ρ _ => by unfold suiteName suite; split <;> simp
theorem last_out {t n : ℕ} (h : (t, n) ∈ [(2, 6), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6), (6, 6)]) (lt : t < n) :
    (t, n) ∈ [(2, 6), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6)] := by
  have e : [(2, 6), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6), (6, 6)] =
    [(2, 6), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6)] ++ [(6, 6)] := rfl
  rw [e, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
  exact h.resolve_right (by omega)
theorem unfit (x t n : U8) (k : U16) (h : Unfit x.val t.val n.val) : describe.row_of x t n k ⦃ o => o = none ⦄ := by
  refine none_of x t n k fun j s e0 e1 => ?_
  have ours (c : ℕ) (s' : params.Suite) (hc : x.val % 32 = c) (h1 : 1 ≤ c ∧ c ≤ 13) (hs : params.SUITES.val[c - 1]? = some s') : s = s' := by
    obtain ⟨i, e, hi⟩ := spec_imp_exists (U8.rem_spec x (y := 32#u8) (by decide))
    obtain rfl : i = j := Result.ok_injective (e.symm.trans e0)
    have hi : i.val = c := hi.trans hc
    have := (suite_at x i s' (hi.trans hc.symm) (hi ▸ h1) (hi ▸ hs)).2
    exact Option.some.inj (Result.ok_injective (e1.symm.trans this))
  have et : (core.convert.num.FromU16U8.from t).val = t.val := by simp
  have en : (core.convert.num.FromU16U8.from n).val = n.val := by simp
  suffices params.Row.find s (core.convert.num.FromU16U8.from t) (core.convert.num.FromU16U8.from n) ⦃ r => r = .none ⦄ from
    spec_mono this fun r a => by simp [a]
  obtain ⟨hx | ⟨hx, wide⟩, none⟩ := h
  · obtain rfl := ours 7 .Estimates65 hx (by decide) (by unfold params.SUITES; rfl)
    exact (find_sizes _ _ _ (.inl rfl)).resolve_left fun ⟨ρ, hρ, a, b, c⟩ =>
      none ρ hρ (((suite_name ρ hρ).1 a.symm).trans hx.symm) ⟨(et ▸ b).symm, (en ▸ c).symm⟩
  obtain rfl := ours 11 .Seeded65 hx (by decide) (by unfold params.SUITES; rfl)
  by_cases five : n.val ≤ 5
  · exact (find_sizes _ _ _ (.inr ⟨rfl, en ▸ five⟩)).resolve_left fun ⟨ρ, hρ, a, b, c⟩ =>
      none ρ hρ (((suite_name ρ hρ).2 a.symm).trans hx.symm) ⟨(et ▸ b).symm, (en ▸ c).symm⟩
  unfold params.Row.find
  simp only [lift, bind_tc_ok]
  split
  swap; · simp
  rename_i lt
  have lt : t.val < n.val := by rw [← et, ← en]; scalar_tac
  refine spec_bind (find_spec (W := 13#usize) (by decide) _ _ _) fun o h => ?_
  cases o with
  | none => simp
  | some w =>
    obtain ⟨a1, a2, a3⟩ := lastAt_some h.symm
    rw [to_slice_val] at a1 a2 a3
    have := above_five w (by simpa [lines'] using a1) (by rw [a3, en]; omega)
    rw [a2, a3, et, en] at this
    have := pair_cast this
    refine absurd ?_ wide
    exact last_out this lt
variable [rime.Ext]
theorem read_unfit (b : Slice U8) (h : ∀ x ∈ (bytes b.val)[1]?, ∀ t ∈ (bytes b.val)[2]?, ∀ n ∈ (bytes b.val)[3]?,
    Unfit x.val t.val n.val) : describe.Description.read b ⦃ r => r = .Err .Malformed ⦄ := by
  have row (r : pack.Reader) (h0 : r.at.val = 0) (hr : r.refusal = .Malformed) : describe.read_row r b ⦃ res _ => res = .Err .Malformed ⦄ := by
    unfold describe.read_row
    refine spec_bind (reader_array_spec _ r b (by omega)) ?_
    rintro ⟨res, r2⟩ ⟨k1, k2⟩
    rw [hr, h0] at *
    split at k2
    swap
    · obtain ⟨rfl, -⟩ := k2
      exact try_err _ _ (by simp only [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 rfl)
    rename_i c
    obtain ⟨⟨v, rfl, hv⟩, k2⟩ := k2
    have c : 5 ≤ b.val.length := by simpa using c
    have k2 : r2.at.val = 5 := by simpa using k2
    have g (j : Usize) (hj : j.val < 5) : v.index_usize j ⦃ y => (bytes b.val)[j.val]? = some (byte y) ⦄ :=
      spec_mono (array_index v j hj) fun y hy => by
        rw [hy, hv, List.drop_zero, bytes, List.getElem?_map, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (j := (5#usize).val) hj,
          List.getElem?_eq_getElem (by omega)]; rfl
    refine try_ok _ _ (spec_bind (g 1#usize (by decide)) fun x ex => ?_)
    have att : describe.read_attempts r2 b x ⦃ res r4 => r4.refusal = .Malformed ∧ r4.at.val ≤ b.length ∧ (res = .Err .Malformed ∨
        ∃ k, res = .Ok k ∧ (32 ≤ x.val % 64 → k.val = Rust.number (((bytes b.val).drop 5).take 2))) ⦄ := by
      unfold describe.read_attempts
      step as ⟨i, hi⟩
      split
      · refine spec_mono (reader_word_spec r2 b (by simp; omega)) ?_
        rintro ⟨res, r4⟩ ⟨m1, m2⟩
        split at m2
        · obtain ⟨⟨w, rfl, hw⟩, m2⟩ := m2
          exact ⟨m1.trans k1, by omega, .inr ⟨w, rfl, fun _ => k2 ▸ hw⟩⟩
        · exact ⟨m1.trans k1, by rw [m2.2]; simp; omega, .inl (k1 ▸ m2.1)⟩
      · exact (spec_ok _).2 ⟨k1, by simp; omega, .inr ⟨_, rfl, fun _ => by scalar_tac⟩⟩
    refine spec_bind att ?_
    rintro ⟨res, r4⟩ ⟨m1, m2, rfl | ⟨k, rfl, m3⟩⟩
    · exact try_err _ _ (by simp only [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 rfl)
    refine try_ok _ _ (spec_bind (g 4#usize (by decide)) fun l _ => ?_)
    simp only [lift, bind_tc_ok]
    refine spec_bind (reader_skip_spec r4 b _ m2) ?_
    rintro ⟨res, r6⟩ ⟨-, n2⟩
    split at n2
    swap
    · rw [n2.1, m1]
      exact try_err _ _ (by simp only [Sess.residual, bind_tc_ok]; exact (spec_ok _).2 rfl)
    rw [n2.1]
    refine try_ok _ _ (spec_bind (g 0#usize (by decide)) fun _ _ => spec_ite (fun _ => (spec_ok _).2 rfl) fun _ =>
      spec_bind (g 1#usize (by decide)) fun x' ex' => spec_bind (g 2#usize (by decide)) fun t et => spec_bind (g 3#usize (by decide)) fun n en => ?_)
    obtain rfl : x' = x := byte_injective (Option.some.inj (ex'.symm.trans ex))
    have u := h _ ex _ et _ en
    refine spec_bind (unfit x' t n k u) fun o e => ?_
    subst e; exact (spec_ok _).2 rfl
  unfold describe.Description.read
  refine spec_bind (reader_new_spec _) fun r ⟨h0, h1⟩ => spec_bind (row r h0 h1) ?_
  rintro ⟨_, _⟩ rfl
  exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 rfl)
end Rime.Tie.Seeded
