import Refine.Rime.Proof.Describe
/-! # Sizes with no row, and counts of attempts out of range -/
noncomputable section
namespace Rime.Tie
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Sess
open Common hiding fixed

theorem suite_any (x : U8) : params.Suite.of x ⦃ _ => True ⦄ := spec_mono (@suite_all { mode := .plain } x) fun _ _ => trivial
theorem serves_any (f : params.Form) (x t : U8) : describe.serves f x t ⦃ _ => True ⦄ :=
  spec_mono (@serves_iff { mode := .plain } f x t) fun _ _ => trivial
/-- Where no row is found, or the count does not fit the row that is found, there is no row. -/
theorem none_of (x t n : U8) (k : U16) (h : ∀ j s, (x % 32#u8 : Result U8) = ok j → params.Suite.of j = ok (some s) →
    params.Row.find s (core.convert.num.FromU16U8.from t) (core.convert.num.FromU16U8.from n) ⦃ r => ∀ row ∈ r,
      32 ≤ x.val % 64 ∧ (k.val ≤ t.val ∨ row.attempts.val < k.val) ⦄) : describe.row_of x t n k ⦃ o => o = none ⦄ := by
  obtain ⟨j, e0, -⟩ := spec_imp_exists (U8.rem_spec x (y := 32#u8) (by decide))
  obtain ⟨o, e1, -⟩ := spec_imp_exists (suite_any j)
  unfold describe.row_of
  cases o with
  | none => simp [e0, e1]
  | some s =>
    simp only [e0, e1, bind_tc_ok, branch_some, core.convert.IntoFrom.into]
    refine spec_bind (h j s e0 e1) fun r hr => ?_
    cases r with
    | none => simp
    | some row =>
      obtain ⟨c1, c2⟩ := hr row rfl
      obtain ⟨f, e⟩ : ∃ f, params.Row.form row = ok f := by unfold params.Row.form; cases row.suite <;> exact ⟨_, rfl⟩
      have no : describe.fits x t k row.attempts ⦃ r => r = false ⦄ := by
        unfold describe.fits
        step as ⟨i, hi⟩
        rw [if_neg (by scalar_tac)]
        simp only [lift, bind_tc_ok]
        split
        · exact (spec_ok _).2 (decide_eq_false (by scalar_tac))
        · exact (spec_ok _).2 rfl
      simp only [bind_tc_ok, branch_some, e]
      refine spec_bind (serves_any f x t) fun c _ => ?_
      split
      · exact spec_bind no fun _ a => by simp [a]
      · simp
theorem above_five : ∀ a : ℕ, a < 19 → (5 : ℤ) < ((lines' params.STOCK_65.val)[a]!)[1]! → (((lines' params.STOCK_65.val)[a]!)[0]!, ((lines' params.STOCK_65.val)[a]!)[1]!) ∈
    [((2 : ℤ), (6 : ℤ)), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6), (6, 6)] := by unfold params.STOCK_65; decide +kernel
theorem pair_cast {t n : ℕ} (h : ((t : ℤ), (n : ℤ)) ∈ [((2 : ℤ), (6 : ℤ)), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6), (6, 6)]) :
    (t, n) ∈ [(2, 6), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (5, 6), (6, 6)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ : t = _ ∧ n = _ := ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩ <;> simp
theorem unfit (x t n : U8) (k : U16) (h : Unfit x.val t.val n.val k.val) : describe.row_of x t n k ⦃ o => o = none ⦄ := by
  refine none_of x t n k fun j s e0 e1 => ?_
  have ours (F : Form) (c : ℕ) (s' : params.Suite) (hc : x.val % 32 = c) (h1 : 1 ≤ c ∧ c ≤ 13) (hs : params.SUITES.val[c - 1]? = some s') : s = s' := by
    obtain ⟨i, e, hi⟩ := spec_imp_exists (U8.rem_spec x (y := 32#u8) (by decide))
    obtain rfl : i = j := Result.ok_injective (e.symm.trans e0)
    have hi : i.val = c := hi.trans hc
    have := (suite_at x i s' (hi.trans hc.symm) (hi ▸ h1) (hi ▸ hs)).2
    exact Option.some.inj (Result.ok_injective (e1.symm.trans this))
  have sd : ∀ ρ ∈ stockRows, ρ.dist = .uniform := by decide +kernel
  have gd : ∀ ρ ∈ gaussRows, ρ.dist ≠ .uniform := by decide +kernel
  obtain ⟨hx, none, wide⟩ | ⟨c, low | ⟨ρ, hρ, h1, h2, h3⟩⟩ := h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    suffices params.Row.find s (core.convert.num.FromU16U8.from t) (core.convert.num.FromU16U8.from n) ⦃ r => r = .none ⦄ from
      spec_mono this fun r a => by simp [a]
    rcases hx with hx | hx | hx <;> simp only [hx] at none wide
    · obtain rfl := ours { mode := .plain } 1 .Masked65 hx (by decide) (by unfold params.SUITES; rfl)
      refine (@find_sizes { mode := .plain } _ _ _ (.inl rfl) nofun).resolve_left fun ⟨ρ, hρ, a, b, c⟩ => ?_
      rcases List.mem_append.1 hρ with m | m
      · exact none ρ m ⟨by simpa using b.symm, by simpa using c.symm⟩
      · simp [suiteName, gd ρ m] at a
    · obtain rfl := ours { mode := .plain } 2 .Flags65 hx (by decide) (by unfold params.SUITES; rfl)
      by_cases five : n.val ≤ 5
      · exact (@find_sizes { mode := .flags } _ _ _ ⟨rfl, by simpa using five⟩ nofun).resolve_left fun ⟨ρ, hρ, _, b, c⟩ =>
          none ρ hρ ⟨by simpa using b.symm, by simpa using c.symm⟩
      unfold params.Row.find
      simp only [lift, bind_tc_ok]
      refine spec_bind (@find_spec { mode := .plain } 13#usize (by decide) _ _ _) fun o h => ?_
      cases o with
      | none => simp
      | some w =>
        obtain ⟨a1, a2, a3⟩ := @lastAt_some { mode := .plain } _ _ _ _ h.symm
        rw [to_slice_val] at a1 a2 a3
        have := above_five w (by simpa [lines'] using a1) (by rw [a3]; simp; omega)
        rw [a2, a3] at this
        refine absurd ?_ (wide trivial)
        have et : (core.convert.num.FromU16U8.from t).val = t.val := by simp
        have en : (core.convert.num.FromU16U8.from n).val = n.val := by simp
        rw [et, en] at this
        exact pair_cast this
    · obtain rfl := ours { mode := .plain } 5 .Gaussian65 hx (by decide) (by unfold params.SUITES; rfl)
      refine (@find_sizes { mode := .plain } _ _ _ (.inr rfl) nofun).resolve_left fun ⟨ρ, hρ, a, b, c⟩ => ?_
      rcases List.mem_append.1 hρ with m | m
      · simp [suiteName, sd ρ m] at a
      · exact none ρ m ⟨by simpa using b.symm, by simpa using c.symm⟩
  · exact spec_mono (@find_any { mode := .plain } s _ _) fun _ _ _ _ => ⟨c, .inl low⟩
  · have at' (F : Form) (hρ : ρ ∈ listed) (hs : s = suiteName ρ) : params.Row.find s (core.convert.num.FromU16U8.from t)
        (core.convert.num.FromU16U8.from n) ⦃ r => ∀ row ∈ r, 32 ≤ x.val % 64 ∧ (k.val ≤ t.val ∨ row.attempts.val < k.val) ⦄ :=
      spec_mono (find_row hρ s hs _ _ (by simpa using h1.symm) (by simpa using h2.symm)) fun _ ⟨row, e, _, a⟩ _ a' => by
        cases e.symm.trans a'; exact ⟨c, .inr (a.attempts.trans_lt h3)⟩
    split_ifs at hρ with x1 x2 x5
    · exact at' { mode := .plain } (List.mem_append_left _ hρ) (by rw [ours { mode := .plain } 1 .Masked65 x1 (by decide) (by unfold params.SUITES; rfl)]; simp [suiteName, sd ρ hρ])
    · exact at' { mode := .flags } hρ (ours { mode := .plain } 2 .Flags65 x2 (by decide) (by unfold params.SUITES; rfl))
    · exact at' { mode := .plain } (List.mem_append_right _ hρ) (by rw [ours { mode := .plain } 5 .Gaussian65 x5 (by decide) (by unfold params.SUITES; rfl)]; simp [suiteName, gd ρ hρ])
    · cases hρ
theorem counted : Counted := fun x t n k => by
  obtain ⟨j, e0, -⟩ := spec_imp_exists (U8.rem_spec x (y := 32#u8) (by decide))
  obtain ⟨o, e1, -⟩ := spec_imp_exists (suite_any j)
  unfold describe.row_of
  cases o with
  | none => simp [e0, e1]
  | some s =>
    obtain ⟨r, e2, -⟩ := spec_imp_exists (@find_any { mode := .plain } s (core.convert.num.FromU16U8.from t) (core.convert.num.FromU16U8.from n))
    simp only [e0, e1, bind_tc_ok, branch_some, core.convert.IntoFrom.into, e2]
    cases r with
    | none => simp
    | some row =>
      obtain ⟨f, e⟩ : ∃ f, params.Row.form row = ok f := by unfold params.Row.form; cases row.suite <;> exact ⟨_, rfl⟩
      have ft : describe.fits x t k row.attempts ⦃ r => r = true → 32 ≤ x.val % 64 → t.val < k.val ∧ k.val ≤ row.attempts.val ⦄ := by
        unfold describe.fits
        step as ⟨i, hi⟩
        split
        · exact (spec_ok _).2 fun _ _ => by scalar_tac
        · simp only [lift, bind_tc_ok]
          split
          · exact (spec_ok _).2 fun a _ => ⟨by scalar_tac, by have := of_decide_eq_true a; scalar_tac⟩
          · exact (spec_ok _).2 nofun
      simp only [bind_tc_ok, branch_some, e]
      refine spec_bind (serves_any f x t) fun c _ => ?_
      split
      · refine spec_bind ft fun b a => ?_
        split
        · rename_i hb
          step as ⟨i, hi⟩
          step as ⟨l, hl⟩
          split
          · simp only [lift, bind_tc_ok]
            refine (spec_ok _).2 fun row' h c => ?_
            cases h
            exact ⟨by simp, (a hb c).1, j, s, row, rfl, e1, e2, (a hb c).2⟩
          · exact (spec_ok _).2 fun _ _ c => by scalar_tac
        · simp
      · simp
variable [Form] [rime.Ext]
theorem read_unfit (b : Slice U8) (h : ∀ x ∈ (bytes b.val)[1]?, ∀ t ∈ (bytes b.val)[2]?, ∀ n ∈ (bytes b.val)[3]?,
    Unfit x.val t.val n.val (Rust.number (((bytes b.val).drop 5).take 2))) : describe.Description.read b ⦃ r => r = .Err .Malformed ⦄ := by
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
    refine spec_bind (unfit x' t n k (Or.imp id (fun a => by rw [m3 a.1]; exact a) u)) fun o e => ?_
    subst e; exact (spec_ok _).2 rfl
  unfold describe.Description.read
  refine spec_bind (reader_new_spec _) fun r ⟨h0, h1⟩ => spec_bind (row r h0 h1) ?_
  rintro ⟨_, _⟩ rfl
  exact try_err _ _ (by simp only [Sess.residual]; exact (spec_ok _).2 rfl)
end Rime.Tie
