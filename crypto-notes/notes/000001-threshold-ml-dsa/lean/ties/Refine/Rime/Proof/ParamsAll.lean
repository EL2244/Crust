import Refine.Rime.Proof.Params
/-! # Row::find returns at each suite and size -/
noncomputable section
namespace Rime.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime

/-- The line begins with sizes t and n, and t is at most n. -/
def Sane (x : List ℤ) : Prop := 0 ≤ x[0]! ∧ x[0]! ≤ x[1]! ∧ x[1]! < 1000
instance (x : List ℤ) : Decidable (Sane x) := by unfold Sane; infer_instance
theorem basic_any (s : params.Suite) (x : Slice I64) (hl : 12 ≤ x.val.length) (h : Sane (ints x.val)) :
    params.basic s x ⦃ r => r.suite = s ∧ r.bases.val = [] ∧ r.places.val.length = 1 ⦄ := by
  have g (k : Usize) (hk : k.val < 12) : x.index_usize k ⦃ y => y.val = (ints x.val)[k.val]! ⦄ :=
    spec_mono (slice_index x k (by omega)) fun y hy => by rw [hy, ints_get]
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨u, eu⟩ : ∃ u, params.Suite.set s = ok u := by cases s <;> exact ⟨_, rfl⟩
  unfold params.basic
  simp only [eu, bind_tc_ok, lift]
  refine spec_bind (show (if u = 65#u8 then ok params.ML_DSA_65 else ok params.ML_DSA_87 : Result params.Level) ⦃ _ => True ⦄ by split <;> simp)
    fun lv _ => spec_bind (g 0#usize (by decide)) fun t ht => spec_bind (g 1#usize (by decide)) fun n hn =>
    spec_bind (g 5#usize (by decide)) fun v _ => spec_bind (g 7#usize (by decide)) fun m _ =>
    spec_bind (g 8#usize (by decide)) fun o _ => spec_bind (g 11#usize (by decide)) fun b _ =>
    spec_bind (g 2#usize (by decide)) fun p _ => spec_bind (g 3#usize (by decide)) fun p' _ =>
    spec_bind (g 4#usize (by decide)) fun k _ => spec_bind (g 6#usize (by decide)) fun h _ =>
    spec_bind (g 9#usize (by decide)) fun l _ => spec_bind (g 10#usize (by decide)) fun f _ => ?_
  have ht : t.val = (ints x.val)[0]! := ht
  have hn : n.val = (ints x.val)[1]! := hn
  have et := ucast (ty := .U16) t (k := t.val.toNat) (by omega) (by omega) (by simp)
  have en := ucast (ty := .U16) n (k := n.val.toNat) (by omega) (by omega) (by simp)
  have le : (IScalar.hcast .U16 t).val ≤ (IScalar.hcast .U16 n).val := by omega
  have lt : (IScalar.hcast .U16 n).val < 1000 := by omega
  step as ⟨a, ha⟩
  step as ⟨a', ha'⟩
  step as ⟨c, hc⟩
  refine spec_bind (show params.lcm _ ⦃ _ => True ⦄ by unfold params.lcm; split <;> simp) fun d _ => (spec_ok _).2 ⟨rfl, rfl, by simp [alloc.slice.Slice.into_vec, Array.make]⟩
theorem array_basic {W : Usize} (hW : 12 ≤ W.val) (s : params.Suite) (x : Array I64 W) (h : Sane (ints x.val)) :
    params.basic s x.to_slice ⦃ r => r.suite = s ∧ r.bases.val = [] ∧ r.places.val.length = 1 ⦄ :=
  basic_any s _ (by simpa using hW) (by simpa using h)
theorem flags_any (s) (x : Array I64 13#usize) (h : Sane (ints x.val)) : params.flags_first s x ⦃ r => r.suite = s ⦄ := by
  unfold params.flags_first
  simp only [lift, bind_tc_ok]
  refine spec_bind (array_basic (by decide) s x h) fun r hr => ?_
  step; exact hr.1
theorem shaped_any (s) (x : Array I64 13#usize) (h : Sane (ints x.val)) : params.shaped s x ⦃ r => r.suite = s ⦄ := by
  obtain ⟨f, ef⟩ : ∃ f, params.Suite.form s = ok f := by cases s <;> exact ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, params.Form.Insts.CoreCmpPartialEqForm.eq f .Flags = ok b := ⟨_, rfl⟩
  have g (k : Usize) (hk : k.val < 13) : x.index_usize k ⦃ y => y.val = (ints x.val)[k.val]! ⦄ :=
    spec_mono (array_index x k (by simpa using hk)) fun y hy => by rw [hy, ints_get]
  unfold params.shaped
  simp only [ef, eb, lift, bind_tc_ok]
  refine spec_bind (show (if b = true then x.index_usize 3#usize else x.index_usize 2#usize) ⦃ _ => True ⦄ by
      split <;> exact spec_mono (g _ (by decide)) fun _ _ => trivial) fun k _ =>
    spec_bind (g _ (by decide)) fun t ht => spec_bind (g _ (by decide)) fun n hn => spec_bind (g _ (by decide)) fun _ _ =>
    spec_bind (g _ (by decide)) fun _ _ => spec_bind (g _ (by decide)) fun _ _ => spec_bind (g _ (by decide)) fun _ _ =>
    spec_bind (array_basic (by decide) s _ ?_) fun r hr => spec_bind (g _ (by decide)) fun _ _ => spec_bind (g _ (by decide)) fun _ _ =>
    spec_bind (g _ (by decide)) fun _ _ => spec_bind (g _ (by decide)) fun _ _ => spec_bind (g _ (by decide)) fun _ _ => (spec_ok _).2 hr.1
  have ht : t.val = (ints x.val)[0]! := ht
  have hn : n.val = (ints x.val)[1]! := hn
  show 0 ≤ t.val ∧ t.val ≤ n.val ∧ n.val < 1000
  rw [ht, hn]; exact h
theorem estimates_any (s) (x : Array I64 19#usize) (h : Sane (ints x.val)) : params.with_estimates s x ⦃ r => r.suite = s ⦄ := by
  unfold params.with_estimates
  simp only [lift, bind_tc_ok]
  refine spec_bind (array_basic (by decide) s x h) fun r hr => ?_
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step*
theorem columns_any (s) (x : Array I64 23#usize) (h : Sane (ints x.val)) : params.with_columns s x ⦃ r => r.suite = s ⦄ := by
  have := usize_big
  have count : params.with_columns_loop0 x 0#usize ⦃ c => c.val ≤ 6 ⦄ := by
    unfold params.with_columns_loop0
    refine loop.spec_decr_nat (fun c => 6 - c.val) (fun c => c.val ≤ 6) _ _ _ (fun c hc => ?_) (by simp)
    unfold params.with_columns_loop0.body
    split
    · step*
    · exact (spec_ok _).2 hc
  unfold params.with_columns
  simp only [lift, bind_tc_ok]
  refine spec_bind (array_basic (by decide) s x h) fun r hr => ?_
  step; step; step; step; step
  refine spec_bind count fun c hc => ?_
  step as ⟨e, he⟩
  refine spec_bind (?_ : params.with_columns_loop1 ⟨0#usize, e⟩ x r.bases c ⦃ _ => True ⦄) fun _ _ => (spec_ok _).2 hr.1
  unfold params.with_columns_loop1
  refine index_loop _ (fun j (v : alloc.vec.Vec U8) => v.val.length = j) _ _ _ _ (by simp) (by simp [hr.2.1]) ?_ ?_
  · intro i it it' v hi e' hv
    unfold nextOf at e'
    unfold params.with_columns_loop1.body
    simp only [e', bind_tc_ok, lift]
    step as ⟨m, hm⟩
    have : m.val < 6 := by have := Nat.mod_lt i.val (show 0 < c.val by omega); omega
    step*
  · intro it it' v e' _
    unfold nextOf at e'
    unfold params.with_columns_loop1.body
    simp [e']
theorem open_any (x : Array I64 32#usize) (h : Sane (ints x.val)) : params.open x ⦃ r => r.suite = .Open65 ⦄ := by
  have := usize_big
  unfold params.open
  refine spec_bind (array_index x 0#usize (by decide)) fun a ha => spec_bind (array_index x 1#usize (by decide)) fun b hb => ?_
  step; step; step; step; step; step
  simp only [lift, bind_tc_ok]
  refine spec_bind (array_basic (by decide) _ _ (by
    simp only [Sane, ints_get] at h ⊢; simpa [ha, hb] using h)) fun r hr => ?_
  refine spec_bind (?_ : params.open_loop ⟨0#usize, 4#usize⟩ x _ ⦃ _ => True ⦄) fun _ _ => (spec_ok _).2 hr.1
  unfold params.open_loop
  refine index_loop _ (fun j (v : alloc.vec.Vec params.Place) => v.val.length ≤ j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e' hv
    have hi : i.val < 4 := hi
    unfold nextOf at e'
    unfold params.open_loop.body
    simp only [e', bind_tc_ok, lift]
    step*
    exact ⟨_, rfl, by simp [*]⟩
  · intro it it' v e' _
    unfold nextOf at e'
    unfold params.open_loop.body
    simp [e']
theorem clear_any (s) (x : Array I64 13#usize) (h : Sane (ints x.val)) : params.clear s x ⦃ r => r.suite = s ⦄ := by
  unfold params.clear
  refine spec_bind (array_index x 0#usize (by decide)) fun a ha => spec_bind (array_index x 1#usize (by decide)) fun b hb => ?_
  step; step; step; step; step; step; step; step
  simp only [lift, bind_tc_ok]
  refine spec_bind (array_basic (by decide) _ _ (by
    simp only [Sane, ints_get] at h ⊢; simpa [ha, hb] using h)) fun r hr => ?_
  have one := hr.2.2
  step
  · cases decide (r.n > r.t) <;> simp [core.convert.num.FromU64Bool.from, U64.max, U64.numBits]
  step; step; step
  step as ⟨q, back, hq, hb⟩
  step; step
  step
  · simp [hb, one]
  exact hr.1
/-- A line that find gives, passed to a function that keeps the suite. -/
theorem found {W N : Usize} (hW : 2 ≤ W.val) (T : Array (Array I64 W) N) (hT : ∀ a < T.val.length, Sane ((lines' T.val)[a]!)) (t n : U16)
    (s : params.Suite) (k : Array I64 W → Result params.Row) (hk : ∀ x, Sane (ints x.val) → k x ⦃ r => r.suite = s ⦄) :
    (do let o ← params.find T.to_slice t n
        let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
        match cf with
        | .Continue w => do let x ← T.index_usize w; let r ← k x; ok (some r)
        | .Break e => core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual params.Row e)
      ⦃ r => ∀ row ∈ r, row.suite = s ⦄ := by
  refine spec_bind (find_spec hW _ t n) fun o ho => ?_
  cases o with
  | none => simp
  | some w =>
    have h1 : w.val < T.val.length := by simpa [lines'] using (lastAt_some ho.symm).1
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (array_index _ w (by simpa using h1)) fun x hx => spec_bind (hk x (by rw [hx, ← lines_get _ h1]; exact hT _ h1))
      fun r h => (spec_ok _).2 fun row hr => Option.some.inj hr ▸ h
theorem find_any (s : params.Suite) (t n : U16) : params.Row.find s t n ⦃ r => ∀ row ∈ r, row.suite = s ⦄ := by
  have b {W : Usize} (hW : 12 ≤ W.val) (s) (x : Array I64 W) (h : Sane (ints x.val)) : params.basic s x.to_slice ⦃ r => r.suite = s ⦄ :=
    spec_mono (array_basic hW s x h) fun _ a => a.1
  have s65 : ∀ a < params.STOCK_65.val.length, Sane ((lines' params.STOCK_65.val)[a]!) := by unfold params.STOCK_65; decide +kernel
  have s87 : ∀ a < params.STOCK_87.val.length, Sane ((lines' params.STOCK_87.val)[a]!) := by unfold params.STOCK_87; decide +kernel
  have h65 : ∀ a < params.SHAPED_65.val.length, Sane ((lines' params.SHAPED_65.val)[a]!) := by unfold params.SHAPED_65; decide +kernel
  have h87 : ∀ a < params.SHAPED_87.val.length, Sane ((lines' params.SHAPED_87.val)[a]!) := by unfold params.SHAPED_87; decide +kernel
  unfold params.Row.find
  cases s <;> simp only [lift, bind_tc_ok]
  all_goals try (split; swap; · simp)
  · exact found (by decide) _ s65 t n _ (fun x => params.basic _ x.to_slice) (b (by decide) _)
  · exact found (by decide) _ s65 t n _ _ (flags_any _)
  · exact found (by decide) _ s87 t n _ (fun x => params.basic _ x.to_slice) (b (by decide) _)
  · exact found (by decide) _ s87 t n _ _ (flags_any _)
  · exact found (by decide) _ (by unfold params.MASKED_65; decide +kernel) t n _ (fun x => params.basic _ x.to_slice) (b (by decide) _)
  · exact found (by decide) _ (by unfold params.MASKED_87; decide +kernel) t n _ (fun x => params.basic _ x.to_slice) (b (by decide) _)
  · exact found (by decide) _ (by unfold params.ESTIMATES_65; decide +kernel) t n _ _ (estimates_any _)
  · exact found (by decide) _ (by unfold params.ESTIMATES_87; decide +kernel) t n _ _ (estimates_any _)
  · exact found (by decide) _ (by unfold params.OPEN_65; decide +kernel) t n _ _ open_any
  · exact found (by decide) _ (by unfold params.STAMPED_87; decide +kernel) t n _ _ (columns_any _)
  · exact found (by decide) _ s65 t n _ _ (flags_any _)
  · exact found (by decide) _ s87 t n _ _ (flags_any _)
  · exact found (by decide) _ (by unfold params.PLAIN_87; decide +kernel) t n _ _ (columns_any _)
  · exact found (by decide) _ (by unfold params.CLEAR_65; decide +kernel) t n _ _ (clear_any _)
  · exact found (by decide) _ (by unfold params.CLEAR_87; decide +kernel) t n _ _ (clear_any _)
  · exact found (by decide) _ h65 t n _ _ (shaped_any _)
  · exact found (by decide) _ h87 t n _ _ (shaped_any _)
  · exact found (by decide) _ h65 t n _ _ (shaped_any _)
  · exact found (by decide) _ h87 t n _ _ (shaped_any _)
end Rime.Tie
