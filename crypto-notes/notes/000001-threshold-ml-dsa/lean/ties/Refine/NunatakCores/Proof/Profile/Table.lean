import Refine.NunatakCores.Proof.Profile.Numbers
/-! # Rows -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof
variable {p : Profile}

theorem nats_inj {ty} {a b : List (UScalar ty)} (h : nats a = nats b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => UScalar.eq_of_val_eq e) h
theorem row_ext {p p' : Profile} (h1 : p.form = p'.form) (h2 : p.n = p'.n) (h3 : p.f = p'.f) (h4 : p.stages = p'.stages)
    (h5 : p.slots.val = p'.slots.val) (h6 : p.approvers.val = p'.approvers.val) (h7 : constants p = constants p')
    (h8 : p.sealed = p'.sealed) : p = p' := by
  cases p; cases p'
  simp only [constants, List.cons_append, List.nil_append, List.cons.injEq] at *
  obtain ⟨a, b, c, d, e⟩ := h7
  simp only [Profile.mk.injEq]
  exact ⟨h1, h2, h3, h4, UScalar.eq_of_val_eq a, UScalar.eq_of_val_eq b, UScalar.eq_of_val_eq c, UScalar.eq_of_val_eq d,
    Aeneas.Std.Array.ext _ _ (nats_inj e), UScalar.eq_of_val_eq h5, UScalar.eq_of_val_eq h6, h8⟩
/-- The eight numbers of a row of the tables. -/
def eight (x : Array Usize 4#usize × Array Usize 4#usize) : List ℕ := nats x.1.val ++ nats x.2.val
theorem plain_spec (form : Form) (f : Usize) : profile.plain form f ⦃ r => r.map eight = table form false f.val ⦄ := by
  unfold profile.plain
  cases form <;> dsimp only <;> split
  all_goals first
    | (rename_i e; rw [e]; simp [eight, nats, table, Array.repeat, List.replicate])
    | (simp only [spec_ok, Option.map_none]; unfold table; split <;> simp_all)
theorem on_slots_spec (form : Form) (f : Usize) : profile.on_slots form f ⦃ r => r.map eight = table form true f.val ⦄ := by
  unfold profile.on_slots
  cases form <;> dsimp only <;> split
  all_goals first
    | (rename_i e; rw [e]; simp [eight, nats, table, Array.repeat, List.replicate])
    | (simp only [spec_ok, Option.map_none]; unfold table; split <;> simp_all)
theorem cuts_spec (s : Usize) : profile.cuts s ⦃ r => (r = true ↔ s.val = 1 ∨ s.val = 3 ∨ s.val = 6) ⦄ := by
  unfold profile.cuts
  split_ifs <;> simp only [spec_ok, decide_eq_true_eq, true_iff] <;> scalar_tac
theorem table_f {form : Form} {b : Bool} {f : ℕ} {l} (h : table form b f = some l) : 1 ≤ f ∧ f ≤ 8 ∧ f ≠ 5 ∧ f ≠ 7 ∧ (b = true → f ≠ 1 ∧ f ≠ 6) := by
  unfold table at h
  split at h <;> simp_all
theorem table_both {form : Form} {f : ℕ} {l} (h : table form true f = some l) : ∃ l', table form false f = some l' := by
  unfold table at h
  split at h <;> simp_all [table]
/-- The four reads of the digits. -/
theorem four_spec {β : Type} (d : Array Usize 4#usize) {k : Usize → Usize → Usize → Usize → Result β} {post : β → Prop}
    (h : ∀ a b c e, d.val = [a, b, c, e] → k a b c e ⦃ post ⦄) :
    (do let a ← Array.index_usize d 0#usize; let b ← Array.index_usize d 1#usize; let c ← Array.index_usize d 2#usize
        let e ← Array.index_usize d 3#usize; k a b c e) ⦃ post ⦄ := by
  have hl : d.val.length = 4 := by simp
  step as ⟨a', ha⟩
  step as ⟨b', hb⟩
  step as ⟨c', hc⟩
  step as ⟨e', he⟩
  refine h _ _ _ _ (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [ha, hb, hc, he]
@[step] theorem row_spec (W : Words64) (form : Form) (f n stages : Usize) : Profile.row form f n stages ⦃ r => ∀ p, r = some p ↔
    Row p ∧ p.form = form ∧ p.f = f ∧ p.n = n ∧ p.stages = stages ∧ p.slots.val = 1 ∧ p.approvers.val = 0 ∧ p.sealed = false ⦄ := by
  unfold Profile.row
  refine spec_bind (plain_spec form f) fun o ho => ?_
  cases o with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    refine fun p => ⟨nofun, ?_⟩
    rintro ⟨h, rfl, rfl, -, -, h5, -⟩
    have := h.row
    rw [h5] at this
    simp [← ho] at this
  | some x =>
    obtain ⟨digits, masks⟩ := x
    have hf := table_f ho.symm
    simp only [branch_some, bind_tc_ok]
    refine spec_bind (valid_spec W _) fun b hb => ?_
    simp only [Valid, UScalar.ofNatCore_val_eq] at hb
    split
    · refine spec_bind (cuts_spec stages) fun c hc => ?_
      split
      · refine four_spec digits fun a b' c' e hd => ?_
        have v := hb.1 ‹_›
        rw [spec_ok]
        intro p
        simp only [Option.some.injEq]
        have ec : ∀ p0 : Profile, p0.nonce_digits = a → p0.block_digits = b' → p0.middle = c' → p0.cell_bits = e → p0.masks = masks →
            table form false f.val = some (constants p0) := by
          rintro p0 rfl rfl rfl rfl rfl
          rw [← ho]; simp [eight, constants, hd, nats]
        refine ⟨?_, ?_⟩
        · rintro rfl
          exact ⟨⟨ec _ rfl rfl rfl rfl rfl, by dsimp only; omega, hc.1 ‹_›, .inl rfl, by simp; omega⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rintro ⟨h, h1, h2, h3, h4, h5, h6, h7⟩
          refine row_ext h1.symm h3.symm h2.symm h4.symm h5.symm h6.symm ?_ h7.symm
          have := h.row
          rw [h5, h1, h2] at this
          exact Option.some.inj ((ec _ rfl rfl rfl rfl rfl).symm.trans this)
      · rw [spec_ok]
        refine fun p => ⟨nofun, ?_⟩
        rintro ⟨h, -, -, -, rfl, -⟩
        exact absurd (hc.2 h.stages) ‹_›
    · rw [spec_ok]
      refine fun p => ⟨nofun, ?_⟩
      rintro ⟨h, -, rfl, rfl, -⟩
      have := h.holders
      exact absurd (hb.2 ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩) ‹_›
@[step] theorem packed_spec (W : Words64) (form : Form) (f stages : Usize) : Profile.packed form f stages ⦃ r => ∀ p, r = some p ↔
    Row p ∧ p.form = form ∧ p.f = f ∧ p.stages = stages ∧ 1 < p.slots.val ∧ p.approvers.val = 0 ∧ p.sealed = false ⦄ := by
  unfold Profile.packed
  refine spec_bind (on_slots_spec form f) fun o ho => ?_
  cases o with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
    refine fun p => ⟨nofun, ?_⟩
    rintro ⟨h, rfl, rfl, -, h5, -⟩
    have := h.row
    simp [h5, ← ho] at this
  | some x =>
    obtain ⟨digits, masks⟩ := x
    have hf := table_f ho.symm
    simp only [branch_some, bind_tc_ok]
    refine four_spec digits fun a b' c' e hd => ?_
    have ec : ∀ p0 : Profile, p0.nonce_digits = a → p0.block_digits = b' → p0.middle = c' → p0.cell_bits = e → p0.masks = masks →
        table form true f.val = some (constants p0) := by
      rintro p0 rfl rfl rfl rfl rfl
      rw [← ho]; simp [eight, constants, hd, nats]
    step as ⟨i, hi⟩
    step as ⟨n, hn⟩
    unfold Profile.row
    refine spec_bind (Pₘ := fun o : Option Profile => match o with
      | some r => r.form = form ∧ r.f = f ∧ r.n = n ∧ r.stages = stages ∧ r.approvers.val = 0 ∧ (stages.val = 1 ∨ stages.val = 3 ∨ stages.val = 6) ∧
        r.sealed = false
      | none => ¬ (stages.val = 1 ∨ stages.val = 3 ∨ stages.val = 6)) ?_ fun o1 h1 => ?_
    · refine spec_bind (plain_spec form f) fun o ho' => ?_
      obtain ⟨l', hl⟩ := table_both ho.symm
      cases o with
      | none => simp [hl] at ho'
      | some y =>
        obtain ⟨d', m'⟩ := y
        simp only [branch_some, bind_tc_ok]
        refine spec_bind (valid_spec W _) fun b hb => ?_
        simp only [Valid, UScalar.ofNatCore_val_eq] at hb
        have ch : (n.val - 1).choose f.val ≤ 2 ^ 22 := by
          have : f.val = 2 ∨ f.val = 3 ∨ f.val = 4 ∨ f.val = 8 := by have := hf.2.2.2.2 rfl; omega
          rw [hn, hi]
          rcases this with e | e | e | e <;> rw [e] <;> decide +kernel
        rw [if_pos (hb.2 ⟨by omega, by omega, by omega, ch, by omega, by omega, by omega⟩)]
        refine spec_bind (cuts_spec stages) fun c hc => ?_
        split
        · refine four_spec d' fun _ _ _ _ _ => ?_
          rw [spec_ok]
          exact ⟨rfl, rfl, rfl, rfl, rfl, hc.1 ‹_›, rfl⟩
        · rw [spec_ok]
          exact mt hc.2 ‹_›
    · cases o1 with
      | none =>
        simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]
        refine fun p => ⟨nofun, ?_⟩
        rintro ⟨h, -, -, rfl, -⟩
        exact absurd h.stages h1
      | some r =>
        obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := h1
        simp only [branch_some, bind_tc_ok]
        step as ⟨s, hs⟩
        intro p
        simp only [Option.some.injEq]
        have ch : (n.val - 1).choose f.val ≤ 2 ^ 22 := by
          have : f.val = 2 ∨ f.val = 3 ∨ f.val = 4 ∨ f.val = 8 := by have := hf.2.2.2.2 rfl; omega
          rw [hn, hi]
          rcases this with e | e | e | e <;> rw [e] <;> decide +kernel
        refine ⟨?_, ?_⟩
        · rintro rfl
          refine ⟨⟨?_, ?_, r4 ▸ r6, .inr ?_, ?_⟩, r1, r2, r4, by dsimp only; omega, r5, r7⟩
          · dsimp only
            rw [r1, r2, decide_eq_true (show 1 < s.val by omega)]
            exact ec _ rfl rfl rfl rfl rfl
          · dsimp only; rw [r2, r3]; exact ⟨by omega, by omega, ch⟩
          · dsimp only; rw [r2, r3]; omega
          · dsimp only; rw [r2, r3]; omega
        · rintro ⟨h, h1, h2, h4, h5, h6, h7⟩
          have hs' := h.slots
          refine row_ext (r1.trans h1.symm) (r3.trans (UScalar.eq_of_val_eq (by rw [← h2] at hi; omega))) (r2.trans h2.symm) (r4.trans h4.symm)
            (by dsimp only; rw [← h2] at hs; omega) (by dsimp only; omega) ?_ (r7.trans h7.symm)
          have := h.row
          rw [decide_eq_true h5, h1, h2] at this
          exact Option.some.inj ((ec _ rfl rfl rfl rfl rfl).symm.trans this)
theorem row_zero (p : Profile) : Row p ↔ Row { p with approvers := 0#usize } ∧ p.approvers.val + p.f.val < p.n.val :=
  ⟨fun h => ⟨⟨h.row, h.holders, h.stages, h.slots, by have := h.approvers; simp; omega⟩, h.approvers⟩,
    fun ⟨h, a⟩ => ⟨h.row, h.holders, h.stages, h.slots, a⟩⟩
theorem validPlain_spec (W : Words64) (p : Profile) (z : p.sealed = false) : Profile.valid p ⦃ r => (r = true ↔ Row p) ⦄ := by
  unfold Profile.valid
  rw [if_neg (by simp [z])]
  refine spec_bind (row_spec W ..) fun o ho => ?_
  refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ profileEq_eq ..) fun b hb => ?_
  have last : Row { p with approvers := 0#usize } →
      (do let i ← p.n - p.f; ok (decide (p.approvers < i)) : Result Bool) ⦃ r => (r = true ↔ Row p) ⦄ := fun h => by
    have := h.holders
    dsimp only at this
    step as ⟨i, hi⟩
    rw [row_zero, decide_eq_true_iff]
    simp only [h, true_and]
    scalar_tac
  split
  · exact last ((ho _).1 (by simpa [hb] using ‹b = true›)).1
  · refine spec_bind (packed_spec W ..) fun o' ho' => ?_
    refine spec_bind (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec _ profileEq_eq ..) fun b' hb' => ?_
    split
    · exact last ((ho' _).1 (by simpa [hb'] using ‹b' = true›)).1
    · rw [spec_ok]
      refine ⟨nofun, fun h => ?_⟩
      have h0 := ((row_zero p).1 h).1
      have := h.slots_le
      by_cases c : p.slots.val = 1
      · exact absurd (by rw [hb]; exact decide_eq_true ((ho _).2 ⟨h0, rfl, rfl, rfl, rfl, c, rfl, z⟩)) ‹¬ b = true›
      · exact absurd (by rw [hb']; exact decide_eq_true ((ho' _).2 ⟨h0, rfl, rfl, rfl, by dsimp only; omega, rfl, z⟩)) ‹¬ b' = true›
@[step] theorem validRow_spec (W : Words64) (p : Profile) : Profile.valid p ⦃ r => (r = true ↔ Row p) ⦄ := by
  cases z : p.sealed
  · exact validPlain_spec W p z
  · unfold Profile.valid
    rw [if_pos z, ← row_sealed p false]
    exact validPlain_spec W _ rfl
@[step] theorem approved_by_spec (W : Words64) (p : Profile) (a : Usize) :
    Profile.approved_by p a ⦃ r => r = if Row { p with approvers := a } then some { p with approvers := a } else none ⦄ := by
  unfold Profile.approved_by
  refine spec_bind (validRow_spec W _) fun b hb => ?_
  split
  · rw [if_pos (hb.1 ‹_›), spec_ok]
  · rw [if_neg (mt hb.2 ‹_›), spec_ok]

end Refine.NunatakCores.Proof
