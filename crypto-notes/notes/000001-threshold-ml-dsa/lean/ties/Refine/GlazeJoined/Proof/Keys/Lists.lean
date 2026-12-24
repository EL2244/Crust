import Refine.GlazeJoined.Statement.Keys
import Refine.GlazeJoined.Proof.Rows
import Refine.GlazeJoined.Proof.Wire
import Refine.GlazeJoined.Proof.Steer.Rate
import Refine.Glaze.Proof.Listed.Load
import Refine.GlazeDealer.Proof.Groups.Tests
/-! # The calls on lists -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)

/-- A loop on 0..b, where a turn may end it. -/
theorem exit_loop {σ β : Type} (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop) (b : Usize) (s : σ) (h0 : I 0 s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → nextOf it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => (∃ s', r = cont (it', s') ∧ I (i.val + 1) s') ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it it' s, nextOf it = ok (none, it') → I b.val s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ :=
  span_loop stepsSize body I post _ b s h0 (fun i it it' s _ => hs i it it' s) fun it it' s e h => hd it it' s e (by simpa using h)
theorem array_eq' {T : Type} [DecidableEq T] {N : Usize} (inst : core.cmp.PartialEq T T) (h : ∀ x y, inst.ne x y = ok (decide (x ≠ y))) (a b : Std.Array T N) :
    core.array.equality.PartialEqArray.eq inst a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec inst a.to_slice b.to_slice fun x y => by rw [h, spec_ok, decide_eq_true_iff])
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  rw [← e', ← e]
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
theorem mem_nats {ty} {l : List (UScalar ty)} {x : UScalar ty} : x ∈ l ↔ x.val ∈ nats l := by
  rw [nats, List.mem_map]
  exact ⟨fun m => ⟨x, m, rfl⟩, fun ⟨a, m, e⟩ => UScalar.eq_of_val_eq e ▸ m⟩
theorem ints_inj {ty} {a b : List (IScalar ty)} (h : ints a = ints b) : a = b :=
  List.map_injective_iff.2 (fun _ _ e => IScalar.eq_of_val_eq e) h
/-- Number and form name one row. -/
theorem _root_.Refine.GlazeJoined.RowAt.unique {f n r r'} (h : RowAt f n r) (h' : RowAt f n r') : r = r' := by
  have all : ∀ x ∈ allRows, ∀ y ∈ allRows, x.1[0]! = y.1[0]! → x = y := by decide +kernel
  have e := all _ h.1.1 _ h'.1.1 (by simp [columns, h.2.1, h'.2.1])
  have b := h.1.2.1.trans h'.1.2.1.symm
  have fm := h.2.2.trans h'.2.2.symm
  obtain ⟨u, v, w⟩ : ∃ u v, ints r.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  obtain ⟨u', v', w'⟩ : ∃ u v, ints r'.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  simp only [columns, w, w', List.cons_append, List.nil_append, Prod.mk.injEq, List.cons.injEq, Nat.cast_inj, and_true] at e
  obtain ⟨⟨e0, e1, rfl, rfl, e⟩, g⟩ := e
  have w := Aeneas.Std.Array.ext _ _ (ints_inj (w.trans w'.symm))
  have g := Aeneas.Std.Array.ext _ _ (ints_inj g)
  have e1 : r.core.format = r'.core.format := by cases a : r.core.format <;> cases b : r'.core.format <;> simp_all [Glaze.Centred.formatOf]
  simp only [← UScalar.eq_equiv, ← IScalar.eq_equiv] at e e0 b
  obtain ⟨⟨⟩⟩ := r; obtain ⟨⟨⟩⟩ := r'
  simp_all
theorem formed_at (n : U8) (f) : rows.formed n f ⦃ o => ∀ r, o = some r ↔ RowAt f n.val r ⦄ := by
  refine spec_mono (rowsHold.1 n f) fun o ⟨a, b⟩ r => ⟨fun e => ?_, fun h => ?_⟩
  · obtain ⟨x, y, z⟩ := a r e; exact ⟨x, by rw [y], z⟩
  · obtain _ | r' := o
    · refine absurd (h.2.2 ▸ h.1.2.2) (b.1 rfl _ h.1.1 ?_)
      simp [columns, h.2.1]
    · obtain ⟨x, y, z⟩ := a r' rfl; rw [RowAt.unique ⟨x, by rw [y], z⟩ h]
theorem row_groups {n f r} (e : rows.formed n f = ok (some r)) : ∃ x, rows.row n = ok (some x) ∧ x.groups = r.groups := by
  unfold rows.formed at e
  obtain ⟨o, eo, e⟩ := bind_ok e
  obtain _ | l := o <;> simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual] at e
  · cases ok_inj e
  obtain ⟨o, eo, e⟩ := bind_ok e
  obtain _ | x := o <;> simp only [bind_tc_ok] at e
  · cases ok_inj e
  refine ⟨x, eo, ?_⟩
  obtain ⟨i, -, e⟩ := bind_ok e
  split at e
  · obtain ⟨b, -, e⟩ := bind_ok e
    split at e
    · obtain ⟨b, -, e⟩ := bind_ok e
      split at e <;> cases ok_inj e; rfl
    · cases ok_inj e; rfl
  · cases ok_inj e; rfl
theorem group_read (r : rows.Row) : Array.index_usize r.groups 0#usize ⦃ x => x.val = groupSize r ⦄ := by
  step with read_spec r.groups 0#usize (by simp) as ⟨x, e⟩
  rw [e, groupSize, getElem!_pos (ints _) 0 (by simp), getElem!_pos _ _ (by simp)]; simp [ints]
theorem form_eq (a b : form.Form) : form.Form.Insts.CoreCmpPartialEqForm.eq a b = ok (decide (a = b)) := by
  obtain ⟨a, a'⟩ := a; obtain ⟨b, b'⟩ := b
  unfold form.Form.Insts.CoreCmpPartialEqForm.eq
  split <;> simp_all
theorem format_eq (a b : glaze.params.Format) : glaze.params.Format.Insts.CoreCmpPartialEqFormat.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [glaze.params.Format.Insts.CoreCmpPartialEqFormat.eq, read_discriminant, glaze.params.Format.read_discriminant]
theorem has8 (s : Slice U8) (n) : core.slice.Slice.contains core.cmp.PartialEqU8 s n = ok (decide (n ∈ s.val)) := by
  convert contains_eq core.cmp.PartialEqU8 (fun x y => by simp [core.cmp.impls.PartialEqU8.eq]) s n
theorem row_spec (l : keys.List) (n) : l.row n ⦃ o => ∀ r, o = some r ↔ n ∈ l.rows.val ∧ RowAt l.form n.val r ⦄ := by
  unfold keys.List.row
  simp only [has8, bind_tc_ok, deref_val]
  split <;> rename_i c
  · exact spec_mono (formed_at n l.form) fun o h r => (h r).trans (and_iff_right (of_decide_eq_true c)).symm
  · exact (spec_ok _).2 fun r => ⟨nofun, fun h => absurd (decide_eq_true h.1) c⟩
theorem row_at {l : keys.List} {n r} (e : l.row n = ok (some r)) : n ∈ l.rows.val ∧ RowAt l.form n.val r := by
  have := row_spec l n; rw [e, spec_ok] at this; exact (this r).1 rfl
theorem serves_spec (l : keys.List) (r) (set : Slice Usize) : l.serves r set ⦃ b => b = true ↔ Serves l r (nats set.val) ⦄ := by
  unfold keys.List.serves Serves
  have c32 (s : Slice U32) (n) : core.slice.Slice.contains core.cmp.PartialEqU32 s n = ok (decide (n ∈ s.val)) := by
    convert contains_eq core.cmp.PartialEqU32 (fun x y => by simp [core.cmp.impls.PartialEqU32.eq]) s n
  step as ⟨b, eb⟩
  refine spec_bind (Pₘ := fun k : Bool => k = true ↔ l.sets.val = [] ∨ setMask (nats set.val) ∈ nats l.sets.val) ?_ fun k ek => ?_
  · split <;> rename_i c
    · exact (spec_ok _).2 ⟨fun _ => .inl (by simpa [eb] using c), fun _ => rfl⟩
    · step with Glaze.Start.mask_spec set as ⟨m, em⟩
      rw [c32, spec_ok, decide_eq_true_iff, deref_val, mem_nats, em]
      exact (or_iff_right (by simpa [eb] using c)).symm
  simp only [has8, form_eq, bind_tc_ok, deref_val]
  by_cases a : r.core.number ∈ l.rows.val <;> by_cases b : r.form = l.form <;> by_cases c : set.len = r.core.signers <;>
    simp [a, b, c, ek, show set.val.length = r.core.signers.val ↔ set.len = r.core.signers by simp [UScalar.eq_equiv]]

theorem sets_loop (c : glaze.params.Row) (hc : c.n.val < 32) (sets : Slice U32) (b : Bool) (sizes : U64) : let S := nats sets.val
    keys.List.formed_loop0_loop0 ⟨0#usize, sets.len⟩ sets c b sizes ⦃ x => x = true ↔ b = true ∧ S.Pairwise (· < ·) ∧
      ∀ s ∈ S, s < 2 ^ c.n.val ∧ sizes.val.testBit #{i ∈ range 32 | s.testBit i} ⦄ := by
  intro S
  unfold keys.List.formed_loop0_loop0
  refine index_loop _ (fun u (x : Bool) => x = true ↔ b = true ∧ (∀ i < u, i ≠ 0 → S[i - 1]! < S[i]!) ∧
    ∀ i < u, S[i]! < 2 ^ c.n.val ∧ sizes.val.testBit #{j ∈ range 32 | (S[i]!).testBit j}) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < sets.val.length := by simpa using hi
    simp only [keys.List.formed_loop0_loop0.body, e, bind_tc_ok, lift]
    step with step_up sets i hi as ⟨up, eu⟩
    step with slice_read sets i hi as ⟨x, ex⟩
    step as ⟨m, em⟩
    have em : m.val = c.n.val := by rw [em]; exact Nat.mod_eq_of_lt hc
    step as ⟨y, ey⟩
    have test : y = 0#u32 ↔ x.val < 2 ^ c.n.val := by
      rw [UScalar.eq_equiv, ey, em, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_zero_iff_lt (by positivity)
    refine spec_bind (Pₘ := fun k : Bool => k = true ↔ S[i.val]! < 2 ^ c.n.val ∧
      sizes.val.testBit #{j ∈ range 32 | (S[i.val]!).testBit j}) ?_ fun k ek => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · rw [nats_get _ _ hi, ← ex]
      split <;> rename_i c2
      swap
      · exact (spec_ok _).2 ⟨nofun, fun x => absurd (test.2 x.1) c2⟩
      step with slice_read sets i hi as ⟨x', ex'⟩
      obtain rfl : x = x' := ex.trans ex'.symm
      have lt := List.length_filter_le x.val.testBit (List.range 32)
      rw [List.length_range] at lt
      obtain ⟨n, e1, en⟩ : ∃ n, core.num.U32.count_ones x = ok n ∧ n.val = ((List.range 32).filter x.val.testBit).length :=
        ⟨_, rfl, Nat.mod_eq_of_lt (lt.trans_lt (by norm_num))⟩
      rw [e1, bind_tc_ok]
      have en : n.val = #{j ∈ range 32 | x.val.testBit j} := by
        rw [en, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.toFinset_filter, List.toFinset_range]
      have : n.val ≤ 32 := en ▸ (card_filter_le _ _).trans_eq (card_range 32)
      step as ⟨w, ew⟩
      rw [← en, decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_and, ew, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod,
        Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_iff]
      exact ⟨fun x => ⟨test.1 c2, x⟩, fun x => x.2⟩
    · simp only [Bool.and_eq_true, h, eu, ek, Nat.forall_lt_succ_right]
      exact ⟨fun ⟨⟨⟨a, b, c⟩, d⟩, e⟩ => ⟨a, ⟨b, d⟩, c, e⟩, fun ⟨a, ⟨b, d⟩, c, e⟩ => ⟨⟨⟨a, b, c⟩, d⟩, e⟩⟩
  · intro it it' o e h
    simp only [keys.List.formed_loop0_loop0.body, e, bind_tc_ok]
    have len : (Slice.len sets).val = S.length := by simp [S]
    exact (spec_ok _).2 ⟨_, rfl, by rw [rises, each, ← len]; exact h⟩

/-- The row is of the class of c. -/
def Kin (r c : rows.Row) : Prop := r.core.format = c.core.format ∧ r.core.widths = c.core.widths ∧ r.core.t = c.core.t ∧ r.core.n = c.core.n ∧
  groupSize r = groupSize c
theorem formed_spec (f) (rows : Slice U8) (sets : Slice U32) : keys.List.formed f rows sets ⦃ o => o.map (fun l => (l.form, l.rows.val, l.sets.val)) =
    if CheckList f (nats rows.val) (nats sets.val) then some (f, rows.val, sets.val) else none ⦄ := by
  set X := nats rows.val with hX
  have no (h : ¬ CheckList f X (nats sets.val)) : (none : Option keys.List).map (fun l => (l.form, l.rows.val, l.sets.val)) =
    if CheckList f X (nats sets.val) then some (f, rows.val, sets.val) else none := by rw [if_neg h]; rfl
  have mem (i : ℕ) (hi : i < rows.val.length) : (rows.val[i]!).val ∈ X := by
    rw [← nats_get _ _ hi, getElem!_pos _ _ (by simpa using hi)]; exact List.getElem_mem _
  unfold keys.List.formed
  step as ⟨b, eb⟩
  split <;> rename_i c0
  · exact (spec_ok _).2 (no fun h => h.1 (by simp_all [nats]))
  have l0 : 0 < rows.val.length := List.length_pos_iff.2 (by simpa [eb] using c0)
  step with slice_read rows 0#usize l0 as ⟨n0, e0⟩
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (formed_at n0 f)
  rw [eo, bind_tc_ok]
  obtain _ | c := o <;> simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok]
  · refine (spec_ok _).2 (no fun ⟨_, _, _, c, h, _⟩ => ?_)
    obtain ⟨r, hr, -⟩ := h _ (mem 0 l0)
    exact absurd ((ho r).2 (e0 ▸ hr)) nofun
  have hc := (ho c).1 rfl
  have sz := (row_sizes hc.1).signers
  obtain ⟨x, ex, gx⟩ := row_groups eo
  step with slice_read rows 0#usize l0 as ⟨n1, e1⟩
  obtain rfl : n0 = n1 := e0.trans e1.symm
  simp only [ex, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok, gx]
  step with group_read c as ⟨h, eh⟩
  refine spec_bind (Pₘ := fun y : glaze.params.Row × Bool => y.1 = c.core ∧ (y.2 = true ↔ rows.val.length < 256)) ?_ ?_
  · split <;> rename_i d <;> simp only [spec_ok, true_and]
    · exact ⟨fun _ => by simpa using d, fun _ => decide_eq_true (by scalar_tac)⟩
    · exact ⟨nofun, fun z => absurd (by simpa using z) d⟩
  rintro ⟨_, b0⟩ ⟨rfl, h0⟩
  unfold keys.List.formed_loop0
  refine exit_loop _ (fun u (s : Bool × U64) => (∀ i < u, ∃ r, RowAt f X[i]! r) ∧ (s.1 = true ↔ b0 = true ∧ (∀ i < u, i ≠ 0 → X[i - 1]! < X[i]!) ∧
      ∀ i < u, ∀ r, RowAt f X[i]! r → Kin r c) ∧ ∀ j, s.2.val.testBit j ↔ ∃ i < u, ∃ r, RowAt f X[i]! r ∧ r.core.signers.val = j)
    _ _ _ (by simp) ?_ ?_
  · rintro i it it' ⟨k, sizes⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < rows.val.length := by simpa using hi
    simp only [keys.List.formed_loop0.body, e, bind_tc_ok, lift]
    step with slice_read rows i hi as ⟨n, en⟩
    have xn : X[i.val]! = n.val := by rw [nats_get _ _ hi, en]
    obtain ⟨o, eo, ho⟩ := spec_imp_exists (formed_at n f)
    rw [eo, bind_tc_ok]
    obtain _ | r := o <;> simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok, format_eq]
    · refine (spec_ok _).2 (.inr ⟨_, rfl, no fun ⟨_, _, _, c, h, _⟩ => ?_⟩)
      obtain ⟨r, hr, -⟩ := h _ (mem i hi)
      exact absurd ((ho r).2 (en ▸ hr)) nofun
    have hr := (ho r).1 rfl
    have sr := (row_sizes hr.1).signers
    obtain ⟨y, ey, gy⟩ := row_groups eo
    step with step_up rows i hi as ⟨up, eu⟩
    refine spec_bind (Pₘ := fun k : Bool => k = true ↔ r.core.format = c.core.format ∧ r.core.widths = c.core.widths ∧ r.core.t = c.core.t ∧
      r.core.n = c.core.n) ?_ fun kin ek => ?_
    · split <;> rename_i a1
      swap
      · exact (spec_ok _).2 ⟨nofun, fun z => absurd (decide_eq_true z.1) a1⟩
      rw [array_eq' core.cmp.PartialEqI64 (fun x y => by simp [core.cmp.impls.PartialEqI64.ne]), bind_tc_ok]
      have a1 := of_decide_eq_true a1
      split_ifs with a2 a3 <;> simp_all
    step with slice_read rows i hi as ⟨n', en'⟩
    obtain rfl : n = n' := en.trans en'.symm
    simp only [ey, core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok, gy]
    step with group_read r as ⟨g, eg⟩
    step as ⟨w, ew⟩
    have ew : w.val = 2 ^ r.core.signers.val := by
      rw [ew, Nat.shiftLeft_eq, one_mul]
      exact Nat.mod_eq_of_lt (by simp only [U64.size, U64.numBits, UScalarTy.U64_numBits_eq]; exact Nat.pow_lt_pow_right (by omega) (by omega))
    refine .inl ⟨_, rfl, Nat.forall_lt_succ_right.2 ⟨h1, r, xn ▸ hr⟩, ?_, fun j => ?_⟩
    · have one : (∀ r', RowAt f X[i.val]! r' → Kin r' c) ↔ Kin r c := ⟨fun z => z r (xn ▸ hr), fun z r' q => (RowAt.unique (xn ▸ q) hr) ▸ z⟩
      simp only [Bool.and_eq_true, h2, eu, ek, Nat.forall_lt_succ_right, one, decide_eq_true_eq, IScalar.eq_equiv g, eg, eh]
      exact ⟨fun ⟨⟨⟨⟨a, b, c⟩, d⟩, e1, e2, e3, e4⟩, f⟩ => ⟨a, ⟨b, d⟩, c, e1, e2, e3, e4, f⟩,
        fun ⟨a, ⟨b, d⟩, c, e1, e2, e3, e4, f⟩ => ⟨⟨⟨⟨a, b, c⟩, d⟩, e1, e2, e3, e4⟩, f⟩⟩
    · rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, h3, ew, Nat.testBit_two_pow, decide_eq_true_iff, Nat.exists_lt_succ_right]
      exact or_congr_right ⟨fun z => ⟨r, xn ▸ hr, z⟩, fun ⟨r', q, z⟩ => (RowAt.unique (xn ▸ q) hr) ▸ z⟩
  · rintro it it' ⟨k, sizes⟩ e ⟨h1, h2, h3⟩
    have len : (Slice.len rows).val = X.length := by simp [X]
    rw [len] at h1 h2 h3
    simp only [keys.List.formed_loop0.body, e, bind_tc_ok]
    step with sets_loop c.core (by omega) sets k sizes as ⟨o2, e4⟩
    have x0 : X[0]! = n0.val := by rw [nats_get _ _ l0, e0]
    have test : o2 = true ↔ CheckList f X (nats sets.val) := by
      have ex (j : ℕ) : (∃ i < X.length, ∃ r, RowAt f X[i]! r ∧ r.core.signers.val = j) ↔ ∃ n ∈ X, ∃ r, RowAt f n r ∧ r.core.signers.val = j := by
        rw [exists_congr fun n => and_congr_left' (Glaze.Listed.one (l := X) (n := n))]; exact ⟨fun ⟨i, a, b⟩ => ⟨_, ⟨i, a, rfl⟩, b⟩, fun ⟨_, ⟨i, a, e⟩, b⟩ => ⟨i, a, e ▸ b⟩⟩
      simp only [e4, h2, h0, h3, ← rises, ← each (P := fun n => ∀ r, RowAt f n r → Kin r c), ex]
      rw [← each (P := fun n => ∃ r, RowAt f n r)] at h1
      refine ⟨fun ⟨⟨_, a, b⟩, p, q⟩ => ⟨List.ne_nil_of_mem (mem 0 l0), a, p, c, fun n m => (h1 n m).imp fun r z => ⟨z, b n m r z⟩, q⟩,
        fun ⟨_, a, p, c', b, q⟩ => ?_⟩
      have k0 : Kin c c' := by obtain ⟨r, z, y⟩ := b _ (e0 ▸ mem 0 l0); exact RowAt.unique z hc ▸ y
      refine ⟨⟨?_, a, fun n m r z => ?_⟩, p, by rw [k0.2.2.2.1]; exact q⟩
      · have sub : X.toFinset ⊆ Ico 1 256 := fun n m => by
          obtain ⟨r, z⟩ := h1 n (List.mem_toFinset.1 m)
          have := (row_sizes z.1).number; have := r.core.number.hBounds; rw [mem_Ico, ← z.2.1]; simp at this; omega
        have := card_le_card sub
        rw [List.toFinset_card_of_nodup (a.imp ne_of_lt), Nat.card_Ico] at this
        simp [X] at this; omega
      · obtain ⟨r', z', y⟩ := b n m
        obtain rfl := RowAt.unique z z'
        exact ⟨y.1.trans k0.1.symm, y.2.1.trans k0.2.1.symm, y.2.2.1.trans k0.2.2.1.symm, y.2.2.2.1.trans k0.2.2.2.1.symm, y.2.2.2.2.trans k0.2.2.2.2.symm⟩
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 sets fun _ _ => rfl)
    simp only [to_vec_eq, ev, bind_tc_ok, ← test]
    subst hv
    cases o2 <;> simp
    rfl

theorem seed_spec (hw : Words64) (l : keys.List) (row : U8 → rows.Row) (fresh out) (h1 : Checked l) (h2 : l.sets.length < 2 ^ 32)
    (h : ∀ n ∈ l.rows.val, RowAt l.form n.val (row n)) : l.seed fresh out ⦃ y => bytes y.val = dealSeed l row (bytes fresh.val) ⦄ := by
  have big := hw.max
  have h2 : l.sets.val.length < 2 ^ 32 := h2
  have h1 : l.rows.val.length ≤ 256 := by
    have := card_le_card (show (nats l.rows.val).toFinset ⊆ range 256 from fun n m => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); exact mem_range.2 (by scalar_tac))
    rwa [List.toFinset_card_of_nodup (h1.2.1.imp ne_of_lt), card_range, nats_length] at this
  unfold keys.List.seed keys.List.expand
  have first : keys.List.expand_loop0 ⟨0#usize, l.rows.len⟩ l.form l.rows l.sets (alloc.vec.Vec.new U8) ⦃ v =>
      text v = l.rows.val.flatMap (record ∘ row) ∧ v.val.length ≤ 2 ^ 10 * 256 ⦄ := by
    unfold keys.List.expand_loop0
    refine index_loop _ (fun k (v : Vec U8) => text v = (l.rows.val.take k).flatMap (record ∘ row) ∧ v.val.length ≤ 2 ^ 10 * k)
      _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' v hi e ⟨a, b⟩
      have hi : i.val < l.rows.val.length := by simpa using hi
      simp only [keys.List.expand_loop0.body, e, bind_tc_ok]
      step as ⟨n, en⟩
      have m : n ∈ l.rows.val := en ▸ List.getElem_mem _
      obtain ⟨o, eo, ho⟩ := spec_imp_exists (row_spec l n)
      obtain rfl := (ho _).2 ⟨m, h n m⟩
      rw [show keys.List.row ⟨l.form, l.rows, l.sets⟩ n = _ from eo, bind_tc_ok]
      step with (rowsHold.2.1 _ (h n m).1).2 as ⟨x, ex⟩
      have lx : x.val.length < 2 ^ 10 := by rw [← bytes_length, ex]; exact Steers.record_length _
      step with extend_spec v x.deref (by simp; omega) as ⟨v', ev⟩
      refine ⟨_, rfl, ?_, by rw [ev]; simp; omega⟩
      rw [text, ev, bytes_append, ← text, a, List.take_succ_eq_append_getElem hi, List.flatMap_append, deref_val, ex, en]; simp
    · rintro it it' v e ⟨a, b⟩
      simp only [keys.List.expand_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le] using a, by simp at b; omega⟩
  have second : keys.List.expand_loop1 ⟨0#usize, l.sets.len⟩ l.sets (alloc.vec.Vec.new U8) ⦃ v => text v = (nats l.sets.val).flatMap (le 4) ∧
      v.val.length ≤ 4 * 2 ^ 32 ⦄ := by
    unfold keys.List.expand_loop1
    refine index_loop _ (fun k (v : Vec U8) => text v = ((nats l.sets.val).take k).flatMap (le 4) ∧ v.val.length = 4 * k)
      _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' v hi e ⟨a, b⟩
      have hi : i.val < l.sets.val.length := by simpa using hi
      simp only [keys.List.expand_loop1.body, e, lift, bind_tc_ok]
      step as ⟨x, ex⟩
      step with extend_spec v (core.num.U32.to_le_bytes x).to_slice (by simp; omega) as ⟨v', ev⟩
      refine ⟨_, rfl, ?_, by rw [ev]; simp; omega⟩
      rw [text, ev, bytes_append, to_slice_val, u32_to_le, ← text, a, List.take_succ_eq_append_getElem (by simpa using hi), List.flatMap_append, ex]
      simp [nats]
    · rintro it it' v e ⟨a, b⟩
      simp only [keys.List.expand_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [List.take_of_length_le] using a, by simp at b; omega⟩
  step with first as ⟨u, eu, lu⟩
  step with second as ⟨v, ev, lv⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (draw_new_spec (named "glaze-joined/deal-list" (by simp)) _ (by simp; omega)) fun d hd => ?_
  simp only [Array.to_slice_mut, uncurry_apply_pair]
  step with fill_spec d out.to_slice hd as ⟨d', y, ly, ey, _⟩
  rw [Array.from_slice_val _ _ (by simpa using ly), ey, dealSeed, Glaze.digest, ← eu, ← ev]
  simp [parts, text]
theorem lists : Lists := fun hw => ⟨fun f rows sets => ⟨formed_spec f rows sets, by rw [keys.List.new, form.Form.PLAIN, form.PLAIN]⟩,
  fun l => ⟨row_spec l, serves_spec l, fun row fresh out => seed_spec hw l row fresh out⟩⟩

end Refine.GlazeJoined.Held
