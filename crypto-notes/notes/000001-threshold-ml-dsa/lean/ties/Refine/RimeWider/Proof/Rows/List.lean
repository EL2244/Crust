import Refine.RimeWider.Proof.Rows.Calls
import Refine.AllLive.Proof.Params
/-! # The code's rows are the nine rows of the specification -/
noncomputable section
namespace Refine.RimeWider.Rows
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (read_spec Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

theorem table_four : nats tables.FOUR_7_10.val = Table.four := by unfold tables.FOUR_7_10; decide +kernel
theorem table_nine : nats tables.RAMP_9_13.val = Table.nine := by unfold tables.RAMP_9_13; decide +kernel
theorem table_thirteen : nats tables.RAMP_13_19.val = Table.thirteen := by unfold tables.RAMP_13_19; decide +kernel
theorem table_seventeen : nats tables.RAMP_17_25.val = Table.seventeen := by unfold tables.RAMP_17_25; decide +kernel
theorem table_drawn : nats tables.WIDE_17_25.val = Table.drawn := by unfold tables.WIDE_17_25; decide +kernel
theorem table_of {N : Usize} (a : Array U64 N) {t : List ℕ} (h : nats a.val = t) (c : U64) :
    (do let s ← lift (Array.to_slice a)
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
        ok (v, c) : Result (alloc.vec.Vec U64 × U64)) ⦃ v m => nats v.val = t ∧ m = c ⦄ := by
  simp only [lift, bind_tc_ok]
  exact spec_bind (AllLive.Tie.to_vec64 _) fun v hv => (spec_ok _).2 ⟨by rw [hv, Array.val_to_slice]; exact h, rfl⟩
/-- A read of a list of numbers. -/
theorem number_at {N : Usize} (a : Array I64 N) (i : Usize) (hi : i.val < N.val) : Array.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (read_spec a i hi)
  exact e
theorem size_of (x : I64) (n : ℕ) (h : x.val = n) (hn : n < 2 ^ 32) : (IScalar.hcast .Usize x).val = n := by
  rw [IScalar.hcast_val_eq, h]
  have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by omega) (by
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e])
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hn.trans_le this), Int.toNat_natCast]
/-- x is the row at place a of the list. -/
def RowAt (a : ℕ) (x : params.Row) : Prop := ∃ ρ, nine[a]? = some ρ ∧ IsRow x ρ
theorem ramp_row (a : ℕ) (ha : a < 5) : params.ramp params.RAMP.val[a]! ⦃ RowAt a ⦄ := by
  unfold params.ramp params.RAMP params.GRID
  interval_cases a
  all_goals simp (disch := decide) only [number_at, lift, bind_tc_ok]
  · refine spec_bind (table_of _ table_four 20#u64) ?_
    rintro ⟨v, c⟩ ⟨hv, rfl⟩
    exact (spec_ok _).2 ⟨_, rfl, List.mem_of_getElem? (i := 0) rfl, ⟨rfl, rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, hv⟩⟩
  · refine spec_bind (table_of _ table_nine 10#u64) ?_
    rintro ⟨v, c⟩ ⟨hv, rfl⟩
    exact (spec_ok _).2 ⟨_, rfl, List.mem_of_getElem? (i := 1) rfl, ⟨rfl, rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, hv⟩⟩
  · refine spec_bind (table_of _ table_thirteen 10#u64) ?_
    rintro ⟨v, c⟩ ⟨hv, rfl⟩
    exact (spec_ok _).2 ⟨_, rfl, List.mem_of_getElem? (i := 2) rfl, ⟨rfl, rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, hv⟩⟩
  · refine spec_bind (table_of _ table_seventeen 10#u64) ?_
    rintro ⟨v, c⟩ ⟨hv, rfl⟩
    exact (spec_ok _).2 ⟨_, rfl, List.mem_of_getElem? (i := 3) rfl, ⟨rfl, rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, hv⟩⟩
  · refine spec_bind (table_of _ table_drawn 10#u64) ?_
    rintro ⟨v, c⟩ ⟨hv, rfl⟩
    exact (spec_ok _).2 ⟨_, rfl, List.mem_of_getElem? (i := 4) rfl, ⟨rfl, rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, hv⟩⟩
theorem groups_row (a : ℕ) (ha : a < 4) : params.own_groups params.OWN_GROUPS.val[a]! ⦃ RowAt (5 + a) ⦄ := by
  unfold params.own_groups params.OWN_GROUPS
  interval_cases a
  all_goals
    simp (disch := decide) only [number_at, lift, bind_tc_ok]
    refine spec_bind (U16.sub_spec (by decide)) fun f hf => ?_
    exact (spec_ok _).2 ⟨_, rfl, nine_rows (by simp [nine]), ⟨rfl, rfl, rfl, hf.1, rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, _, rfl, rfl, size_of _ _ rfl (by decide), rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
/-- The first k rows. -/
def First (k : ℕ) (v : List params.Row) : Prop := v.length = k ∧ ∀ a (h : a < v.length), RowAt a v[a]
theorem First.push {k : ℕ} {v : List params.Row} (h : First k v) {x : params.Row} (hx : RowAt k x) : First (k + 1) (v ++ [x]) := by
  refine ⟨by simp [h.1], fun a ha => ?_⟩
  rw [List.getElem_append]
  split
  · exact h.2 a _
  · have := h.1
    have : a = k := by simp at ha; omega
    simpa [this] using hx
theorem rows_spec : params.rows ⦃ v => First 9 v.val ⦄ := by
  unfold params.rows params.rows_loop0 params.rows_loop1
  simp only [lift, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec params.Row) => First k v.val) (fun v => First 5 v.val) _ _ _ (by simp)
    ⟨rfl, fun a h => by simp at h⟩ ?_ ?_) fun out ho => ?_
  · intro i it it' v hi e hv
    have hi : i.val < 5 := by simpa using hi
    have := hv.1
    unfold params.rows_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (read_spec _ i hi) fun r hr => spec_bind (hr ▸ ramp_row i.val hi) fun x hx => ?_
    step as ⟨w, hw⟩
    exact ⟨_, rfl, hw ▸ hv.push hx⟩
  · intro it it' v e hv
    unfold params.rows_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
  refine index_loop _ (fun k (v : alloc.vec.Vec params.Row) => First (5 + k) v.val) _ _ _ _ (by simp) ho ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < 4 := by simpa using hi
    have := hv.1
    unfold params.rows_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (read_spec _ i hi) fun r hr => spec_bind (hr ▸ groups_row i.val hi) fun x hx => ?_
    step as ⟨w, hw⟩
    exact ⟨_, rfl, hw ▸ hv.push hx⟩
  · intro it it' v e hv
    unfold params.rows_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩

/-! ## Searches -/
/-- A loop on all rows that keeps the last row that meets p finds the first, if at most one row meets p. -/
theorem search (p : Row → Bool) (one : ∀ ρ ∈ nine, ∀ ρ' ∈ nine, p ρ → p ρ' → ρ = ρ') {v : alloc.vec.Vec params.Row} (hv : First 9 v.val)
    (body : Span × Option params.Row → Result (ControlFlow (Span × Option params.Row) (Option params.Row)))
    (hs : ∀ (i : Usize) it it' o x ρ, nextOf it = ok (some i, it') → IsRow x ρ → ρ ∈ nine →
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Row) v i ⦃ y => y = x ⦄ →
      body (it, o) ⦃ r => r = cont (it', if p ρ then some x else o) ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) ⦃ r => r = done o ⦄) :
    loop body (⟨0#usize, v.len⟩, none) ⦃ o => Option.Rel IsRow o (nine.find? p) ⦄ := by
  have len : v.len.val = 9 := by simpa using hv.1
  refine index_loop _ (fun k o => Option.Rel IsRow o ((nine.take k).find? p)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ho
    have hi : i.val < v.val.length := by rw [hv.1]; omega
    obtain ⟨ρ, er, hx⟩ := hv.2 _ hi
    have ei : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice params.Row) v i ⦃ x => x = v.val[i.val] ⦄ := by
      step as ⟨x, hx⟩
      exact hx
    refine spec_mono (hs i it it' o _ ρ e hx (List.mem_of_getElem? er) ei) fun r hr => ⟨_, hr, ?_⟩
    rw [List.take_add_one, er, Option.toList_some, List.find?_append]
    split_ifs with c
    · cases k : (nine.take i.val).find? p with
      | none => simpa [c] using hx
      | some ρ' =>
        rw [← one ρ (List.mem_of_getElem? er) ρ' (List.mem_of_mem_take (List.mem_of_find?_eq_some k)) c (List.find?_some k)]
        exact .some hx
    · simpa [c] using ho
  · intro it it' o e ho
    exact spec_mono (hd it it' o e) fun r hr => ⟨_, hr, by rwa [len, List.take_of_length_le (by decide)] at ho⟩
theorem title_inj {ρ ρ' : Row} (h : ρ ∈ nine) (h' : ρ' ∈ nine) (e : ρ.title = ρ'.title) : ρ = ρ' :=
  List.inj_on_of_nodup_map titles_nodup h h' e
theorem sizes_inj {ρ ρ' : Row} (h : ρ ∈ nine) (h' : ρ' ∈ nine)
    (e : (ρ.form, ρ.T, ρ.N, ρ.family) = (ρ'.form, ρ'.T, ρ'.N, ρ'.family)) : ρ = ρ' :=
  List.inj_on_of_nodup_map (f := fun ρ : Row => (ρ.form, ρ.T, ρ.N, ρ.family)) (by decide +kernel) h h' e
theorem _root_.Refine.RimeWider.named_spec (b : Slice U8) : params.Row.named b ⦃ o => Option.Rel IsRow o (Row.named ((bytes b.val).take 5)) ⦄ := by
  unfold params.Row.named
  dsimp only
  split
  · next c =>
    have c : b.val.length < 5 := by simpa using c
    cases k : Row.named ((bytes b.val).take 5) with
    | none => exact (spec_ok _).2 .none
    | some ρ =>
      have := (tame (named_some k).1).title.1
      rw [(named_some k).2, List.length_take, bytes_length] at this
      omega
  next c =>
  have c : 5 ≤ b.val.length := by simpa using c
  refine spec_bind rows_spec fun v hv => ?_
  unfold params.Row.named_loop Row.named
  refine search _ (fun ρ h ρ' h' e e' => title_inj h h' ((of_decide_eq_true e).trans (of_decide_eq_true e').symm)) hv _ ?_ ?_
  · intro i it it' o x ρ e hx _ ex
    unfold params.Row.named_loop.body
    simp only [e, bind_tc_ok, clone_row]
    refine spec_bind ex ?_
    rintro _ rfl
    refine spec_bind (name_spec hx) fun a ha => ?_
    refine spec_bind (Pₘ := fun s => s = a.to_slice) ((spec_ok _).2 rfl) ?_
    rintro _ rfl
    step as ⟨s, hs⟩
    refine spec_bind (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ fun x y => ?_) fun q hq => ?_
    · simp [liftFun2]
    · have key : q = true ↔ ρ.title = (bytes b.val).take 5 := by
        rw [hq, ← ha, ← bytes_take, bytes_inj, ← Array.val_to_slice, show b.val.take 5 = s.val by simp [hs, List.slice]]
        exact ⟨fun k => k ▸ rfl, fun k => Slice.eq_iff _ _ |>.2 k⟩
      simp only [decide_eq_true_eq, ← key]
      split
      · refine spec_bind (Pₘ := fun y => y = _) ex ?_
        rintro _ rfl
        exact (spec_ok _).2 rfl
      · exact (spec_ok _).2 rfl
  · intro it it' o e
    unfold params.Row.named_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem nested {α : Type} (a b c d e f : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] [Decidable e] [Decidable f]
    (u v : α) : (if a then if b then if c then if d then if e then u else if f then u else v else v else v else v else v) =
      if a ∧ b ∧ c ∧ d ∧ (e ∨ f) then u else v := by
  split_ifs <;> first | rfl | (exfalso; tauto)
theorem _root_.Refine.RimeWider.find_form_spec (form : U8) (t n : U16) (family : Usize) (matched : Bool) : params.Row.find_form form t n family matched
    ⦃ (Option.Rel IsRow · (nine.find? fun ρ =>
      ρ.form = form.val ∧ ρ.T = t.val ∧ ρ.N = n.val ∧ ρ.family = family.val ∧ (form.val = 2 ∨ matched))) ⦄ := by
  unfold params.Row.find_form params.Row.find_form_loop
  refine spec_bind rows_spec fun v hv => ?_
  refine search _ (fun ρ h ρ' h' e e' => sizes_inj h h' ?_) hv _ ?_ ?_
  · obtain ⟨a1, a2, a3, a4, -⟩ := of_decide_eq_true e
    obtain ⟨b1, b2, b3, b4, -⟩ := of_decide_eq_true e'
    rw [a1, a2, a3, a4, b1, b2, b3, b4]
  · intro i it it' o x ρ e hx hn ex
    obtain ⟨e1, e2, e3, -, e4, -⟩ := hx.sizes
    rw [nine_tag hn] at e1
    have ht := hx.test
    have ft := form_test hx.listed
    unfold params.Row.find_form_loop.body
    simp only [e, bind_tc_ok, clone_row]
    refine spec_bind ex ?_
    rintro y rfl
    have two : ρ.form = 1 ∨ ρ.form = 2 := ft.imp (·.1) (·.1)
    refine spec_bind (Pₘ := fun z => z.1 = y.test ∧ (z.2 = true ↔ ρ.form = 1)) ?_ ?_
    · rcases ft with ⟨f, b, d, m, tab, et⟩ | ⟨f, z, nom, tilt, off, nb, et⟩ <;> rw [et] at ht <;> generalize y.test = u at ht <;>
        cases u <;> first | exact ht.elim | exact (spec_ok _).2 ⟨rfl, by simp [f]⟩
    rintro ⟨_, k⟩ ⟨rfl, hk⟩
    have key : (ρ.form = form.val ∧ ρ.T = t.val ∧ ρ.N = n.val ∧ ρ.family = family.val ∧ (form.val = 2 ∨ matched = true)) ↔
        y.form = form ∧ y.t = t ∧ y.n = n ∧ y.family = family ∧ (form = 2#u8 ∨ k = matched) := by
      simp only [UScalar.eq_equiv, e1, e2, e3, e4, show (2#u8).val = 2 from rfl]
      refine and_congr_right fun c => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
      dsimp only at hk
      rw [← c]
      rcases two with d | d
      · rw [hk.2 d, eq_comm (a := true)]
      · simp [d]
    simp only [decide_eq_true_eq, key]
    show (if _ then _ else _ : Result _) ⦃ _ ⦄
    rw [nested]
    split_ifs <;> exact (spec_ok _).2 rfl
  · intro it it' o e
    unfold params.Row.find_form_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem _root_.Refine.RimeWider.find_spec (t n : U16) (family : Usize) : params.Row.find t n family
    ⦃ (Option.Rel IsRow · (nine.find? fun ρ => ρ.form = 1 ∧ ρ.T = t.val ∧ ρ.N = n.val ∧ ρ.family = family.val)) ⦄ := by
  simpa [params.Row.find] using find_form_spec 1#u8 t n family true
end Refine.RimeWider.Rows
