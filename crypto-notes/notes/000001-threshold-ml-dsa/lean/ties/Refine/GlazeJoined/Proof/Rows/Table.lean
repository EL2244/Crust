import Refine.GlazeJoined.Proof.Rows.Follows
/-! # The tables of rows, rows::formed and rows::record -/
noncomputable section
namespace Refine.GlazeJoined.RowsProof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow
open Glaze.Centred (word formatOf)

/-- What the tables say of a row in the plain form. -/
def read (r : rows.Row) : List ℤ × List ℤ := (columns r, ints r.groups.val)
def Bare (r : rows.Row) : Prop := r.core.b.val = 0 ∧ r.form = form.Form.PLAIN
theorem nat_of (x : I64) (h : 0 ≤ x.val ∧ x.val < 2 ^ 20) : ((IScalar.hcast .Usize x).val : ℤ) = x.val := by
  rw [IScalar.hcast_val_eq]
  have : 2 ^ 32 ≤ (2 : ℤ) ^ UScalarTy.Usize.numBits := by rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_eq_of_lt h.1 (by omega)]
theorem listed_spec (n : U8) (f : glaze.params.Format) (w : Std.Array I64 2#usize) (s : Std.Array Usize 3#usize) (d : Std.Array I64 3#usize)
    (p : Std.Array I64 4#usize) (t : Std.Array I64 5#usize) (hp : |p.val[3]!.val| < 2 ^ 20) (ht : ∀ i ∈ [1, 2, 3], 0 ≤ t.val[i]!.val ∧ t.val[i]!.val < 2 ^ 20) :
    rows.listed n (f, w) s d p t ⦃ r => Bare r ∧ read r = ([(n.val : ℤ), formatOf f] ++ ints w.val ++ [(s.val[0]!.val : ℤ), s.val[1]!.val, s.val[2]!.val, 11,
      d.val[0]!.val, d.val[1]!.val, d.val[2]!.val, p.val[0]!.val, p.val[1]!.val, p.val[2]!.val, p.val[3]!.val * 1000000, t.val[0]!.val, t.val[1]!.val,
      t.val[2]!.val, t.val[3]!.val, 5, 10, t.val[4]!.val], [0, 0]) ⦄ := by
  have := abs_lt.1 hp
  unfold rows.listed
  obtain ⟨s0, s1, s2, es⟩ := List.length_eq_three.1 (show s.val.length = 3 by simp)
  obtain ⟨d0, d1, d2, ed⟩ := List.length_eq_three.1 (show d.val.length = 3 by simp)
  have get {α : Type} [Inhabited α] {k : Usize} (a : Std.Array α k) (i : Usize) (h : i.val < k.val) : Array.index_usize a i = ok a.val[i.val]! := by
    obtain ⟨x, e, ex⟩ := spec_imp_exists (Array.index_usize_spec a i (by simpa using h))
    rw [e, ex, getElem!_pos]
  simp only [lift, bind_tc_ok, get s 0#usize (by decide), get s 1#usize (by decide), get s 2#usize (by decide), get d 0#usize (by decide),
    get d 1#usize (by decide), get d 2#usize (by decide), get t 0#usize (by decide), get t 1#usize (by decide), get t 2#usize (by decide),
    get t 3#usize (by decide), get t 4#usize (by decide), get p 0#usize (by decide), get p 1#usize (by decide), get p 2#usize (by decide),
    get p 3#usize (by decide), UScalar.ofNatCore_val_eq]
  step as ⟨x, ex⟩
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  simp only [read, columns, ex, nat_of _ (ht 1 (by simp)), nat_of _ (ht 2 (by simp)), nat_of _ (ht 3 (by simp))]
  rfl
theorem rows_spec : rows.ROWS ⦃ a => (∀ r ∈ a.val, Bare r) ∧ a.val.map read = table.map (·, [0, 0]) ⦄ := by
  unfold rows.ROWS rows.G87 rows.G65 rows.N87 glaze.params.WIDTHS_RIME_87 glaze.params.WIDTHS_65
  iterate 15 (refine spec_bind (listed_spec _ _ _ _ _ _ _ (by decide) (by decide)) fun _ ⟨_, _⟩ => ?_)
  simp only [spec_ok, Array.make, Array.from_val, List.forall_mem_cons, List.map_cons, List.map_nil, *]
  exact ⟨by simp, by decide +kernel⟩
theorem on_spec (h v : I64) (r : rows.Row) (x : List ℤ × List ℤ) (hr : Bare r ∧ read r = x) :
    rows.on h v r ⦃ y => Bare y ∧ read y = (x.1, [h.val, v.val]) ⦄ := by
  obtain ⟨a, rfl⟩ := hr
  exact (spec_ok _).2 ⟨a, rfl⟩
theorem grouped_spec : rows.GROUPED ⦃ a => (∀ r ∈ a.val, Bare r) ∧ a.val.map read = grouped ⦄ := by
  unfold rows.GROUPED rows.G87 rows.N87 glaze.params.WIDTHS_RIME_87
  iterate 10 (refine spec_bind (listed_spec _ _ _ _ _ _ _ (by decide) (by decide)) fun _ h => spec_bind (on_spec _ _ _ _ h) fun _ ⟨_, _⟩ => ?_; clear h)
  simp only [spec_ok, Array.make, Array.from_val, List.forall_mem_cons, List.map_cons, List.map_nil, *]
  exact ⟨by simp, by decide +kernel⟩

/-- The search keeps the last row with the number among those that it has seen. -/
def Found (n : U8) (l : List rows.Row) (o : Option rows.Row) : Prop := (∀ r ∈ o, r ∈ l ∧ r.core.number = n) ∧ (o = none → ∀ r ∈ l, r.core.number ≠ n)
theorem Found.push {n l o} (h : Found n l o) (r : rows.Row) : Found n (l ++ [r]) (if r.core.number = n then some r else o) := by
  split_ifs with c
  · exact ⟨fun x e => by cases e; exact ⟨by simp, c⟩, nofun⟩
  · exact ⟨fun x e => ⟨List.mem_append_left _ (h.1 x e).1, (h.1 x e).2⟩, fun e x m => (List.mem_append.1 m).elim (h.2 e x) fun m => by
      rw [List.mem_singleton.1 m]; exact c⟩
theorem search {k : Usize} (T : Result (Std.Array rows.Row k)) (a) (e : T = ok a) (n : U8) (l : List rows.Row) (o) (h : Found n l o) (b : Usize) (hb : b.val = k.val) :
    loop (fun (x : core.ops.range.Range Usize × Option rows.Row) => (do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize x.1
      match o with
      | none => ok (done x.2)
      | some i =>
        let a ← T
        let r ← Array.index_usize a i
        if r.core.number = n then
          let a1 ← T
          let r1 ← Array.index_usize a1 i
          ok (cont (iter1, some r1))
        else ok (cont (iter1, x.2)) : Result (ControlFlow _ (Option rows.Row)))) (⟨0#usize, b⟩, o) ⦃ r => Found n (l ++ a.val) r ⦄ := by
  have la : a.val.length = k.val := a.property
  refine index_loop _ (fun j x => Found n (l ++ a.val.take j) x) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' x hi en hx
    simp only [en, e, bind_tc_ok]
    step as ⟨r, er⟩
    have := hx.push r
    rw [List.append_assoc, er, ← List.take_succ_eq_append_getElem (by omega), ← er] at this
    split_ifs at this ⊢
    · step as ⟨r1, e1⟩
      exact ⟨_, rfl, by rwa [e1, ← er]⟩
    · exact (spec_ok _).2 ⟨_, rfl, this⟩
  · intro it it' x en hx
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at hx⟩
theorem row_spec (n : U8) : rows.row n ⦃ o => ∃ l : List rows.Row, (∀ r ∈ l, Bare r) ∧ l.map read = allRows ∧ Found n l o ⦄ := by
  obtain ⟨a, ea, a1, a2⟩ := spec_imp_exists rows_spec
  obtain ⟨g, eg, g1, g2⟩ := spec_imp_exists grouped_spec
  unfold rows.row
  simp only [ea, eg, lift, bind_tc_ok]
  refine spec_bind (search _ a ea n [] none ⟨nofun, by simp⟩ _ (by simp)) fun x hx => ?_
  refine spec_mono (search _ g eg n _ x hx _ (by simp)) fun y hy => ⟨_, ?_, ?_, hy⟩
  · simp only [List.nil_append, List.forall_mem_append]; exact ⟨a1, g1⟩
  · rw [List.nil_append, List.map_append, a2, g2, allRows]
theorem off (f g : form.Form) : core.cmp.PartialEq.ne.trait_default form.Form.Insts.CoreCmpPartialEqForm f g =
    ok (decide (¬ (f.kind.val = g.kind.val ∧ f.level.val = g.level.val))) := by
  have e : form.Form.Insts.CoreCmpPartialEqForm.eq f g = ok (decide (f.kind.val = g.kind.val ∧ f.level.val = g.level.val)) := by
    unfold form.Form.Insts.CoreCmpPartialEqForm.eq
    split <;> simp_all [UScalar.eq_equiv]
  rw [ne_of_eq form.Form.Insts.CoreCmpPartialEqForm e]; simp
theorem plain_val : form.Form.PLAIN.kind.val = 1 ∧ form.Form.PLAIN.level.val = 192 := by unfold form.Form.PLAIN form.PLAIN; exact ⟨rfl, rfl⟩
theorem tossed_val : form.Form.TOSSED.kind.val = 4 ∧ form.Form.TOSSED.level.val = 192 := by unfold form.Form.TOSSED form.TOSSED; exact ⟨rfl, rfl⟩
theorem one_row : ∀ x ∈ allRows, ∀ y ∈ allRows, x.1.head? = y.1.head? → x = y := by decide +kernel
theorem head_read (r : rows.Row) : (read r).1.head? = some (r.core.number.val : ℤ) := rfl

theorem formed_spec (n : U8) (f : form.Form) : rows.formed n f ⦃ o => (∀ r ∈ o, IsRow r ∧ r.core.number = n ∧ r.form = f) ∧
    (o = none ↔ ∀ x ∈ allRows, x.1.head? = some (n.val : ℤ) → ¬ Takes x.2[0]! f) ⦄ := by
  unfold rows.formed
  step with forms f as ⟨o, eo⟩
  split_ifs at eo with known
  swap
  · subst eo
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok]
    exact (spec_ok _).2 ⟨nofun, iff_of_true rfl fun _ _ _ t => known t.1⟩
  obtain ⟨_, rfl, -⟩ := eo
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  refine spec_bind (row_spec n) fun o ⟨l, l1, l2, l3, l4⟩ => ?_
  obtain _ | r := o
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, bind_tc_ok]
    refine (spec_ok _).2 ⟨nofun, iff_of_true rfl fun x hx e => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (l2 ▸ hx)
    rw [head_read, Option.some.injEq, Nat.cast_inj] at e
    exact absurd (UScalar.eq_of_val_eq e) (l4 rfl r hr)
  obtain ⟨m, e⟩ := l3 r rfl
  have mem : read r ∈ allRows := l2 ▸ List.mem_map_of_mem m
  have yes (t : Takes (groupSize r) f) : (∀ y ∈ some { r with form := f }, IsRow y ∧ y.core.number = n ∧ y.form = f) ∧
      (some { r with form := f } = none ↔ ∀ x ∈ allRows, x.1.head? = some (n.val : ℤ) → ¬ Takes x.2[0]! f) :=
    ⟨fun y q => by cases q; exact ⟨⟨mem, (l1 r m).1, t⟩, e, rfl⟩, iff_of_false nofun fun q => q _ mem (by rw [head_read, e]) t⟩
  simp only [bind_tc_ok]
  step as ⟨i, ei⟩
  have gi : i.val = groupSize r := by rw [ei, groupSize, ints, getElem!_pos _ _ (by simp), List.getElem_map]
  have k := known
  simp only [Known, List.mem_cons, List.not_mem_nil, or_false] at k
  simp only [off, plain_val, tossed_val, bind_tc_ok, decide_eq_true_eq]
  split_ifs with c1 c2 c3 c4 c5
  all_goals first
    | exact (spec_ok _).2 (yes ⟨known, fun _ => by simp only [List.mem_cons, List.not_mem_nil, or_false]; scalar_tac⟩)
    | refine (spec_ok _).2 ⟨nofun, iff_of_true rfl fun x hx q t => ?_⟩
  rw [one_row x hx _ mem (by rw [q, head_read, e])] at t
  have := t.2 (by show 0 < groupSize r; scalar_tac)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  omega

theorem word8 (x : I64) : bytes (core.num.U64.to_le_bytes (IScalar.hcast .U64 x)).val = word 8 x.val := by
  rw [u64_to_le, IScalar.hcast_val_eq]; rfl
theorem up64 {ty} (x : UScalar ty) (h : x.val < 2 ^ 62) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
theorem words {k : Usize} (a : Std.Array I64 k) (b : Usize) (hb : b.val ≤ k.val ∧ k.val ≤ 64) (out : alloc.vec.Vec U8) (ho : out.length ≤ 2 ^ 10) :
    loop (fun (x : core.ops.range.Range Usize × alloc.vec.Vec U8) => (do
      let (o, iter1) ← core.iter.range.IteratorRange.next core.iter.range.StepUsize x.1
      match o with
      | none => ok (done x.2)
      | some i =>
        let i1 ← Array.index_usize a i
        let i2 ← lift (IScalar.hcast .U64 i1)
        let a1 ← lift (core.num.U64.to_le_bytes i2)
        let s ← lift (Array.to_slice a1)
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 x.2 s
        ok (cont (iter1, out1)) : Result (ControlFlow _ (alloc.vec.Vec U8)))) (⟨0#usize, b⟩, out) ⦃ r =>
      bytes r.val = bytes out.val ++ ((ints a.val).take b.val).flatMap (word 8) ∧ r.length = out.length + 8 * b.val ⦄ := by
  have la : a.val.length = k.val := a.property
  refine index_loop _ (fun j (x : alloc.vec.Vec U8) => bytes x.val = bytes out.val ++ ((ints a.val).take j).flatMap (word 8) ∧ x.length = out.length + 8 * j)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi en ⟨h1, h2⟩
    simp only [en, lift, bind_tc_ok]
    step as ⟨y, ey⟩
    step as ⟨z, ez⟩
    refine ⟨_, rfl, ?_, by simp only [alloc.vec.Vec.length] at *; rw [ez]; simp; omega⟩
    rw [ez, bytes_append, h1, to_slice_val, word8, List.take_succ_eq_append_getElem (by simp [ints]; omega), List.flatMap_append, List.append_assoc, ey]
    simp [ints]
  · intro it it' x en hx
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
theorem words0 (a : Std.Array I64 27#usize) (b : Usize) (hb : b.val = 27) (c : Usize) :
    rows.record_loop0 ⟨0#usize, b⟩ a (alloc.vec.Vec.with_capacity U8 c) ⦃ r => bytes r.val = (ints a.val).flatMap (word 8) ∧ r.length = 216 ⦄ := by
  have e : (alloc.vec.Vec.with_capacity U8 c).val = [] := rfl
  refine spec_mono (words a b (by simp [hb]) _ (by rw [alloc.vec.Vec.length, e]; simp)) fun r ⟨h1, h2⟩ => ⟨?_, ?_⟩
  · rw [h1, e, List.take_of_length_le (by simp [ints, hb])]; rfl
  · rw [h2, alloc.vec.Vec.length, e, hb]; rfl
theorem words1 (a : Std.Array I64 2#usize) (b : Usize) (hb : b.val ≤ 2) (out : alloc.vec.Vec U8) (ho : out.length ≤ 2 ^ 10) :
    rows.record_loop1 ⟨0#usize, b⟩ a out ⦃ r => bytes r.val = bytes out.val ++ ((ints a.val).take b.val).flatMap (word 8) ∧ r.length = out.length + 8 * b.val ⦄ :=
  words a b (by simp [hb]) out ho
theorem byte8 (x : U8) : bytes (core.num.U64.to_le_bytes (UScalar.cast .U64 x)).val = word 8 x.val := by
  have := x.hBounds
  simp only [UScalarTy.numBits] at this
  rw [u64_to_le, UScalar.cast_val_eq, word, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega), Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
theorem record_spec {r : rows.Row} (h : IsRow r) : rows.record r ⦃ v => bytes v.val = record r ⦄ := by
  have S := row_sizes h
  unfold rows.record
  step with follows_spec h as ⟨f, F⟩
  have fm : glaze.params.Format.Insts.CoreCmpPartialEqFormat.eq r.core.format .MlDsa65 = ok (decide (formatOf r.core.format = 65)) := by
    cases r.core.format <;> simp [glaze.params.Format.Insts.CoreCmpPartialEqFormat.eq, read_discriminant, glaze.params.Format.read_discriminant, formatOf]
  have fv : (if decide (formatOf r.core.format = 65) = true then ok 65#i64 else ok 87#i64 : Result I64) ⦃ x => x.val = formatOf r.core.format ⦄ := by
    cases r.core.format <;> exact (spec_ok _).2 rfl
  simp only [fm, lift, bind_tc_ok]
  step with fv as ⟨ft, eft⟩
  obtain ⟨w0, w1, ew⟩ := List.length_eq_two.1 (show r.core.widths.val.length = 2 by simp)
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  have rc : rows.RECORD ⦃ _ => True ⦄ := by unfold rows.RECORD; step*
  step with rc as ⟨c⟩
  generalize en : Array.make 27#usize _ _ = a
  have ea : ints a.val = columns r ++ [(numbers r).m0, (numbers r).b, (numbers r).C, (numbers r).N1, far r] := by
    obtain ⟨s1, s2, s3, -, s5, -⟩ := S
    have := r.core.number.hBounds
    have fb : f.far.val < 2 ^ 62 := by rw [F.widened.2.2.2]; exact (Nat.mod_lt _ (by decide)).trans (by decide)
    simp only [UScalarTy.numBits] at this
    rw [← en, ← F.numbers.1, columns]
    simp only [Array.make, Array.from_val, ints, List.map_cons, List.map_nil, e0, e1, ew, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [up64 _ (by omega), up64 _ (by omega), up64 _ (by omega), up64 _ (by omega), up64 _ (by omega), up64 _ (by omega), up64 _ (by omega),
      up64 _ (by omega), up64 _ (by omega), up64 _ (by omega), up64 _ fb, eft, F.widened.2.2.2]
    rfl
  refine spec_bind (words0 a _ (by simp) _) fun o1 ⟨b1, l1⟩ => ?_
  step as ⟨g, eg⟩
  have gi : g.val = groupSize r := by rw [eg, groupSize, ints, getElem!_pos _ _ (by simp), List.getElem_map]
  have cv : (UScalar.cast_fromBool .Usize (decide (g > 0#i64))).val = if 0 < groupSize r then 1 else 0 := by
    by_cases c : 0 < groupSize r
    · rw [if_pos c, decide_eq_true (by scalar_tac)]; simp
    · rw [if_neg c, decide_eq_false (by scalar_tac)]; simp
  generalize UScalar.cast_fromBool .Usize _ = on at cv
  have : on.val ≤ 1 := by rw [cv]; split_ifs <;> omega
  step as ⟨n, en'⟩
  refine spec_bind (words1 r.groups n (by omega) o1 (by omega)) fun o2 ⟨b2, l2⟩ => ?_
  have b2 : bytes o2.val = (ints a.val ++ if 0 < groupSize r then ints r.groups.val else []).flatMap (word 8) := by
    rw [b2, b1, List.flatMap_append, en', cv]
    split_ifs
    · rw [List.take_of_length_le (by simp [ints])]
    · rfl
  simp only [off, plain_val, bind_tc_ok, decide_eq_true_eq, record, ← ea]
  by_cases c : r.form.kind.val = 1 ∧ r.form.level.val = 192
  · rw [if_neg (not_not.2 c), if_pos c, List.append_nil]; exact (spec_ok _).2 b2
  · rw [if_pos c, if_neg c]
    step as ⟨o3, e3⟩
    step as ⟨o4, e4⟩
    rw [e4, e3, bytes_append, bytes_append, b2, to_slice_val, to_slice_val, byte8, byte8, List.flatMap_append (xs := _ ++ _)]
    simp

end Refine.GlazeJoined.RowsProof
