import Refine.Nilas.Proof.Challenge
import Refine.Nilas.Proof.Strings
/-! # The member list, the matrix, the rows and the group (list.rs, params.rs) -/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

/-! ## Rows -/

/-- The place of the first row that serves the threshold, and the last place if none does. -/
def rowPlace (t : ℕ) : ℕ :=
  if t ≤ 3 then 0 else if t ≤ 5 then 1 else if t ≤ 9 then 2 else if t ≤ 17 then 3 else if t ≤ 33 then 4
  else if t ≤ 67 then 5 else 6

theorem rowPlace_lt (t : ℕ) : rowPlace t < 7 := by unfold rowPlace; split_ifs <;> omega

theorem rowPlace_pass {t k : ℕ} (hk : k < 6) (h : [3, 5, 9, 17, 33, 67, 128].getD k 0 < t) : k + 1 ≤ rowPlace t := by
  unfold rowPlace
  interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at h <;> split_ifs <;> omega

theorem rowPlace_stop {t k : ℕ} (hk : k < 6) (h : t ≤ [3, 5, 9, 17, 33, 67, 128].getD k 0) : rowPlace t ≤ k := by
  unfold rowPlace
  interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ] at h <;> split_ifs <;> omega

theorem rows_fit (i : ℕ) (hi : i < 7) : ∃ r m, suite.ROWS.val[i]? = some r ∧ ShortLived.rows[i]? = some m ∧
    r.t_max.val = [3, 5, 9, 17, 33, 67, 128].getD i 0 ∧ RowOk r ∧ RowIs r m ∧ (m.tMax, further r) ∈ furtherTable := by
  unfold suite.ROWS RowOk RowIs inUse weights further furtherTable
  interval_cases i <;> exact ⟨_, _, rfl, rfl, rfl, by decide, by decide, by decide⟩

@[step] theorem params_row_spec (t : Usize) : params.row t ⦃ r => suite.ROWS.val[rowPlace t.val]? = some r ⦄ := by
  have hl : suite.ROWS.val.length = 7 := suite.ROWS.property
  unfold params.row params.row_loop
  have key : loop (fun i1 => params.row_loop.body t i1) 0#usize ⦃ i => i.val = rowPlace t.val ⦄ := by
    refine loop.spec_decr_nat (fun i => 7 - i.val) (fun i => i.val ≤ rowPlace t.val) _ _ _ ?_ (by simp)
    intro i hi
    have h7 := rowPlace_lt t.val
    unfold params.row_loop.body
    step as ⟨i1, h1⟩
    simp only [lift, bind_tc_ok]
    split_ifs with c
    · step as ⟨r, hr⟩
      obtain ⟨r', -, e, -, ht, -⟩ := rows_fit i.val (by omega)
      obtain rfl : r = r' := by rw [List.getElem?_eq_getElem (by omega), ← hr] at e; exact Option.some.inj e
      have c' : i.val < 6 := by scalar_tac
      split_ifs with d
      · have d' : r.t_max.val < t.val := by scalar_tac
        step as ⟨i3, h3⟩
        exact ⟨h3 ▸ rowPlace_pass c' (ht ▸ d'), by omega⟩
      · have d' : t.val ≤ r.t_max.val := by scalar_tac
        exact (spec_ok _).2 (le_antisymm hi (rowPlace_stop c' (ht ▸ d')))
    · have c' : 6 ≤ i.val := by scalar_tac
      refine (spec_ok _).2 ?_
      dsimp only
      omega
  apply spec_bind key
  intro i hi
  have h7 := rowPlace_lt t.val
  step as ⟨r, hr⟩
  rw [← hi, List.getElem?_eq_getElem (by omega), hr]

theorem row_ok {t : ℕ} {r : params.Row} (h : suite.ROWS.val[rowPlace t]? = some r) : RowOk r := by
  obtain ⟨r', -, e, -, -, hok, -⟩ := rows_fit _ (rowPlace_lt t)
  rwa [Option.some.inj (h.symm.trans e)]

theorem row_for {t : ℕ} (ht : t ≤ 128) {r : params.Row} (h : suite.ROWS.val[rowPlace t]? = some r) :
    RowFor r t := by
  obtain ⟨r', m, e, em, -, -, his⟩ := rows_fit _ (rowPlace_lt t)
  refine ⟨m, ?_, by rwa [Option.some.inj (h.symm.trans e)]⟩
  rw [← em]
  unfold rowPlace
  split_ifs <;> simp [ShortLived.rows, List.find?, *]

/-! ## Lists -/

theorem byte_at (x : Slice U8) (i : ℕ) (h : i < x.val.length) : ((bytes x.val).getD i 0).val = (x.val[i]).val :=
  bytes_getD h

theorem decode_under_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l x : Slice U8)
    (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    @list.List.decode_under X l x ⦃ r => match r with
    | .Ok v => ListWf (bytes x.val) ∧ bytes v.bytes.val = bytes x.val ∧ setNo v.set = (listOf (bytes x.val)).2 ∧
        v.t.val = (listOf (bytes x.val)).1.t ∧ v.n.val = (listOf (bytes x.val)).1.n ∧
        v.not_after.val = (listOf (bytes x.val)).1.last ∧
        List.ofFn (Rust.fixed 64 v.hash.val) = first (O.g (bytes l.val) (bytes x.val)) 64
    | .Err k => k = .Malformed ∧ ¬ ListWf (bytes x.val) ⦄ := by
  have hH : list.HEAD.val = 11 := by unfold list.HEAD; rfl
  have big := usize_big
  unfold list.List.decode_under
  dsimp only
  split_ifs with c0
  · exact (spec_ok _).2 ⟨rfl, fun w => by have := w.1; simp at this; scalar_tac⟩
  have hl : 11 ≤ x.val.length := by scalar_tac
  step as ⟨b0, h0⟩
  have e0 := byte_at x 0 (by omega)
  have e1 := byte_at x 1 (by omega)
  have e2 := byte_at x 2 (by omega)
  have rest (set : mldsa.params.Set) (hs : ((bytes x.val).getD 0 0).val = setNum set) (h65 : setNum set = 65 ∨ setNum set = 87)
      (hp : pkLen set = if setNum set = 65 then 1952 else 2592) :
      (do
        let i2 ← Slice.index_usize x 1#usize
        let t ← lift (UScalar.cast .Usize i2)
        let i3 ← Slice.index_usize x 2#usize
        let n ← lift (UScalar.cast .Usize i3)
        let len ← mldsa.params.Set.pk_len set
        if t < 2#usize then ok (core.result.Result.Err Abort.Malformed) else
        if n < t then ok (core.result.Result.Err Abort.Malformed) else
        if n > 128#usize then ok (core.result.Result.Err Abort.Malformed) else do
          let i5 ← n * len
          let i6 ← list.HEAD + i5
          if Slice.len x != i6 then ok (core.result.Result.Err Abort.Malformed) else do
            let v ← @hash.g X l x 64#usize
            let hash1 ← commit.digest_from (alloc.vec.Vec.deref v) 0#usize
            let i7 ← list.number_at x 3#usize
            let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 x
            ok (core.result.Result.Ok ({ set, t, n, not_after := i7, hash := hash1, bytes := v1 } : list.List))) ⦃ r =>
      match r with
      | .Ok v => ListWf (bytes x.val) ∧ bytes v.bytes.val = bytes x.val ∧ setNo v.set = (listOf (bytes x.val)).2 ∧
          v.t.val = (listOf (bytes x.val)).1.t ∧ v.n.val = (listOf (bytes x.val)).1.n ∧
          v.not_after.val = (listOf (bytes x.val)).1.last ∧
          List.ofFn (Rust.fixed 64 v.hash.val) = first (O.g (bytes l.val) (bytes x.val)) 64
      | .Err k => k = .Malformed ∧ ¬ ListWf (bytes x.val) ⦄ := by
    step as ⟨b1, h1⟩
    step as ⟨t, ht⟩
    step as ⟨b2, h2⟩
    step as ⟨n, hn⟩
    step with pk_len_spec as ⟨len, hlen⟩
    have ht' : t.val = ((bytes x.val).getD 1 0).val := by rw [e1, ← h1]; scalar_tac
    have hn' : n.val = ((bytes x.val).getD 2 0).val := by rw [e2, ← h2]; scalar_tac
    have hlen' : len.val ≤ 2592 := by rw [hlen, hp]; split_ifs <;> omega
    split_ifs with c1 c2 c3
    · exact (spec_ok _).2 ⟨rfl, fun w => by have := w.2.2.1; scalar_tac⟩
    · exact (spec_ok _).2 ⟨rfl, fun w => by have := w.2.2.2.1; scalar_tac⟩
    · exact (spec_ok _).2 ⟨rfl, fun w => by have := w.2.2.2.2.1; scalar_tac⟩
    have c3' : n.val ≤ 128 := by scalar_tac
    have hm : n.val * len.val ≤ 128 * 2592 := Nat.mul_le_mul c3' hlen'
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    have wf : ListWf (bytes x.val) ↔ x.val.length = i6.val := by
      rw [ListWf, hs, ← ht', ← hn', ← hp, ← hlen, bytes_length, h6, h5, hH]
      exact ⟨fun w => w.2.2.2.2.2, fun w => ⟨hl, h65, by scalar_tac, by scalar_tac, c3', w⟩⟩
    split_ifs with c4
    · exact (spec_ok _).2 ⟨rfl, fun w => by have := wf.1 w; scalar_tac⟩
    apply spec_bind (g_spec h l x 64#usize)
    rintro v ⟨lv, hv⟩
    apply spec_bind (digest_from_spec _ _ (by simp [lv]))
    intro d hd
    step as ⟨last, hlast⟩
    step as ⟨v1, hv1⟩
    refine ⟨wf.2 (by scalar_tac), by rw [hv1], hs.symm, ht', hn', hlast, ?_⟩
    rw [hd, deref_val, hv]
    exact ofFn_fix 64 _ (first_length _ _)
  split
  · exact rest .MlDsa65 (by rw [e0, ← h0]; rfl) (.inl rfl) rfl
  · exact rest .MlDsa87 (by rw [e0, ← h0]; rfl) (.inr rfl) rfl
  · rename_i n65 n87
    refine (spec_ok _).2 ⟨rfl, fun w => ?_⟩
    have := w.2.1
    rw [e0, ← h0] at this
    rcases this with c | c
    · exact n65 (UScalar.eq_of_val_eq c)
    · exact n87 (UScalar.eq_of_val_eq c)

theorem flatten_chunks (len n : ℕ) (y : Bytes) (h : y.length = n * len) :
    ((List.range n).map fun j => (y.drop (len * j)).take len).flatten = y := by
  have (k : ℕ) : ((List.range k).map fun j => (y.drop (len * j)).take len).flatten = y.take (len * k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.mul_succ, List.take_add]; simp
  rw [this, List.take_of_length_le (by rw [h, Nat.mul_comm])]

/-- Well-formed bytes are the encoding of the committee that they give. -/
theorem encode_listOf {x : Bytes} (h : ListWf x) : encodeList (listOf x).2 (listOf x).1 = x := by
  obtain ⟨hl, -, -, -, -, hn⟩ := h
  obtain ⟨a, b, c, y, rfl⟩ : ∃ a b c y, x = a :: b :: c :: y := by
    match x, hl with
    | a :: b :: c :: y, _ => exact ⟨a, b, c, y, rfl⟩
  have one (z : Fin 256) : Nilas.le 1 z.val = [z] := by simpa [number] using le_number [z]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons] at hl hn
  have h8 : (y.take 8).length = 8 := by simp; omega
  have e8 := le_number (y.take 8)
  rw [h8] at e8
  have ek := flatten_chunks (if a.val = 65 then 1952 else 2592) c.val (y.drop 8) (by simp only [List.length_drop]; omega)
  simp only [encodeList, listOf, List.getD_cons_zero, List.getD_cons_succ, one, List.drop_succ_cons, List.drop_zero, e8]
  simp only [List.drop_drop] at ek
  have : ∀ j, List.drop (11 + (if a.val = 65 then 1952 else 2592) * j) (a :: b :: c :: y) =
      List.drop (8 + (if a.val = 65 then 1952 else 2592) * j) y := fun j => by
    rw [show 11 + (if a.val = 65 then 1952 else 2592) * j = 8 + (if a.val = 65 then 1952 else 2592) * j + 1 + 1 + 1 by omega]
    rfl
  simp only [this, ek]
  simp

/-! ## The matrix and the group -/

theorem under_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l d : Slice U8)
    (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) : @list.Basis.under X l d ⦃ b =>
    Rust.fixed 32 b.rho.val = fix 32 (first (O.g (bytes l.val) (bytes d.val)) 32) ∧
    IsMat b.a (O.mat (Rust.fixed 32 b.rho.val)) ∧
    Within q 6 b.column.val ∧ modQ 6 b.column.val = ShortLived.column (O.mat (Rust.fixed 32 b.rho.val)) ⦄ := by
  unfold list.Basis.under
  apply spec_bind (g_spec h l d 32#usize)
  rintro v ⟨lv, hv⟩
  apply spec_bind (salt_from_spec _ _ (by simp [lv]))
  intro ρ hρ
  obtain ⟨m, e, hm⟩ := h.2.2.2.1 ρ
  simp only [nilas.hash.matrix, e, bind_tc_ok]
  apply spec_bind (first_column_spec m _ hm)
  rintro col ⟨c1, c2⟩
  refine (spec_ok _).2 ⟨?_, hm, c1, c2⟩
  rw [hρ, deref_val, hv]
  rfl

theorem decode_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (x : Slice U8) : @list.List.decode X x ⦃ r => match r with
    | .Ok v => ListWf (bytes x.val) ∧ bytes v.bytes.val = bytes x.val ∧ setNo v.set = (listOf (bytes x.val)).2 ∧
        v.t.val = (listOf (bytes x.val)).1.t ∧ v.n.val = (listOf (bytes x.val)).1.n ∧ v.not_after.val = (listOf (bytes x.val)).1.last ∧
        List.ofFn (Rust.fixed 64 v.hash.val) = first (O.g (label "nilas/list") (bytes x.val)) 64
    | .Err k => k = .Malformed ∧ ¬ ListWf (bytes x.val) ⦄ := by
  have eL : bytes suite.LIST.to_slice.val = label "nilas/list" := by rw [to_slice_val]; unfold suite.LIST; decide
  unfold list.List.decode
  simp only [lift, bind_tc_ok]
  rw [← eL]
  exact decode_under_spec h _ x

theorem distinct_decoded {v : list.List} {x : Bytes} (wf : ListWf x) (h1 : bytes v.bytes.val = x) (h2 : setNo v.set = (listOf x).2)
    (h4 : v.n.val = (listOf x).1.n) : list.List.distinct v ⦃ b => b = true ↔ (listOf x).1.keys.Nodup ⦄ := by
  have len : pkLen v.set = if (x.getD 0 0).val = 65 then 1952 else 2592 := by
    have w := wf.2.1
    have e : setNum v.set = (x.getD 0 0).val := h2
    rw [← e] at w ⊢
    cases hv : v.set <;> simp_all [setNum, pkLen]
  have hn : v.n.val = (x.getD 2 0).val := h4
  refine spec_mono (distinct_spec v (by rw [← bytes_length, h1, wf.2.2.2.2.2, hn, len])) fun b hb => ?_
  rw [hb, h1, hn, len]; rfl

theorem from_list_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (x : Slice U8) (v : list.List)
    (d : Std.Array U8 32#usize) (hd : Rust.fixed 32 d.val = O.domain) (e : @list.List.decode X x = ok (.Ok v)) :
    @list.Group.from_list X v d ⦃ grp => grp.list = v ∧ RowFor grp.row (listOf (bytes x.val)).1.t ∧
      ∀ share nonce, GroupIs O grp (paramsOf grp.row (listOf (bytes x.val)).1.t share nonce) (listOf (bytes x.val)).1
        (listOf (bytes x.val)).2 ⦄ := by
  have eR : bytes suite.RHO.to_slice.val = label "nilas/rho" := by rw [to_slice_val]; unfold suite.RHO; decide
  have hv := decode_spec h x
  rw [e, spec_ok] at hv
  obtain ⟨wf, h1, h2, h3, h4, h5, h6⟩ := hv
  unfold list.Group.from_list
  simp only [lift, bind_tc_ok]
  apply spec_bind (params_row_spec v.t)
  intro row hrow
  apply spec_bind (under_spec h _ _)
  rintro b ⟨b1, b2, b3, b4⟩
  rw [eR, to_slice_val, ← ofFn_fixed 32 _ d.property, hd] at b1
  have ea : aOf O = (Rust.fixed 32 b.rho.val, O.mat (Rust.fixed 32 b.rho.val)) := by rw [b1]; rfl
  have enc := encode_listOf wf
  refine (spec_ok _).2 ⟨rfl, row_for (t := (listOf (bytes x.val)).1.t) (wf.2.2.2.1.trans wf.2.2.2.2.1) (h3 ▸ hrow),
    fun share nonce => ⟨?_, wf.2.1, h2, h1.trans enc.symm, ?_, h3, h4, h5, ?_, rfl, rfl, rfl,
    rfl, rfl, row_ok hrow, by rw [ea], by rw [ea]; exact b2, b3, by rw [ea]; exact b4⟩⟩
  · refine ⟨wf.2.2.1, wf.2.2.2.1, wf.2.2.2.2.1, ?_, by simp [listOf]⟩
    rw [← h5]; scalar_tac
  · intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
    have hj' := List.mem_range.1 hj
    have := wf.2.2.2.2.2
    show List.length _ = if ((bytes x.val).getD 0 0).val = 65 then 1952 else 2592
    simp only [List.length_take, List.length_drop]
    generalize (if ((bytes x.val).getD 0 0).val = 65 then 1952 else 2592) = len at this ⊢
    have := Nat.mul_le_mul_right len (Nat.succ_le_of_lt hj')
    rw [Nat.succ_mul, Nat.mul_comm j] at this
    omega
  · simp only [ans]
    rw [enc, ← h6, fix_ofFn]

theorem group_new_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (x : Slice U8)
    (d : Std.Array U8 32#usize) (hd : Rust.fixed 32 d.val = O.domain) : @list.Group.new X x d ⦃ r => match r with
    | .Ok grp => ListGood (bytes x.val) ∧ RowFor grp.row (listOf (bytes x.val)).1.t ∧ ∀ share nonce, GroupIs O grp
        (paramsOf grp.row (listOf (bytes x.val)).1.t share nonce) (listOf (bytes x.val)).1 (listOf (bytes x.val)).2
    | .Err k => k = .Malformed ∧ ¬ ListGood (bytes x.val) ⦄ := by
  obtain ⟨r, e, hv⟩ := spec_imp_exists (decode_spec h x)
  unfold list.Group.new
  rw [e, bind_tc_ok]
  rcases r with v | k
  · obtain ⟨wf, h1, h2, -, h4, -⟩ := hv
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply spec_bind (distinct_decoded wf h1 h2 h4)
    intro b hb
    split
    · apply spec_bind (from_list_spec h x v d hd e)
      exact fun g hg => (spec_ok _).2 ⟨⟨wf, hb.1 ‹_›⟩, hg.2⟩
    · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ b = true› (hb.2 c.2)⟩
  · obtain ⟨rfl, hw⟩ := hv
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, fun c => hw c.1⟩

theorem group_of_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (x : Slice U8)
    (d : Std.Array U8 32#usize) (hd : Rust.fixed 32 d.val = O.domain) : @list.Group.of X x d ⦃ r => match r with
    | .Ok grp => @list.List.decode X x = ok (.Ok grp.list) ∧ RowFor grp.row (listOf (bytes x.val)).1.t ∧
      ∀ share nonce, GroupIs O grp (paramsOf grp.row (listOf (bytes x.val)).1.t share nonce) (listOf (bytes x.val)).1
        (listOf (bytes x.val)).2
    | .Err k => k = .Malformed ∧ ¬ ListWf (bytes x.val) ⦄ := by
  obtain ⟨r, e, hv⟩ := spec_imp_exists (decode_spec h x)
  unfold list.Group.of
  rw [e, bind_tc_ok]
  rcases r with v | k
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    apply spec_bind (from_list_spec h x v d hd e)
    exact fun g hg => (spec_ok _).2 ⟨by rw [hg.1], hg.2⟩
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 hv

theorem reads : Reads := fun _ => ⟨rfl, rfl, rfl⟩

theorem groups (O : Oracles) : Groups O :=
  ⟨⟨fun _ l x h _ => decode_under_spec h l x, fun _ x d h hd => group_of_spec h x d hd⟩,
    fun _ l d h _ => under_spec h l d, fun _ x d h hd => group_new_spec h x d hd⟩

/-! ## Rotations, and the list under its own label -/

theorem turns_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l : Slice U8) (kid : Std.Array U8 64#usize) (n : Usize)
    (hn : n.val ≤ 128) (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    @commit.turns X l kid n ⦃ r => r.val.length = n.val ∧ ∀ j < n.val, (r.val[j]!).val < 512 ∧
      ((r.val[j]!).val : ZMod 512) = Nilas.turn (words (O.g (bytes l.val) (bytes kid.val))) j ⦄ := by
  unfold commit.turns
  simp only [lift, bind_tc_ok]
  rw [← to_slice_val kid]
  exact exponents_spec h l kid.to_slice n hn

theorem spins_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l : Slice U8) (kid mu : Std.Array U8 64#usize)
    (salt : Std.Array U8 32#usize) (ds : Slice U8) (hd : ds.val.length ≤ 64 * 128) (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    @commit.spins X l kid mu salt ds ⦃ r => r.val.length = ds.val.length / 64 ∧
      ∀ j < ds.val.length / 64, (r.val[j]!).val < 512 ∧ ((r.val[j]!).val : ZMod 512) =
        Nilas.turn (words (O.g (bytes l.val) (bytes kid.val ++ bytes mu.val ++ bytes salt.val ++ bytes ds.val))) j ⦄ := by
  have big := usize_big
  have lk : kid.val.length = 64 := kid.property
  have lm : mu.val.length = 64 := mu.property
  have ls : salt.val.length = 32 := salt.property
  unfold commit.spins
  step as ⟨s, hs⟩
  step as ⟨v0, h0⟩
  have l0 : v0.val.length = 64 := by simp [h0, hs]
  step as ⟨s1, hs1⟩
  have m1 : s1.val.length = 64 := by simp [hs1]
  step as ⟨v1, h1⟩
  have l1 : v1.val.length = 128 := by rw [h1, List.length_append, l0, m1]
  step as ⟨s2, hs2⟩
  have m2 : s2.val.length = 32 := by simp [hs2]
  step as ⟨v2, h2⟩
  have l2 : v2.val.length = 160 := by rw [h2, List.length_append, l1, m2]
  step as ⟨v3, h3⟩
  step as ⟨n, hn⟩
  have hn' : n.val = ds.val.length / 64 := by scalar_tac
  have hb : bytes v3.deref.val = bytes kid.val ++ bytes mu.val ++ bytes salt.val ++ bytes ds.val := by
    simp [h3, h2, h1, h0, hs, hs1, hs2]
  rw [← hn', ← hb]
  exact exponents_spec h l _ n (by omega)

theorem derived (O : Oracles) : Derived O := by
  refine ⟨fun _ l kid n h _ hn => turns_spec h l kid n hn,
    fun _ l kid mu salt ds h _ hd => spins_spec h l kid mu salt ds hd,
    fun _ x => ⟨suite.LIST.to_slice, by rw [to_slice_val]; unfold suite.LIST; decide, ?_⟩⟩
  unfold list.List.decode
  simp only [lift, bind_tc_ok]

end Refine.Nilas
