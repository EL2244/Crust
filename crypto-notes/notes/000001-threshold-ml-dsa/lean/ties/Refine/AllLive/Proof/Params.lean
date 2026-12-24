import Refine.AllLive.Proof.Base
/-! # params.rs and tables.rs: the code's rows are the nine rows of the model -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust all_live
open Common hiding fixed
open AllLive

/-! ## The tables -/
theorem to_vec64 (s : Slice U64) : alloc.slice.Slice.to_vec core.clone.CloneU64 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU64 s fun _ _ => rfl)
  simp [e]
def narrowRows : List Row := [narrow5of9, narrow7of10, narrow11of15, narrow13of19, narrow17of25]
def stockRows : List Row := [stock3of5, stock4of7, stock5of9, stock7of10]
theorem table_of {N : Usize} (a : Array U64 N) {t : List ℕ} (h : a.val.map (·.val) = t) :
    (do let s ← lift (Array.to_slice a)
        alloc.slice.Slice.to_vec core.clone.CloneU64 s : Result (alloc.vec.Vec U64)) ⦃ v => v.val.map (·.val) = t ⦄ := by
  simp only [lift, bind_tc_ok]
  exact spec_mono (to_vec64 _) fun v hv => by rw [hv, Array.val_to_slice]; exact h
theorem narrow_5_9 : tables.NARROW_5_9.val.map (·.val) = narrow5of9Table := by unfold tables.NARROW_5_9; decide +kernel
theorem narrow_7_10 : tables.NARROW_7_10.val.map (·.val) = narrow7of10Table := by unfold tables.NARROW_7_10; decide +kernel
theorem narrow_11_15 : tables.NARROW_11_15.val.map (·.val) = narrow11of15Table := by unfold tables.NARROW_11_15; decide +kernel
theorem narrow_13_19 : tables.NARROW_13_19.val.map (·.val) = narrow13of19Table := by unfold tables.NARROW_13_19; decide +kernel
theorem narrow_17_25 : tables.NARROW_17_25.val.map (·.val) = narrow17of25Table := by unfold tables.NARROW_17_25; decide +kernel
theorem stock_3_5 : tables.STOCK_3_5.val.map (·.val) = stock3of5Table := by unfold tables.STOCK_3_5; decide +kernel
theorem stock_4_7 : tables.STOCK_4_7.val.map (·.val) = stock4of7Table := by unfold tables.STOCK_4_7; decide +kernel
theorem stock_5_9 : tables.STOCK_5_9.val.map (·.val) = stock5of9Table := by unfold tables.STOCK_5_9; decide +kernel
theorem stock_7_10 : tables.STOCK_7_10.val.map (·.val) = stock7of10Table := by unfold tables.STOCK_7_10; decide +kernel
theorem narrow_table (a : Usize) (h : a.val < narrowRows.length) :
    tables.narrow a ⦃ v => v.val.map (·.val) = narrowRows[a.val].tab ⦄ := by
  unfold tables.narrow
  generalize a.val = n at h
  match n, h with
  | 0, _ => exact table_of _ narrow_5_9
  | 1, _ => exact table_of _ narrow_7_10
  | 2, _ => exact table_of _ narrow_11_15
  | 3, _ => exact table_of _ narrow_13_19
  | 4, _ => exact table_of _ narrow_17_25
theorem stock_table (a : Usize) (h : a.val < stockRows.length) :
    tables.stock a ⦃ v => v.val.map (·.val) = stockRows[a.val].tab ⦄ := by
  unfold tables.stock
  generalize a.val = n at h
  match n, h with
  | 0, _ => exact table_of _ stock_3_5
  | 1, _ => exact table_of _ stock_4_7
  | 2, _ => exact table_of _ stock_5_9
  | 3, _ => exact table_of _ stock_7_10

/-! ## The lists of numbers -/
/-- The fourteen numbers of a row, as the code lists them. -/
def numbersOf (r : Row) : List ℕ :=
  [r.T, r.N, r.V, r.bnd, r.bits, r.hid, r.K, r.m] ++ (List.range 5).map (r.weights.getD · 0) ++ [r.dense]
theorem narrow_numbers : params.NARROW.val.map (fun a => nats a.val) = narrowRows.map numbersOf := by
  unfold params.NARROW; decide +kernel
theorem stock_numbers : params.STOCK.val.map (fun a => nats a.val) = stockRows.map numbersOf := by
  unfold params.STOCK; decide +kernel
/-- The place of a size in a list of rows: one that has it, or the length of the list if none has. -/
theorem place_spec (l : Slice (Array U64 14#usize)) (t n : U16) : params.place l t n ⦃ a =>
    let Has (j : ℕ) := ((l.val[j]!).val[0]!).val = t.val ∧ ((l.val[j]!).val[1]!).val = n.val
    (a.val < l.val.length ∧ Has a.val) ∨ (a.val = l.val.length ∧ ∀ j < l.val.length, ¬ Has j) ⦄ := by
  unfold params.place params.place_loop
  refine range_loop _ l.val.length (fun k (a : Usize) =>
    (a.val < l.val.length ∧ ((l.val[a.val]!).val[0]!).val = t.val ∧ ((l.val[a.val]!).val[1]!).val = n.val) ∨
    (a.val = l.val.length ∧ ∀ j < k, ¬ (((l.val[j]!).val[0]!).val = t.val ∧ ((l.val[j]!).val[1]!).val = n.val)))
    _ _ _ (by simp) (Nat.zero_le _) (.inr ⟨by simp, fun j hj => by simp at hj⟩) ?_ ?_
  · intro i it it' a hi e hI
    unfold params.place_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    step as ⟨r, hr⟩
    step as ⟨x, hx⟩
    simp only [lift, bind_tc_ok]
    have e0 : ((l.val[i.val]!).val[0]!).val = x.val := by rw [hx, hr, getElem!_pos l.val _ hi]; simp
    have keep (c : ¬ (((l.val[i.val]!).val[0]!).val = t.val ∧ ((l.val[i.val]!).val[1]!).val = n.val)) :
        (a.val < l.val.length ∧ ((l.val[a.val]!).val[0]!).val = t.val ∧ ((l.val[a.val]!).val[1]!).val = n.val) ∨
        (a.val = l.val.length ∧ ∀ j < i.val + 1, ¬ (((l.val[j]!).val[0]!).val = t.val ∧ ((l.val[j]!).val[1]!).val = n.val)) :=
      hI.imp_right fun h => ⟨h.1, fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h.2 j) fun e => e ▸ c⟩
    split
    · next c =>
      step as ⟨r', hr'⟩
      step as ⟨y, hy⟩
      have e1 : ((l.val[i.val]!).val[1]!).val = y.val := by rw [hy, hr', getElem!_pos l.val _ hi]; simp
      split
      · next c' => exact (spec_ok _).2 ⟨_, rfl, .inl ⟨hi, by rw [e0, c]; simp, by rw [e1, c']; simp⟩⟩
      · next c' => exact (spec_ok _).2 ⟨_, rfl, keep fun k => c' (UScalar.eq_of_val_eq (by rw [← e1, k.2]; simp))⟩
    · next c => exact (spec_ok _).2 ⟨_, rfl, keep fun k => c (UScalar.eq_of_val_eq (by rw [← e0, k.1]; simp))⟩
  · intro it a e hI
    unfold params.place_loop.body
    dsimp only; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
theorem number_at {a : Array U64 14#usize} {l : List ℕ} (h : nats a.val = l) (i : Usize) (hi : i.val < 14) :
    Array.index_usize a i ⦃ x => x.val = l.getD i.val 0 ⦄ := by
  step as ⟨x, hx⟩
  have := a.property
  rw [hx, ← h, nats, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
/-- What the casts of a row's numbers need. -/
def Castable (r : Row) : Prop := r.T < 256 ∧ r.N < 256 ∧ r.bits < 32 ∧ r.K < 2 ^ 16 ∧ r.dense < 256 ∧
  r.weights.length ≤ 5 ∧ ∀ e < 5, r.weights.getD e 0 < 256
theorem castable {r : Row} (h : r ∈ rows) : Castable r := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Castable <;> decide
theorem padded_five (l : List ℕ) (h : l.length ≤ 5) : [(l.getD 0 0 : ℤ), l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0] =
    (l.map (↑)) ++ List.replicate (5 - l.length) 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢
  omega
theorem hcast32 (x : U64) (h : x.val < 256) : (UScalar.hcast .I32 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem cast_usize (x : U64) (h : x.val < 2 ^ 16) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]; refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by omega) ?_))
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
theorem row_spec (a : Array U64 14#usize) (v : alloc.vec.Vec U64) {r : Row} (hr : r ∈ rows) (ha : nats a.val = numbersOf r)
    (hv : v.val.map (·.val) = r.tab) : params.row (pieces r) a v ⦃ x => IsRow x r ⦄ := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := castable hr
  unfold params.row
  simp only [lift, bind_tc_ok]
  refine spec_bind (number_at ha _ (by simp)) fun x0 (h0 : x0.val = r.T) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x1 (h1 : x1.val = r.N) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x8 (h8 : x8.val = r.weights.getD 0 0) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x9 (h9 : x9.val = r.weights.getD 1 0) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x10 (h10 : x10.val = r.weights.getD 2 0) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x11 (h11 : x11.val = r.weights.getD 3 0) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x12 (h12 : x12.val = r.weights.getD 4 0) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x13 (h13 : x13.val = r.dense) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x2 (h2 : x2.val = r.V) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x3 (h3 : x3.val = r.bnd) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x4 (h4 : x4.val = r.bits) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x5 (h5 : x5.val = r.hid) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x6 (h6 : x6.val = r.K) => ?_
  refine spec_bind (number_at ha _ (by simp)) fun x7 (h7 : x7.val = r.m) => ?_
  refine (spec_ok _).2 ⟨?_, by rw [← h0]; scalar_tac, by rw [← h1]; scalar_tac, h2, h3, by rw [← h4]; scalar_tac, h5,
    by rw [← h6]; exact cast_usize x6 (by omega), h7, hv, by rw [← h13]; exact hcast32 _ (by omega), ?_⟩
  · unfold pieces; split_ifs with c <;> simp [c]
  · rw [← padded_five _ c6, ← h8, ← h9, ← h10, ← h11, ← h12, ← hcast32 x8 (h8 ▸ c7 0 (by omega)), ← hcast32 x9 (h9 ▸ c7 1 (by omega)),
      ← hcast32 x10 (h10 ▸ c7 2 (by omega)), ← hcast32 x11 (h11 ▸ c7 3 (by omega)), ← hcast32 x12 (h12 ▸ c7 4 (by omega))]
    rfl

/-- The search in one of the two lists. -/
theorem find_in {N : Usize} (A : Array (Array U64 14#usize) N) (l : List Row) (kind : params.Pieces)
    (table : Usize → Result (alloc.vec.Vec U64)) (hA : A.val.map (fun a => nats a.val) = l.map numbersOf)
    (hl : ∀ r, r ∈ l ↔ r ∈ rows ∧ pieces r = kind)
    (ht : ∀ (a : Usize) (h : a.val < l.length), table a ⦃ v => v.val.map (·.val) = l[a.val].tab ⦄) (t n : U16) :
    (do let p ← params.place A.to_slice t n
        if p < Slice.len A.to_slice then do
          let a ← Array.index_usize A p
          let v ← table p
          let r ← params.row kind a v
          ok (some r)
        else ok none : Result (Option params.Row)) ⦃ o => match o with
      | none => ∀ r ∈ rows, ¬ (pieces r = kind ∧ r.T = t.val ∧ r.N = n.val)
      | some x => ∃ r ∈ rows, pieces r = kind ∧ r.T = t.val ∧ r.N = n.val ∧ IsRow x r ⦄ := by
  have len : A.val.length = l.length := by simpa using congrArg List.length hA
  have num (j : ℕ) (h : j < l.length) : nats (A.val[j]!).val = numbersOf l[j] := by
    have := congrArg (·[j]?) hA
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, List.getElem?_eq_getElem (len ▸ h), Option.map_some,
      Option.some.injEq] at this
    rwa [getElem!_pos A.val j (len ▸ h)]
  have head (j : ℕ) (h : j < l.length) : ((A.val[j]!).val[0]!).val = l[j].T ∧ ((A.val[j]!).val[1]!).val = l[j].N := by
    have e := num j h
    generalize A.val[j]! = a at e
    have := a.property
    have get (i : ℕ) (hi : i < 14) : (a.val[i]!).val = (numbersOf l[j]).getD i 0 := by
      rw [← e, nats, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, getElem!_pos a.val i (by simpa using hi)]
    exact ⟨get 0 (by omega), get 1 (by omega)⟩
  refine spec_bind (place_spec _ t n) fun p hp => ?_
  simp only [Array.val_to_slice, len] at hp
  have top : (Slice.len A.to_slice).val = l.length := by simp [← len]
  rcases hp with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [if_pos (by scalar_tac)]
    obtain ⟨m1, m2⟩ := (hl _).1 (List.getElem_mem h1)
    refine spec_bind (Array.index_usize_spec A p (len ▸ h1 : p.val < A.val.length)) fun a ha => ?_
    refine spec_bind (ht p h1) fun v hv => ?_
    have e := num _ h1
    rw [getElem!_pos A.val _ (len ▸ h1), ← ha] at e
    refine spec_bind (m2 ▸ row_spec a v m1 e hv) fun x hx => (spec_ok _).2 ?_
    exact ⟨_, m1, m2, (head _ h1).1 ▸ h2, (head _ h1).2 ▸ h3, hx⟩
  · rw [if_neg (by scalar_tac)]
    refine (spec_ok _).2 fun r hr ⟨k, e1, e2⟩ => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hl r).2 ⟨hr, k⟩)
    exact h2 j hj ⟨(head j hj).1.trans e1, (head j hj).2.trans e2⟩
theorem rows_eq : rows = narrowRows ++ stockRows := rfl
theorem narrow_kind {r : Row} (h : r ∈ narrowRows) : pieces r = .Narrow := by
  simp only [narrowRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> exact if_pos rfl
theorem stock_kind {r : Row} (h : r ∈ stockRows) : pieces r = .Stock := by
  simp only [stockRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact if_neg (by decide)
theorem find_spec (kind : params.Pieces) (t n : U16) : params.Row.find kind t n ⦃ o => match o with
    | none => ∀ r ∈ rows, ¬ (pieces r = kind ∧ r.T = t.val ∧ r.N = n.val)
    | some x => ∃ r ∈ rows, pieces r = kind ∧ r.T = t.val ∧ r.N = n.val ∧ IsRow x r ⦄ := by
  unfold params.Row.find
  cases kind <;> simp only [lift, bind_tc_ok]
  · refine find_in _ narrowRows _ _ narrow_numbers (fun r => ⟨fun h => ⟨rows_eq ▸ List.mem_append_left _ h, narrow_kind h⟩,
      fun h => (List.mem_append.1 (rows_eq ▸ h.1)).resolve_right fun c => ?_⟩) narrow_table t n
    exact absurd (h.2.symm.trans (stock_kind c)) (by simp)
  · refine find_in _ stockRows _ _ stock_numbers (fun r => ⟨fun h => ⟨rows_eq ▸ List.mem_append_right _ h, stock_kind h⟩,
      fun h => (List.mem_append.1 (rows_eq ▸ h.1)).resolve_left fun c => ?_⟩) stock_table t n
    exact absurd (h.2.symm.trans (narrow_kind c)) (by simp)

/-! ## Names -/
theorem rowName_inj {r r' : Row} (h : r ∈ rows) (h' : r' ∈ rows) (e : rowName r = rowName r') : r = r' := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd e (by simp [rowName, narrow5of9, narrow7of10, narrow11of15, narrow13of19, narrow17of25,
      stock3of5, stock4of7, stock5of9, stock7of10])
theorem rowName_length (r : Row) : (rowName r).length = 3 := rfl
/-- Three bytes name the row of this kind and these sizes. -/
theorem rowName_iff {r : Row} (h : r ∈ rows) (a b c : U8) : [byte a, byte b, byte c] = rowName r ↔
    a.val = (if pieces r = .Narrow then 1 else 2) ∧ r.T = b.val ∧ r.N = c.val := by
  obtain ⟨c1, c2, -⟩ := castable h
  have k : ((if r.kind = .narrow then 1 else 2 : Fin 256)).val = if pieces r = .Narrow then 1 else 2 := by
    unfold pieces; split_ifs <;> first | rfl | contradiction
  simp only [rowName, List.cons.injEq, and_true, Fin.ext_iff, byte_val, Fin.val_ofNat, Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2, k]
  exact and_congr_right' (and_congr eq_comm eq_comm)
theorem named_spec (b : Slice U8) (hb : 3 ≤ b.val.length) : params.Row.named b ⦃ o => match o with
    | none => ∀ r ∈ rows, (bytes b.val).take 3 ≠ rowName r
    | some x => ∃ r ∈ rows, (bytes b.val).take 3 = rowName r ∧ IsRow x r ⦄ := by
  have e : (bytes b.val).take 3 = [byte b.val[0], byte b.val[1], byte b.val[2]] := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    have : i < 3 := by simpa using h2
    interval_cases i <;> simp [bytes]
  have go (kind : params.Pieces) (h0 : b.val[0].val = if kind = .Narrow then 1 else 2) :
      (do let i1 ← Slice.index_usize b 1#usize
          let i3 ← Slice.index_usize b 2#usize
          params.Row.find kind (core.convert.num.FromU16U8.from i1) (core.convert.num.FromU16U8.from i3) : Result (Option params.Row)) ⦃ o => match o with
        | none => ∀ r ∈ rows, (bytes b.val).take 3 ≠ rowName r
        | some x => ∃ r ∈ rows, (bytes b.val).take 3 = rowName r ∧ IsRow x r ⦄ := by
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hx' : (core.convert.num.FromU16U8.from x).val = x.val := by simp
    have hy' : (core.convert.num.FromU16U8.from y).val = y.val := by simp
    refine spec_mono (find_spec kind _ _) fun o ho => ?_
    rw [e]
    cases o with
    | none =>
      intro r hr k
      obtain ⟨k0, k1, k2⟩ := (rowName_iff hr ..).1 k
      refine ho r hr ⟨?_, by rw [k1, hx', hx], by rw [k2, hy', hy]⟩
      rw [h0] at k0
      cases kind <;> generalize pieces r = p at k0 ⊢ <;> cases p <;> simp at k0 ⊢
    | some z =>
      obtain ⟨r, hr, k0, k1, k2, k3⟩ := ho
      exact ⟨r, hr, (rowName_iff hr ..).2 ⟨by rw [k0, h0], by rw [k1, hx', hx], by rw [k2, hy', hy]⟩, k3⟩
  unfold params.Row.named
  step as ⟨i, hi⟩
  split
  · exact go .Narrow (by rw [if_pos rfl]; exact congrArg UScalar.val hi.symm)
  · exact go .Stock (by rw [if_neg (by simp)]; exact congrArg UScalar.val hi.symm)
  · next n1 n2 =>
    refine (spec_ok _).2 fun r hr k => ?_
    rw [e] at k
    have k0 := ((rowName_iff hr ..).1 k).1
    split_ifs at k0
    · exact n1 (UScalar.eq_of_val_eq (by rw [hi]; exact k0))
    · exact n2 (UScalar.eq_of_val_eq (by rw [hi]; exact k0))
theorem name_spec {x : params.Row} {r : Row} (h : IsRow x r) : params.Row.name x ⦃ a => bytes a.val = rowName r ⦄ := by
  unfold params.Row.name
  have eq : params.Pieces.Insts.CoreCmpPartialEqPieces.eq x.kind .Narrow ⦃ c => c = true ↔ x.kind = .Narrow ⦄ := by
    cases x.kind <;> simp [params.Pieces.Insts.CoreCmpPartialEqPieces.eq, read_discriminant, params.Pieces.read_discriminant]
  refine spec_bind eq fun c hc => ?_
  have b (y : U16) : byte (UScalar.cast .U8 y) = .ofNat 256 y.val := Fin.ext (by rw [byte_val, UScalar.cast_val_eq]; rfl)
  rw [h.1] at hc
  unfold rowName
  rw [← h.2.1, ← h.2.2.1, ← b, ← b]
  split_ifs with k k' k'
  · simp only [lift, bind_tc_ok]; exact (spec_ok _).2 rfl
  · exact absurd (hc.1 k) k'
  · exact absurd (hc.2 k') k
  · simp only [lift, bind_tc_ok]; exact (spec_ok _).2 rfl

/-! ## Lengths and reads -/
@[step] theorem response_spec : params.RESPONSE ⦃ n => n.val = 3680 ⦄ := by
  unfold params.RESPONSE params.L; step*
@[step] theorem piece_len_spec : params.PIECE ⦃ n => n.val = 1408 ⦄ := by
  unfold params.PIECE params.L params.K; step*
theorem padded_len_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) :
    params.Row.padded_len x ⦃ n => n.val = 192 * r.bits ⦄ := by
  have := (castable hr).2.2.1
  have e := h.2.2.2.2.2.1
  unfold params.Row.padded_len params.K
  step*
theorem parties_row {x : params.Row} {r : Row} (h : IsRow x r) : params.Row.parties x ⦃ n => n.val = r.N ⦄ := by
  simp [params.Row.parties, core.convert.IntoFrom.into, h.2.2.1]
theorem share_len_spec {x : params.Row} {r : Row} (h : IsRow x r) (hr : r ∈ rows) :
    params.Row.share_len x ⦃ n => n.val = 1408 + 32 * r.N ⦄ := by
  have := (castable hr).2.1
  unfold params.Row.share_len
  refine spec_bind (parties_row h) fun n hn => ?_
  step*
theorem row_clone (x : params.Row) : params.Row.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄ := by
  unfold params.Row.Insts.CoreCloneClone.clone params.Pieces.Insts.CoreCloneClone.clone
  simp only [lift, bind_tc_ok]
  refine spec_bind (core.array.CloneArray.clone_spec core.clone.CloneI32 x.weights fun _ _ => rfl) fun a ha => ?_
  obtain ⟨s', e, k⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := x.table.slice) fun _ _ => rfl)
  have : alloc.vec.CloneVec.clone core.clone.CloneU64 x.table = ok x.table := by simp [alloc.vec.CloneVec.clone, e, ← k]
  rw [this, ← ha]
  simp
/-- The field sizes of Reads. -/
theorem sizes_spec (x : params.Row) (r : Row) (h : IsRow x r) : params.Row.parties x ⦃ n => n.val = r.N ⦄ ∧
    params.Row.impl.attempts x ⦃ n => n.val = r.K ⦄ ∧ params.Row.numbers x ⦃ a => nats a.val = [r.V, r.bnd, r.m, r.bits, r.hid] ⦄ ∧
    params.Row.impl.table x ⦃ s => nats s.val = r.tab ⦄ ∧ params.Row.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄ := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := h
  refine ⟨by simp [params.Row.parties, core.convert.IntoFrom.into, h3], (spec_ok _).2 h8, ?_, (spec_ok _).2 (by rw [← h10]; simp [nats, alloc.vec.Vec.deref]), row_clone x⟩
  simp [params.Row.numbers, core.convert.IntoFrom.into, nats, h4, h5, h6, h7, h9]

/-! ## The shapes of the samplers, and the premise of the model's theorem -/
theorem nonce_fits {r : Row} (h : r ∈ rows) : Refine.Gauss.Fits (32 * r.V, 1) (r.V, 1) 5 6 := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem pad_fits : Refine.Gauss.Fits (2 ^ 31, 1) (1, 1) 5 6 := by decide +kernel
theorem row_ok {r : Row} (h : r ∈ rows) : r.Ok := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> decide +kernel
end AllLive.Tie
