import Refine.Seed.Proof.TableModel

/-! # A vote's field, and the seed that T fields open -/

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Rust Result ControlFlow

namespace Vote

theorem same_arr {n} (a b : Std.Array U8 n) : wire.same a.to_slice b.to_slice = ok (decide (a = b)) := by
  obtain ⟨y, e, h⟩ := spec_imp_exists (show wire.same a.to_slice b.to_slice ⦃ r => r = true ↔ a.val = b.val ⦄ by
    unfold wire.same; rw [slice_eq]; simp)
  rw [e]
  exact congrArg ok (Bool.eq_iff_iff.2 (h.trans ⟨fun e => decide_eq_true (Std.Array.ext _ _ e), fun e => by rw [of_decide_eq_true e]⟩))

theorem nats_key (a : Std.Array U8 32#usize) : nats a.val = List.ofFn fun i => (key a i).val := by
  have hl : a.val.length = 32 := by simp
  apply List.ext_getElem (by simp [nats])
  intro i h1 h2
  have hi : i < a.val.length := by simpa [nats] using h1
  simp only [nats, List.getElem_map, List.getElem_ofFn, key, getElem!_pos a.val i hi]
  rfl

theorem setBytes_eq (l : List U16) : setBytes (nats l) = List.ofFn fun i : Fin 16 => ((List.range 8).map fun b =>
    if (l.map (·.val)).contains (8 * i.val + b + 1) then 2 ^ b else 0).sum := by
  unfold setBytes
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.contains_iff_mem, nats]

/-- One more helper: the first f + 1 that pass among the first k + 1. -/
theorem take_step {α : Type} (p : α → Bool) (l : List α) (f k : ℕ) (hk : k < l.length) :
    ((l.take (k + 1)).filter p).take (f + 1) =
      if (((l.take k).filter p).take (f + 1)).length ≤ f ∧ p l[k] = true then
        ((l.take k).filter p).take (f + 1) ++ [l[k]] else ((l.take k).filter p).take (f + 1) := by
  rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.length_take]
  generalize (l.take k).filter p = A
  by_cases c : A.length ≤ f
  · rw [List.take_of_length_le (l := A) (by omega)]
    by_cases q : p l[k] = true
    · rw [if_pos ⟨by omega, q⟩, List.filter_cons_of_pos q, List.filter_nil, List.take_of_length_le (by simp; omega)]
    · rw [if_neg fun h => q h.2, List.filter_cons_of_neg q, List.filter_nil, List.append_nil,
        List.take_of_length_le (by omega)]
  · rw [if_neg fun h => c (by have := h.1; omega), List.take_append_of_le_length (by omega)]

theorem gave_spec (o : Option (alloc.vec.Vec U16)) : table.gave o ⦃ b => b = o.isSome ⦄ := by
  unfold table.gave
  cases o <;> simp [zeroize.Zeroizing.new]

/-- The loop over the listed helpers keeps the first f + 1 whose key passes the test p, with their keys K. -/
theorem field_loop_spec [varve.Ext] (st : setup.Setup) (hd : table.Head) (rw : table.Row) (j : U16) (k n c : Usize)
    (ks : alloc.vec.Vec (zeroize.Zeroizing (Std.Array U8 32#usize))) (p : U16 → Bool) (K : U16 → List ℕ)
    (hf : st.f.val ≤ 128) (hn : n.val = hd.helpers.val.length) (hl : ks.val.length = hd.helpers.val.length)
    (h : ∀ (i : Usize) (hi : i.val < hd.helpers.val.length),
      table.short_key hd.run rw.u j hd.helpers.val[i.val] (ks.val[i.val]'(by omega)).val ⦃ κ =>
        nats κ.val = K hd.helpers.val[i.val] ∧
        table.Row.helped rw st hd k i κ ⦃ o => o.isSome = p hd.helpers.val[i.val] ⦄ ⦄) :
    table.Voter.field_loop ⟨0#usize, n⟩ j ks st.sid st.n st.f st.t st.plan st.keys st.encapsulation hd.sid hd.run hd.dealers
      hd.missing hd.helpers hd.coin hd.capsules rw k (alloc.vec.Vec.new U16) (alloc.vec.Vec.with_capacity U8 c) ⦃ r =>
        r.1.val = (hd.helpers.val.filter p).take (st.f.val + 1) ∧ nats r.2.val = r.1.val.flatMap K ∧
        r.2.val.length = 32 * r.1.val.length ⦄ := by
  have := usize_big
  unfold table.Voter.field_loop
  refine index_loop _ (fun c (x : alloc.vec.Vec U16 × alloc.vec.Vec U8) =>
    x.1.val = ((hd.helpers.val.take c).filter p).take (st.f.val + 1) ∧ nats x.2.val = x.1.val.flatMap K ∧
    x.2.val.length = 32 * x.1.val.length) _ _ _ _ (by simp) (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' ⟨nm, ky⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi' : i.val < hd.helpers.val.length := by omega
    have nxt := take_step p hd.helpers.val st.f.val i.val hi'
    rw [← h1] at nxt
    unfold table.Voter.field_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨z, hz⟩
    step as ⟨a, ha⟩
    have hx' : x = hd.helpers.val[i.val] := hx
    have hz' : z = ks.val[i.val]'(by omega) := hz
    rw [ha, hz', hx']
    apply spec_bind (h i hi')
    rintro κ ⟨k1, k2⟩
    split
    · rename_i c
      have c' : nm.val.length ≤ st.f.val := by scalar_tac
      apply spec_bind k2
      intro o ho
      apply spec_bind (gave_spec o)
      rintro b rfl
      split
      · rename_i q
        have q' : p hd.helpers.val[i.val] = true := by rw [← ho]; simpa using q
        step as ⟨y, hy⟩
        step as ⟨nm1, hn1⟩
        step as ⟨s, hs⟩
        have ls : s.val = κ.val := by rw [hs]; simp
        have lκ : κ.val.length = 32 := by simp
        step as ⟨ky1, hk1⟩
        have hy' : y = hd.helpers.val[i.val] := hy
        refine ⟨_, rfl, ?_, ?_, ?_⟩
        · rw [nxt, if_pos ⟨c', q'⟩, hn1, hy']
        · dsimp only
          rw [hk1, hn1, ls, List.flatMap_append, ← h2, List.flatMap_singleton, hy', ← k1]
          simp [nats]
        · dsimp only
          rw [hk1, hn1, ls, List.length_append, List.length_append, h3, lκ]; simp; omega
      · rename_i q
        have q' : ¬ p hd.helpers.val[i.val] = true := by rw [← ho]; simpa using q
        simp only [spec_ok]
        exact ⟨_, rfl, by rw [nxt, if_neg fun w => q' w.2], h2, h3⟩
    · rename_i c
      simp only [spec_ok]
      exact ⟨_, rfl, by rw [nxt, if_neg fun w => c (by have := w.1; scalar_tac)], h2, h3⟩
  · rintro it it' ⟨nm, ky⟩ e ⟨h1, h2, h3⟩
    unfold table.Voter.field_loop.body
    simp only [e, bind_tc_ok]
    rw [hn, List.take_length] at h1
    exact ⟨_, rfl, h1, h2, h3⟩

variable {S : Type} {run : S → Dig} {st : setup.Setup} {hd : table.Head} {rw : table.Row}
  {ω : (setupOf S st).Draws Key Key} {s : S} {D : (setupOf S st).Deal} {X : (setupOf S st).Fix Key}

theorem short_key_spec [varve.Ext] {r : Std.Array U8 48#usize} (ho : Oracles st run r ω s) (u : Usize) (j h : U16)
    (κ : Std.Array U8 32#usize) (hu : u.val < 2 ^ 32) (hj : j.val < 256) (hh : h.val < 256) :
    table.short_key r u j h κ ⦃ k => key k = ω.key s (r32 u.val) (pt j) (pt h) (key κ) ⦄ := by
  unfold table.short_key
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e : i.val = u.val := by rw [hi]; scalar_tac
  have e1 : i1.val = j.val := by rw [hi1]; scalar_tac
  have e2 : i2.val = h.val := by rw [hi2]; scalar_tac
  refine spec_mono (ho.2.1 i i1 i2 κ) fun k hk => ?_
  rw [hk, e]
  unfold pt fv
  rw [e1, e2]

open Classical in
/-- A listed helper's entry takes a key exactly if the key fits in the model. -/
theorem helped_fits [varve.Ext] (hs : SetupOk st) (ho : Oracles st run hd.run ω s) (hh : HeadIs st hd ω s D X)
    (hr : RowHolds st hd rw ω s D X) {j : U16} (k i : Usize) (hk : hd.missing.val.idxOf? j = some k.val)
    (hi : i.val < hd.helpers.val.length) (κ : Std.Array U8 32#usize) :
    table.Row.helped rw st hd k i κ ⦃ o => o.isSome =
      decide (_root_.Seed.Setup.Fits ω s D X (rowN rw) (pt j) (pt hd.helpers.val[i.val]) (key κ)) ⦄ := by
  obtain ⟨hk', ej, -⟩ := List.idxOf?_eq_some_iff.1 hk
  refine spec_mono (helped_spec (fine hs hh.1 (Model.rowOk_of hs hr) (Model.padIs_of ho)) k i κ hk' hi) fun o ⟨_, h⟩ => ?_
  have idx : (nats hd.helpers.val).idxOf? hd.helpers.val[i.val].val = some i.val := by
    rw [nats_idx]
    refine List.idxOf?_eq_some_iff.2 ⟨hi, rfl, fun a ha e => ?_⟩
    have := List.pairwise_iff_getElem.1 hh.1.2.2.2.1 a i.val (by omega) hi ha
    rw [e] at this
    exact lt_irrefl _ this
  have m := Model.helper_eq hh hr hk (x := hd.helpers.val[i.val].val) (List.mem_map_of_mem (List.getElem_mem hi)) (key κ)
  rw [idx, Option.bind_some, Model.row_val hs hr.2.1] at m
  dsimp only at h
  rw [ej, m] at h
  have := congrArg Option.isSome h
  rw [Option.isSome_map] at this
  rw [this]
  split_ifs with c
  · exact (decide_eq_true c).symm
  · exact (decide_eq_false c).symm

end Vote

open Classical in
theorem votes [varve.Ext] : Votes := by
  intro st hd rw view vt S run ω s D X hs ho hh hr hb hv
  have := usize_big
  have H := fine hs hh.1 (Model.rowOk_of hs hr) (Model.padIs_of ho)
  have hn := hs.2.1
  have hf : st.f.val ≤ 128 := by have := hs.2.2.1; omega
  unfold table.Voter.field
  apply spec_bind (Pₘ := (· = st.sid.to_slice)) ((spec_ok _).2 rfl)
  rintro _ rfl
  apply spec_bind (Pₘ := (· = vt.sid.to_slice)) ((spec_ok _).2 rfl)
  rintro _ rfl
  rw [Vote.same_arr, bind_tc_ok]
  apply spec_bind (Pₘ := (· = (hd, true))) (by simp [lift, Vote.same_arr, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2])
  rintro _ rfl
  simp only [uncurry_apply_pair, if_true]
  apply spec_bind (serves_spec rw st view hs.2.2.2.2 hb)
  rintro sv hsv
  split
  swap
  · rename_i c
    simp only [spec_ok]
    rw [if_neg fun w => c (hsv.2 w)]; rfl
  rename_i c
  rw [if_pos (hsv.1 c)]
  unfold voteField
  apply spec_bind (place_spec _ vt.j)
  intro o ho1
  rw [deref_val] at ho1
  cases o with
  | some k =>
    obtain ⟨hk, ej, -⟩ := List.idxOf?_eq_some_iff.1 ho1.symm
    have hj : vt.j ∈ hd.dealers.val := ej ▸ List.getElem_mem hk
    rw [if_pos hj]
    simp only [core.option.Option.is_some, Option.isSome_some, if_true]
    step as ⟨a, ha⟩
    apply spec_bind (Vote.short_key_spec ho rw.u vt.j 0#u16 a H.row (H.dealers _ hj) (by simp))
    intro a1 h1
    step as ⟨a2, h2⟩
    step as ⟨s1, h3⟩
    step as ⟨v, h4⟩
    have : key a1 = _root_.Seed.Setup.derived ω s X (rowN rw) (pt vt.j) 0 := by
      rw [h1, ha, hv.1, show pt 0#u16 = 0 by simp [pt, fv]]
      simp [_root_.Seed.Setup.derived, _root_.Seed.Setup.trueKey, _root_.Seed.Setup.name, rowN]
    rw [Option.map_some, h4, h3, h2, ← this, ← Vote.nats_key]
    simp
  | none =>
    have hj : vt.j ∉ hd.dealers.val := List.idxOf?_eq_none_iff.1 ho1.symm
    rw [if_neg hj]
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
    apply spec_bind (place_spec _ vt.j)
    intro o1 ho2
    rw [deref_val] at ho2
    cases o1 with
    | none =>
      rw [if_neg (List.idxOf?_eq_none_iff.1 ho2.symm)]
      simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
      rfl
    | some k =>
      replace ho2 : hd.missing.val.idxOf? vt.j = some k.val := ho2.symm
      obtain ⟨hk, ej, -⟩ := List.idxOf?_eq_some_iff.1 ho2
      have hm : vt.j ∈ hd.missing.val := ej ▸ List.getElem_mem hk
      obtain ⟨lk, hkeys⟩ := hv.2.1 hm
      have lk' : vt.keys.val.length = hd.helpers.val.length := lk
      rw [if_pos hm]
      simp only [Rust.branch_some, bind_tc_ok]
      step as ⟨i0, h0⟩
      unfold wire.KEY
      step as ⟨room, hroom⟩
      apply spec_bind (Vote.field_loop_spec st hd rw vt.j k _ room vt.keys
        (fun h => decide (_root_.Seed.Setup.Fits ω s D X (rowN rw) (pt vt.j) (pt h)
          (_root_.Seed.Setup.derived ω s X (rowN rw) (pt vt.j) (pt h))))
        (fun h => List.ofFn fun i => (_root_.Seed.Setup.derived ω s X (rowN rw) (pt vt.j) (pt h) i).val)
        hf (by simpa using lk') lk' ?_)
      · rintro ⟨nm, ky⟩ ⟨e1, e2, e3⟩
        dsimp only at e1 e2 e3 ⊢
        have sub : ∀ x ∈ nm.val, x ∈ hd.helpers.val := fun x hx =>
          List.mem_of_mem_filter (List.mem_of_mem_take (e1 ▸ hx))
        have ln : nm.val.length ≤ st.f.val + 1 := by rw [e1]; exact List.length_take_le ..
        step as ⟨kept, hkept⟩
        step as ⟨i2, h6⟩
        have len := (congrArg List.length e1).trans List.length_take
        split
        · simp only [spec_ok]
          rw [if_neg (by scalar_tac)]; rfl
        · apply spec_bind (Trees.set_bytes_spec _ fun x hx => by
            rw [deref_val] at hx
            have := hh.1.2.2.2.2.1 x (sub x hx); omega)
          intro a ha
          step as ⟨s3, h3⟩
          step as ⟨out, h4⟩
          have lo : out.val = a.val := by rw [h4, h3]; simp
          have la : a.val.length = 16 := by simp
          step as ⟨held, eh⟩
          obtain rfl : held = ky := eh.trans hkept
          apply spec_bind (extend_spec out _ (by rw [deref_val, lo, la]; omega))
          intro out1 h5
          simp only [ct.open_slice, bind_tc_ok, spec_ok]
          rw [if_pos (by scalar_tac), ← e1, Option.map_some, h5, deref_val, lo, ← e2, ← Vote.setBytes_eq, ← deref_val nm, ← ha]
          simp [nats]
      · intro i hi
        have hx := hh.1.2.2.2.2.1 _ (List.getElem_mem hi)
        refine spec_mono (Vote.short_key_spec ho rw.u vt.j _ _ H.row (H.missing _ hm) (by omega)) fun κ hκ => ?_
        have ne : pt hd.helpers.val[i.val] ≠ 0 := fun e => by
          have := Model.cast_inj (a := hd.helpers.val[i.val].val) (b := 0) (by omega) (by omega) (by rw [Nat.cast_zero]; exact e)
          omega
        have hz := hkeys i.val hi
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map, getElem!_pos hd.helpers.val i.val hi] at hz
        have : key κ = _root_.Seed.Setup.derived ω s X (rowN rw) (pt vt.j) (pt hd.helpers.val[i.val]) := by
          rw [hκ, hz]
          by_cases q : pt hd.helpers.val[i.val] ∈ X.forged
          · rcases w : X.capsule (pt vt.j) (pt hd.helpers.val[i.val]) with _ | κ' <;>
              simp [_root_.Seed.Setup.derived, _root_.Seed.Setup.trueKey, _root_.Seed.Setup.name, rowN, q, w, ne]
          · simp [_root_.Seed.Setup.derived, _root_.Seed.Setup.trueKey, _root_.Seed.Setup.name, rowN, q, ne]
        exact ⟨by rw [Vote.nats_key, this], this ▸ Vote.helped_fits hs ho hh hr k i ho2 hi κ⟩

theorem open_seeds [varve.Ext] : OpenSeeds := by
  intro st hd rw view voters fields S run ω s D X hs ho hh hr hb
  unfold table.Row.open_seed
  apply spec_bind (opens st hd rw view voters fields S run ω s D X hs ho hh hr hb)
  rintro o ⟨h1, h2⟩
  cases o with
  | none =>
    simp only [Rust.branch_none, bind_tc_ok, Rust.from_residual_eq, spec_ok]
    refine ⟨by simp, ?_⟩
    rw [Option.map_none] at h2 ⊢
    split_ifs at h2 ⊢
    · rw [← h2]; rfl
    · rfl
  | some y =>
    have len : 21 ≤ y.val.length := by
      rw [Option.map_some] at h2
      split_ifs at h2
      unfold openFields at h2
      split_ifs at h2
      have := (congrArg List.length (Option.some.inj h2)).trans (Model.padList_length _)
      rw [fvs_length] at this
      omega
    simp only [Rust.branch_some, bind_tc_ok]
    apply spec_bind (seeds st hd.run view _ S run ω s ho (by show 21 ≤ (alloc.vec.Vec.deref y).val.length; rwa [deref_val])
      (by rw [deref_val]; exact h1 y rfl))
    intro a ha
    simp only [spec_ok, Option.map_some]
    refine ⟨fun z hz => by cases hz; exact h1 y rfl, ?_⟩
    rw [Option.map_some] at h2
    split_ifs at h2 ⊢
    rw [← h2, Option.map_some, ha, deref_val]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    congr 1
    funext i
    have hi : i.val < y.val.length := lt_of_lt_of_le (show i.val < 21 from i.isLt) len
    rw [getElem!_pos y.val i.val hi, fvs, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]

end Refine.Seed.Proof
