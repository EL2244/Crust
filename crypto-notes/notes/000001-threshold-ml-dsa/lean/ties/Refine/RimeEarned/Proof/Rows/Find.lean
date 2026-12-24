import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Frame
/-! # The tables of rows -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Basics ControlFlow
open RimeCappedAny (Size)
namespace Tables
deriving instance DecidableEq for RimeCapped.Row
deriving instance DecidableEq for RimeCappedLevers.Row
deriving instance DecidableEq for Size
deriving instance DecidableEq for Row
/-- The counts up to the first zero, with the flag that says that none was zero. -/
def kept (l : List ℕ) : List ℕ × Bool := l.foldl (fun s e => (if s.2 then s.1 ++ [e] else s.1, s.2 && e != 0)) ([], true)
def Small (v : List ℕ) : Prop := v[0]! < 256 ∧ ∀ i ∈ [3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 29, 38, 39, 45], v[i]! < 2 ^ 32
instance (v : List ℕ) : Decidable (Small v) := by unfold Small; infer_instance
omit [rime_earned.Ext] in
theorem kept_le (l : List ℕ) : (kept l).1.length ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [kept]
  | append_singleton l e ih =>
    unfold kept at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    split_ifs <;> simp <;> omega
theorem levels_spec (all : Slice U64) (hl : all.length ≤ 28) : params.levels all ⦃ r => nats r.val = (kept (nats all.val)).1 ⦄ := by
  unfold params.levels params.levels_loop
  have := @usize_big
  have hl : all.val.length ≤ 28 := hl
  refine index_loop _ (fun k (s : alloc.vec.Vec U64 × Bool) => (nats s.1.val, s.2) = kept ((nats all.val).take k)) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' ⟨c, o⟩ hi e h
    have hi : i.val < all.val.length := by simpa using hi
    have hc : c.val.length ≤ 28 := by
      have := kept_le ((nats all.val).take i.val)
      rw [← h] at this; simp at this; omega
    have e1 : kept ((nats all.val).take (i.val + 1)) =
        (if o then nats c.val ++ [(all.val[i.val]!).val] else nats c.val, o && (all.val[i.val]!).val != 0) := by
      rw [take_succ_get _ _ (by simpa using hi), kept, List.foldl_append, ← kept, ← h]
      simp [nats, getElem!_pos, hi]
    simp only [params.levels_loop.body, e, bind_tc_ok, e1]
    cases o
    · simp
    · simp only [if_true, bind_assoc]
      refine spec_bind (slice_index all i hi) fun u hu => ?_
      step as ⟨c', hc'⟩
      refine spec_bind (slice_index all i hi) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [hc', hu, hw, nats, List.map_append, List.map_cons, List.map_nil, Bool.true_and, true_and]
      rw [Bool.eq_iff_iff]; simp [UScalar.eq_equiv]
  · rintro it it' ⟨c, o⟩ e h
    simp only [params.levels_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := congrArg Prod.fst h
    rwa [List.take_of_length_le (by simp)] at this
abbrev IsSize (y : params.Size) (s : Size) : Prop := y.k.val = s.k ∧ y.v.val = s.v ∧ ints y.w.val = s.w.map (↑)
/-- The entries of a line of sizes, as numbers, and the size that the line gives to row n. -/
def line (a : ℕ) : List ℕ := (ints (rows.SIZES.val[a]!).val).map Int.toNat
def sizeAt (n t a : ℕ) : List Size := if (line a)[0]! = n then [⟨(line a)[1]!, (line a)[2]!, part (line a) 3 (min (line a)[1]! t)⟩] else []
theorem lines : ∀ a < 9, ints (rows.SIZES.val[a]!).val = (line a).map (↑) ∧ (∀ p < 9, (line a)[p]! < 2 ^ 31) ∧ (line a)[1]! ≤ 6 := by
  unfold line rows.SIZES; decide +kernel
theorem sizes_spec (n : U8) (t : Usize) : rows.sizes n t ⦃ r => List.Forall₂ IsSize r.val ((List.range 9).flatMap (sizeAt n.val t.val)) ⦄ := by
  have big := @usize_big
  unfold rows.sizes rows.sizes_loop
  simp only [lift, bind_tc_ok]
  have len : rows.SIZES.to_slice.len.val = 9 := by simp
  refine index_loop _ (fun k (r : alloc.vec.Vec params.Size) => r.val.length ≤ k ∧
    List.Forall₂ IsSize r.val ((List.range k).flatMap (sizeAt n.val t.val))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' r ha e ⟨h1, h2⟩
    rw [len] at ha
    obtain ⟨hl, hb, k6⟩ := lines _ ha
    unfold rows.sizes_loop.body
    simp only [e, bind_tc_ok, lift]
    obtain ⟨y, ey, hy⟩ := spec_imp_exists (array_index rows.SIZES a ha)
    rw [← hy] at hl
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, sizeAt]
    generalize line a.val = l at *
    have ll : l.length = 9 := by simpa using (congrArg List.length hl).symm
    have g (p : ℕ) (hp : p < 9) : (y.val[p]!).val = (l[p]! : ℕ) := by
      have := congrArg (·[p]?) hl
      have la : p < y.val.length := by simpa using hp
      simp only [ints, List.getElem?_map, List.getElem?_eq_getElem la, List.getElem?_eq_getElem (ll ▸ hp), Option.map_some,
        Option.some.injEq] at this
      rw [getElem!_pos y.val p la, getElem!_pos l p (ll ▸ hp)]
      exact this
    refine spec_bind (array_index rows.SIZES a ha) fun y0 e0 => spec_bind (array_index rows.SIZES a ha) fun y1 e1 => ?_
    obtain rfl : y = y0 := hy.trans e0.symm
    obtain rfl : y = y1 := hy.trans e1.symm
    clear e0 e1
    refine spec_bind (array_index y 1#usize (by decide)) fun u hu => ?_
    have ek : (IScalar.hcast .Usize u).val = l[1]! := by
      rw [IScalar.hcast_val_eq, hu, show y.val[(1#usize).val]! = y.val[1]! from rfl, g 1 (by omega), Int.emod_eq_of_lt (by omega)]
      · rfl
      · generalize l[1]! = y at k6
        cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega
    generalize IScalar.hcast .Usize u = k at ek
    refine spec_bind (array_index y 0#usize (by decide)) fun i1 e1 => ?_
    have e1 : i1.val = (l[0]! : ℕ) := by rw [e1]; exact g 0 (by omega)
    step as ⟨i3, e3⟩
    have e3 : i3.val = (n.val : ℤ) := by rw [e3]; simp
    by_cases c : l[0]! = n.val
    · rw [if_pos (IScalar.eq_of_val_eq (by rw [e1, e3, c])), if_pos c]
      refine spec_bind (array_index y 2#usize (by decide)) fun w hw => ?_
      have ev : (IScalar.hcast .U64 w).val = l[2]! := by
        have := hb 2 (by omega)
        rw [IScalar.hcast_val_eq, hw, show y.val[(2#usize).val]! = y.val[2]! from rfl, g 2 (by omega), UScalarTy.U64_numBits_eq]; omega
      have tail (m : Usize) (hm : m.val = min l[1]! t.val) : (do
          let i6 ← 3#usize + m
          let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeUsizeSlice I64)) y ⟨3#usize, i6⟩
          let v ← alloc.slice.Slice.to_vec core.clone.CloneI64 s
          let out1 ← alloc.vec.Vec.push r ({ k := k, v := IScalar.hcast .U64 w, w := v } : params.Size)
          ok (cont (it', out1))) ⦃ (z : ControlFlow (_ × alloc.vec.Vec params.Size) (alloc.vec.Vec params.Size)) => ∃ s', z = cont (it', s') ∧
            s'.val.length ≤ a.val + 1 ∧ List.Forall₂ IsSize s'.val ((List.range a.val).flatMap (sizeAt n.val t.val) ++
              [⟨l[1]!, l[2]!, part l 3 (min l[1]! t.val)⟩]) ⦄ := by
        step as ⟨i7, h7⟩
        step as ⟨s, hs⟩
        step as ⟨v, hv⟩
        step as ⟨o, ho⟩
        refine ⟨_, rfl, by simp [ho]; omega, ?_⟩
        rw [ho]
        refine List.rel_append h2 (.cons ⟨ek, ev, ?_⟩ .nil)
        show ints v.slice.val = List.map Nat.cast (part l _ _)
        rw [← hv, hs, h7, hm, part, List.map_take, List.map_drop, ← hl]
        simp [ints, List.slice, List.map_take, List.map_drop]
      split
      · next d => exact tail k (by have d : k.val < t.val := d; omega)
      · next d => exact tail t (by have d : ¬ k.val < t.val := d; omega)
    · rw [if_neg fun z => c (by have := congrArg IScalar.val z; omega), if_neg c]
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simpa using h2⟩
  · rintro it it' r e ⟨-, h⟩
    unfold rows.sizes_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, len ▸ h⟩
theorem index_eq (v : Array U64 49#usize) (i : Usize) (h : i.val < 49) : v.index_usize i = ok v.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (array_index v i h); exact e
theorem rows_table : ∀ i < 9, let v := nats (rows.ROWS.val[i]!).val
    Small v ∧ (rows.map (·.number))[i]? = some v[0]! ∧ Row.find v[0]! =
      some (row v (kept (nats (rows.COUNTS.val[i]!).val)).1 ((List.range 9).flatMap (sizeAt v[0]! v[3]!))) := by
  unfold sizeAt line rows.ROWS rows.COUNTS rows.SIZES; decide +kernel
theorem kind_of_spec (u : U64) : params.kind_of u ⦃ k => (match u.val with | 1 => .fixed | 2 => .pieces | _ => .groups) = kind k ⦄ := by
  unfold params.kind_of
  split
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 rfl
  · next c d =>
    refine (spec_ok _).2 ?_
    split
    · next e => exact absurd (UScalar.eq_of_val_eq e) c
    · next e => exact absurd (UScalar.eq_of_val_eq e) d
    · rfl
theorem build_spec (v : Array U64 49#usize) (a : Slice U64) (z : alloc.vec.Vec params.Size) {c : List ℕ} {s} (hv : Small (nats v.val))
    (ha : (kept (nats a.val)).1 = c ∧ a.length ≤ 28) (hz : List.Forall₂ IsSize z.val s) (hm : row (nats v.val) c s ∈ rows) :
    params.build v a z ⦃ (IsRow · (row (nats v.val) c s)) ⦄ := by
  unfold params.build
  simp (disch := decide) only [index_eq, lift, bind_tc_ok]
  refine spec_bind (kind_of_spec _) fun k hk => ?_
  refine spec_bind (Pₘ := fun s => (if (v.val[2]!).val = 65 then ml65 else ml87) = Mldsa.par s) ?_ fun f hf => ?_
  · split
    · next e => exact (spec_ok _).2 (if_pos (congrArg UScalar.val e))
    · next e => exact (spec_ok _).2 (if_neg fun z => e (UScalar.eq_of_val_eq z))
  refine spec_bind (levels_spec _ ha.2) fun w hc => ?_
  rw [ha.1] at hc
  obtain ⟨h0, h⟩ := hv
  simp only [List.forall_mem_cons, nats_get, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h h0
  obtain ⟨h3, h4, h5, h10, h11, h12, h13, h14, h15, h16, h17, h21, h22, h23, h24, h25, h26, h27, h28, h29, h38, h39, h45⟩ := h
  refine (spec_ok _).2 ⟨hm, ?_, hz⟩
  simp only [row, nats_get, hc, RimeCapped.Row.mk.injEq, RimeCappedLevers.Row.mk.injEq, Row.mk.injEq, true_and, and_true]
  exact ⟨⟨⟨(cast_val .U8 _ h0).symm, (cast_size _ h3).symm, rfl, rfl, rfl, (cast_val .U32 _ h11).symm, (cast_val .U32 _ h12).symm, (cast_val .U32 _ h13).symm, (cast_size _ h14).symm, (cast_size _ h16).symm, (cast_size _ h17).symm, rfl, rfl, (cast_val .U32 _ h21).symm, (cast_val .U32 _ h22).symm, (cast_val .U32 _ h23).symm, (cast_size _ h29).symm, rfl, rfl, (cast_val .U32 _ h38).symm, (cast_val .U32 _ h39).symm, rfl, rfl, rfl, rfl, rfl, rfl, (cast_val .U32 _ h45).symm, rfl, rfl, rfl⟩,
    (cast_size _ h4).symm, rfl, (cast_val .U32 _ h10).symm, (cast_size _ h15).symm, rfl, (cast_size _ h24).symm, (cast_size _ h25).symm⟩,
    hk, hf, (cast_size _ h5).symm, (cast_size _ h26).symm, (cast_val .U32 _ h27).symm, (cast_val .U32 _ h28).symm, rfl, rfl, rfl, rfl, rfl⟩
end Tables
open Tables in
theorem find_spec (n : U8) : params.Row.find n ⦃ (Option.Rel IsRow · (Row.find n.val)) ⦄ := by
  unfold params.Row.find rows.find rows.listed rows.listed_loop
  have len : rows.ROWS.to_slice.len.val = 9 := by simp
  simp only [lift, bind_tc_ok]
  refine index_loop _ (fun k (r : Option params.Row) => Option.Rel IsRow r
    (if n.val ∈ (rows.map (·.number)).take k then Row.find n.val else none)) _ _ _ _ (by simp) (by rw [if_neg (by simp)]; exact .none) ?_ ?_
  · intro i it it' r hi e hr
    rw [len] at hi
    obtain ⟨hv, e0, e1⟩ := rows_table i.val hi
    obtain ⟨v, ev, hv'⟩ := spec_imp_exists (array_index rows.ROWS i hi)
    rw [← hv'] at hv e0 e1
    unfold rows.listed_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index rows.ROWS i hi) fun v0 e => ?_
    obtain rfl : v = v0 := hv'.trans e.symm
    simp (disch := decide) only [ev, index_eq, bind_tc_ok]
    rw [List.take_add_one, e0, Option.toList_some]
    by_cases c : v.val[(0#usize).val]! = core.convert.num.FromU64U8.from n
    · rw [if_pos c]
      have c : (nats v.val)[0]! = n.val := by rw [nats_get]; simpa using congrArg UScalar.val c
      rw [c] at e1 ⊢
      refine spec_bind (array_index rows.COUNTS i hi) fun a ea => spec_bind (sizes_spec _ _) fun z hz => ?_
      rw [show (UScalar.cast .Usize v.val[(3#usize).val]!).val = (nats v.val)[3]! from by
        rw [nats_get]; exact cast_size _ (by rw [← nats_get]; exact hv.2 3 (by simp))] at hz
      refine spec_bind (build_spec v _ z hv ⟨by rw [to_slice_val, ea], by simp⟩ hz (List.mem_of_find?_eq_some e1)) fun w hw =>
        (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [if_pos (by simp), e1]; exact .some hw
    · rw [if_neg c]
      have c : n.val ≠ (nats v.val)[0]! := fun q => c (UScalar.eq_of_val_eq (by rw [nats_get] at q; simpa using q.symm))
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [if_congr (show n.val ∈ _ ++ [_] ↔ n.val ∈ (rows.map (·.number)).take i.val by rw [List.mem_append, List.mem_singleton, or_iff_left c])
        rfl rfl]
  · intro it it' r e hr
    unfold rows.listed_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [len, List.take_of_length_le (by rw [List.length_map]; rfl)] at hr
    split_ifs at hr with c
    · exact hr
    · rwa [Row.find, List.find?_eq_none.2 fun ρ hρ q => c (List.mem_map.2 ⟨ρ, hρ, of_decide_eq_true q⟩)]
end Refine.RimeEarned
