import Refine.Nunatak.Proof.Party.Parts
import Refine.Nunatak.Proof.Party.Plan
import Refine.Nunatak.Proof.Tags
/-! # The loops that keep a finished batch -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

theorem chunk (L : List Bytes) (R : Bytes) (c k : ℕ) (h : ∀ y ∈ L, y.length = c) (hk : k < L.length) :
    L.flatten ++ R = (L.take k).flatten ++ (L[k] ++ ((L.drop (k + 1)).flatten ++ R)) ∧ (L.take k).flatten.length = c * k := by
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hk]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  · rw [List.length_flatten, List.map_congr_left (g := fun _ => c) fun y hy => h y (List.mem_of_mem_take hy)]
    simp [hk.le, mul_comm]
theorem decode_at (x : Slice U8) (a : Usize) (P R : Bytes) (τ : Tag) (e : bytes x.val = P ++ (tagBytes τ ++ R))
    (ha : P.length = a.val) : nunatak.tags.decode x a ⦃ r => ∃ t, r = some t ∧ IsTag t τ ⦄ := by
  have l : a.val + 27 ≤ x.val.length := by have := congrArg List.length e; simp at this; omega
  refine WP.spec_mono (decode_spec x a l) fun r hr => ?_
  rw [e, tagBytes, residuesAt_pack P R τ _ ha (by norm_num [q]) (by norm_num)] at hr
  cases r with
  | none => exact hr.elim
  | some t => exact ⟨t, rfl, hr⟩
abbrev Dealt := nunatak.party.AttemptTags
instance : Inhabited Dealt := ⟨⟨default, default, default⟩⟩
/-- The tags of an attempt as the party keeps them. -/
def IsDealt (d : Dealt) (τ : Tag × Tag × GF) : Prop :=
  IsTag d.nonce τ.1 ∧ IsTag d.commit τ.2.1 ∧ fieldAt (bytes d.eta.val) 0 = τ.2.2
theorem attempt_tags_spec (x : Slice U8) (a : Usize) (out : alloc.vec.Vec Dealt) (P R : Bytes) (τ : Tag × Tag × GF)
    (e : bytes x.val = P ++ (fieldBytes τ.2.2 ++ tagBytes τ.1 ++ tagBytes τ.2.1 ++ R)) (ha : P.length = a.val)
    (ho : out.val.length < 2 ^ 30) : nunatak.party.attempt_tags x a out ⦃ r a' out' => r = .Ok () ∧ a'.val = a.val + 86 ∧
      ∃ d, out'.val = out.val ++ [d] ∧ IsDealt d τ ⦄ := by
  have := usize_room
  have := field_bytes_val
  have := x.property
  have l : a.val + 86 ≤ x.val.length := by have := congrArg List.length e; simp at this; omega
  unfold nunatak.party.attempt_tags
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have e2 : i2.val = 86 := by omega
  step as ⟨r, a1, hr⟩
  rw [e2, if_pos l] at hr
  obtain ⟨⟨s, rfl, hs⟩, h1⟩ := hr
  have bs : bytes s.val = fieldBytes τ.2.2 ++ tagBytes τ.1 ++ tagBytes τ.2.1 := by
    rw [hs, bytes_take, bytes_drop, e, ← ha, List.drop_left, List.take_left' (by simp)]
  have ls : s.val.length = 86 := by simpa using congrArg List.length bs
  simp only [res_branch_ok, bind_tc_ok]
  step as ⟨s0, back, e0, eb⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  try (case h => simp [e0, hs1, List.slice]; omega)
  step with decode_at s nunatak.tags.FIELD_BYTES (fieldBytes τ.2.2) (tagBytes τ.2.1) τ.1 (by simp [bs]) (by simp; omega)
    as ⟨o, u, ho', hu⟩
  subst ho'
  simp only [core.option.Option.ok_or, res_branch_ok, bind_tc_ok]
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step with decode_at s i4 (fieldBytes τ.2.2 ++ tagBytes τ.1) [] τ.2.1 (by simp [bs]) (by simp; omega) as ⟨o, v, ho', hv⟩
  subst ho'
  simp only [res_branch_ok, bind_tc_ok]
  step as ⟨w, hw⟩
  refine ⟨h1, _, hw, hu, hv, ?_⟩
  have t1 : s1.val = s.val.take 32 := by simp [hs1, List.slice, field_bytes_val]
  have : (back s2).val = s.val.take 32 := by rw [eb, hs2, ← t1]; simp [t1, ls]
  simp only [this, bytes_take, bs, List.append_assoc]
  rw [List.take_left' (by simp)]
  simpa using fieldAt_bytes [] [] τ.2.2 0 rfl

theorem keep_loop0_spec (b : alloc.vec.Vec U8) (U : Fin 256 → Tag) (R : Bytes)
    (e : bytes b.val = (List.ofFn fun k => tagBytes (U k)).flatten ++ R) (v₀ : alloc.vec.Vec RustTag) (h₀ : v₀.val = []) :
    nunatak.party.Party.keep_loop0 ⟨0#usize, nunatak.tags.KEY_TAGS⟩ b true .Malformed v₀ ⦃ o why v =>
      o = true ∧ why = .Malformed ∧ IsTags v.val U ⦄ := by
  have := usize_room
  unfold nunatak.party.Party.keep_loop0
  refine index_loop (fun y : Span × Bool × Abort × alloc.vec.Vec RustTag =>
      nunatak.party.Party.keep_loop0.body b y.1 y.2.1 y.2.2.1 y.2.2.2)
    (fun i y => y.1 = true ∧ y.2.1 = .Malformed ∧ y.2.2.val.length = i ∧ ∀ k : Fin 256, k.val < i → IsTag y.2.2.val[k.val]! (U k))
    _ _ _ _ (by simp) (by simp [h₀]) ?_ ?_
  · rintro i it it' ⟨o, why, v⟩ hi en ⟨rfl, rfl, p1, p2⟩
    rw [key_tags_val] at hi
    simp only [nunatak.party.Party.keep_loop0.body, en, bind_tc_ok, if_true, nunatak.party.decode_into] at p1 p2 ⊢
    step as ⟨t, ht⟩
    step as ⟨a, ha⟩
    obtain ⟨c1, c2⟩ := chunk (List.ofFn fun k => tagBytes (U k)) R 27 i.val
      (fun y hy => by obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy; exact length_tagBytes _) (by rw [List.length_ofFn]; exact hi)
    rw [List.getElem_ofFn] at c1
    step with decode_at b.deref a _ _ (U ⟨i.val, hi⟩) (((congrArg bytes (deref_val b)).trans e).trans c1)
      (by rw [c2, ha, ht, mul_comm]) as ⟨o, u, ho, hu⟩
    subst ho
    simp only [core.option.Option.ok_or, res_branch_ok, bind_tc_ok]
    step as ⟨w, hw⟩
    refine ⟨_, rfl, rfl, rfl, by simp [hw, p1], fun k hk => ?_⟩
    simp only [hw]
    by_cases c : k.val < i.val
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      exact p2 k c
    · obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext (by simp; omega)
      simpa [← p1] using hu
  · rintro it it' ⟨o, why, v⟩ en ⟨a, b', p1, p2⟩
    simp only [nunatak.party.Party.keep_loop0.body, en, bind_tc_ok]
    rw [key_tags_val] at p1 p2
    exact (WP.spec_ok _).2 ⟨_, rfl, a, b', p1, fun k => p2 k k.isLt⟩
theorem keep_loop1_spec (x : nunatak.party.Party) (f : Usize) (hf : f.val ≤ 64) (hn : x.nonces.val.length ≤ 2 ^ 26) :
    nunatak.party.Party.keep_loop1 ⟨0#usize, f⟩ x (alloc.vec.Vec.new _) ⦃ x' v =>
      x' = x ∧ v.val.map (·.val) = (List.range f.val).map (x.nonces.val.length + ·) ⦄ := by
  have := usize_room
  unfold nunatak.party.Party.keep_loop1
  refine index_loop (fun y : Span × alloc.vec.Vec Usize => nunatak.party.Party.keep_loop1.body x y.1 y.2)
    (fun i v => v.val.map (·.val) = (List.range i).map (x.nonces.val.length + ·)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi en hv
    have : v.val.length = i.val := by simpa using congrArg List.length hv
    simp only [nunatak.party.Party.keep_loop1.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by simp [hw, hv, List.range_succ, ha]⟩
  · intro it it' v en hv
    simp only [nunatak.party.Party.keep_loop1.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl, hv⟩
theorem keep_loop2_spec (x : nunatak.party.Party) (n : Note) (hm : Marked x n) (roles : nunatak.Roles)
    (old : alloc.vec.Vec nunatak.engine.OldNonce) (pl : alloc.vec.Vec Usize) (ho : old.val.length ≤ 64)
    (hp : pl.val.length ≤ 64) : nunatak.party.Party.keep_loop2 ⟨0#usize, old.len⟩ x roles old true .Malformed pl ⦃ o why v =>
      match (old.val.map oldName).mapM (findNonce n roles) with
      | .ok l => o = true ∧ why = .Malformed ∧ v.val.map (·.val) = pl.val.map (·.val) ++ l
      | .error e => o = false ∧ why = e ⦄ := by
  have := usize_room
  unfold nunatak.party.Party.keep_loop2
  refine index_loop (fun y : Span × Bool × Abort × alloc.vec.Vec Usize =>
      nunatak.party.Party.keep_loop2.body x roles old y.1 y.2.1 y.2.2.1 y.2.2.2)
    (fun i y => y.2.2.val.length ≤ 64 + i ∧ match ((old.val.take i).map oldName).mapM (findNonce n roles) with
      | .ok l => y.1 = true ∧ y.2.1 = .Malformed ∧ y.2.2.val.map (·.val) = pl.val.map (·.val) ++ l
      | .error e => y.1 = false ∧ y.2.1 = e) _ _ _ _ (by simp) ⟨by simpa using hp, by simp [pure, Except.pure]⟩ ?_ ?_
  · rintro i it it' ⟨o, why, v⟩ hi en ⟨p1, p2⟩
    have hi : i.val < old.val.length := by simpa using hi
    simp only [nunatak.party.Party.keep_loop2.body, en, bind_tc_ok, nunatak.party.Party.place_of] at p1 p2 ⊢
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.mapM_append]
    rcases g : ((old.val.take i.val).map oldName).mapM (findNonce n roles) with e | l <;> simp only [g] at p2
    · obtain ⟨rfl, rfl⟩ := p2
      exact (WP.spec_ok _).2 ⟨_, rfl, by simp only; omega, rfl, rfl⟩
    obtain ⟨rfl, rfl, p2⟩ := p2
    simp only [if_true]
    step as ⟨o', hon⟩
    step with find_nonce_note x o' roles n hm as ⟨r, hr⟩
    simp only [List.map_singleton, List.mapM_cons, List.mapM_nil, ← hon]
    rcases g' : findNonce n roles (oldName o') with e | k <;> simp only [g'] at hr
    · subst hr
      simp only [res_branch_err, res_back, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨_, rfl, by simp only; omega, rfl, rfl⟩
    obtain ⟨u, rfl, rfl⟩ := hr
    simp only [res_branch_ok, bind_tc_ok]
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by simp [hw]; omega, rfl, rfl, by simp [hw, p2]⟩
  · rintro it it' ⟨o, why, v⟩ en ⟨_, p2⟩
    simp only [nunatak.party.Party.keep_loop2.body, en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp)] at p2
theorem keep_loop3_skip (b : alloc.vec.Vec U8) (k a : Usize) (why : Abort) (v : alloc.vec.Vec Dealt) :
    nunatak.party.Party.keep_loop3 ⟨0#usize, k⟩ b false why a v ⦃ r => r = (false, why, a, v) ⦄ := by
  unfold nunatak.party.Party.keep_loop3
  refine index_loop (fun y : Span × Bool × Abort × Usize × alloc.vec.Vec Dealt =>
      nunatak.party.Party.keep_loop3.body b y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (fun _ y => y = (false, why, a, v)) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro i it it' _ hi en rfl
    simp [nunatak.party.Party.keep_loop3.body, en]
  · rintro it it' _ en rfl
    simp [nunatak.party.Party.keep_loop3.body, en]
theorem keep_loop3_spec (b : alloc.vec.Vec U8) (k a : Usize) (why : Abort) (P : Bytes) (τs : List (Tag × Tag × GF))
    (e : bytes b.val = P ++ (τs.map fun τ => fieldBytes τ.2.2 ++ tagBytes τ.1 ++ tagBytes τ.2.1).flatten)
    (ha : P.length = a.val) (hk : k.val = τs.length) (h64 : k.val ≤ 64) (v₀ : alloc.vec.Vec Dealt) (h₀ : v₀.val = []) :
    nunatak.party.Party.keep_loop3 ⟨0#usize, k⟩ b true why a v₀ ⦃ o _ a' v =>
      o = true ∧ a'.val = b.val.length ∧ List.Forall₂ IsDealt v.val τs ⦄ := by
  unfold nunatak.party.Party.keep_loop3
  have lb : b.val.length = a.val + 86 * k.val := by
    have := congrArg List.length e
    rw [bytes_length, List.length_append, ha, List.length_flatten, List.map_map,
      List.map_congr_left (g := fun _ => 86) fun τ _ => by simp] at this
    simp [this, hk, mul_comm]
  refine index_loop (fun y : Span × Bool × Abort × Usize × alloc.vec.Vec Dealt =>
      nunatak.party.Party.keep_loop3.body b y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (fun i y => y.1 = true ∧ y.2.2.1.val = a.val + 86 * i ∧ List.Forall₂ IsDealt y.2.2.2.val (τs.take i))
    _ _ _ _ (by simp) (by simp [h₀]) ?_ ?_
  · rintro i it it' ⟨o, w, a', v⟩ hi en ⟨rfl, p1, p2⟩
    have lv := p2.length_eq
    simp only [nunatak.party.Party.keep_loop3.body, en, bind_tc_ok, if_true] at p1 p2 lv ⊢
    obtain ⟨c1, c2⟩ := chunk (τs.map fun τ => fieldBytes τ.2.2 ++ tagBytes τ.1 ++ tagBytes τ.2.1) [] 86 i.val
      (fun y hy => by obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hy; simp) (by simp; omega)
    rw [List.append_nil, List.getElem_map] at c1
    step with attempt_tags_spec b.deref a' v (P ++ _) _ τs[i.val] (((congrArg bytes (deref_val b)).trans e).trans
      ((congrArg (P ++ ·) c1).trans (List.append_assoc _ _ _).symm))
      (by rw [List.length_append, c2, ha, p1]) (by simp at lv; omega) as ⟨r, a2, w, h1, h2, d, h3, h4⟩
    subst h1
    refine (WP.spec_ok _).2 ⟨_, rfl, rfl, by simp only; omega, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega)]
    simp only [h3]
    exact List.rel_append p2 (.cons h4 .nil)
  · rintro it it' ⟨o, w, a', v⟩ en ⟨p0, p1, p2⟩
    simp only [nunatak.party.Party.keep_loop3.body, en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, p0, by simp only at p1 ⊢; omega, ?_⟩
    rwa [List.take_of_length_le (by omega)] at p2
/-- The number j as a word of 32 bits. -/
def w32 (j : ℕ) : U32 := ⟨BitVec.ofNat 32 j⟩
theorem w32_val {j : ℕ} (h : j ≤ 64) : (w32 j).val = j := by
  show (BitVec.ofNat 32 j).toNat = j
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
theorem cast_w32 (j : Usize) (h : j.val ≤ 64) : UScalar.cast .U32 j = w32 j.val := by
  rw [UScalar.eq_equiv, w32_val h, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
theorem keep_loop4_spec (x : nunatak.party.Party) (f : Usize) (sid : Std.Array U8 64#usize) (roles : nunatak.Roles)
    (g : alloc.vec.Vec (alloc.vec.Vec U8)) (hf : f.val ≤ 64) (hg : g.val.length = f.val) (hn : x.nonces.val.length ≤ 2 ^ 26) :
    nunatak.party.Party.keep_loop4 ⟨0#usize, f⟩ x sid roles g ⦃ x' => x'.nonces.val = x.nonces.val ++
      (List.range f.val).map (fun j => ⟨⟨sid, w32 j⟩, roles, g.val[j]!, false, false⟩) ∧ { x' with nonces := x.nonces } = x ⦄ := by
  have := usize_room
  unfold nunatak.party.Party.keep_loop4
  refine index_loop (fun y : Span × nunatak.party.Party => nunatak.party.Party.keep_loop4.body sid roles g y.1 y.2)
    (fun i y => y.nonces.val = x.nonces.val ++ (List.range i).map (fun j => ⟨⟨sid, w32 j⟩, roles, g.val[j]!, false, false⟩) ∧
      { y with nonces := x.nonces } = x) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' y hi en ⟨p1, p2⟩
    have : y.nonces.val.length = x.nonces.val.length + i.val := by simp [p1]
    simp only [nunatak.party.Party.keep_loop4.body, en, bind_tc_ok, Std.lift, vec_clone]
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    rw [cast_w32 i (by omega)] at hw
    exact ⟨_, rfl, by simp [hw, p1, List.range_succ, hv, show i.val < g.val.length by omega], p2⟩
  · intro it it' y en h
    simp only [nunatak.party.Party.keep_loop4.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
theorem keep_loop5_spec (v : alloc.vec.Vec nunatak.party.AttemptMark) (uses : alloc.vec.Vec Usize)
    (w : alloc.vec.Vec (alloc.vec.Vec U8)) (pl : alloc.vec.Vec Usize) (ds : alloc.vec.Vec Dealt) (b : Usize)
    (h64 : uses.val.length ≤ 64) (hw : w.val.length = uses.val.length) (hd : ds.val.length = uses.val.length)
    (hp : ∀ a ∈ uses.val, a.val < pl.val.length) (hv : v.val.length ≤ 2 ^ 26) :
    nunatak.party.Party.keep_loop5 ⟨0#usize, uses.len⟩ v uses w pl ds b ⦃ v' => v'.val = v.val ++
      (List.range uses.val.length).map fun t => ⟨b, w32 t, pl.val[(uses.val[t]!).val]!, w.val[t]!, ds.val[t]!, false,
        Array.repeat 3#usize 0#u8⟩ ⦄ := by
  have := usize_room
  unfold nunatak.party.Party.keep_loop5
  refine index_loop (fun y : Span × alloc.vec.Vec nunatak.party.AttemptMark =>
      nunatak.party.Party.keep_loop5.body uses w pl ds b y.1 y.2)
    (fun i y => y.val = v.val ++ (List.range i).map fun t => ⟨b, w32 t, pl.val[(uses.val[t]!).val]!, w.val[t]!,
      ds.val[t]!, false, Array.repeat 3#usize 0#u8⟩) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' y hi en p1
    have hi : i.val < uses.val.length := by simpa using hi
    have : y.val.length = v.val.length + i.val := by simp [p1]
    simp only [nunatak.party.Party.keep_loop5.body, en, bind_tc_ok, Std.lift, vec_clone,
      alloc.vec.Vec.index_slice_index]
    step with vec_read uses i hi as ⟨a, ha⟩
    have hpa := hp a (by rw [ha, getElem!_pos uses.val _ hi]; exact List.getElem_mem _)
    step with vec_read pl a hpa as ⟨k, hk⟩
    step with vec_read w i (by omega) as ⟨m, hm⟩
    obtain ⟨d, ed, hd'⟩ := WP.spec_imp_exists (vec_read ds i (by omega))
    simp only [ed, bind_tc_ok]
    step as ⟨z, hz⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz, cast_w32 i (by omega), p1, List.range_succ, List.map_append, List.append_assoc, List.map_singleton, ← hd', ← ha, ← hk, ← hm]
  · intro it it' y en h
    simp only [nunatak.party.Party.keep_loop5.body, en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using h⟩

end Refine.Nunatak
