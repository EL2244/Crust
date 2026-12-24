import Refine.PingoHelped.Proof.Store.Seeds
/-! # The set seeds of a signer -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open Refine.Mldsa (Took)
open Finset
namespace St
open Refine.Pingo.Sto
variable {Γ : Family}
theorem set_seeds_spec (hw : Words64) (hπ : Counts Γ.places) (s : key.Store) (y) (k : Keyed) (st : IsStore s y k) (h : OnRow s.group.val.d Γ.row)
    (set : Slice Usize) (S : Place Γ ↪ Party Γ) (j : Place Γ) (hs : nats set.val = List.ofFn (S · |>.val)) (hj : (S j).val = k.i) (me : Usize) (hm : me.val = j) :
    key.Store.set_seeds s set me ⦃ r => ∃ a, r = .Ok a ∧
      IsSeeds (f := Γ.row.f) Γ.places a j (fun U => word (Seeds.group S U)) (fun U => k.sigma (word (Seeds.group S U))) ⦄ := by
  obtain ⟨⟨rc, sid, -, kid⟩, -, ⟨hh, hb, hl⟩, -⟩ := st
  have bT := h.bounds.T; have fT := h.bounds.sizes.corrupt; have := j.2; have big := hw.max
  have eT := h.1.T; have ef := h.1.f
  obtain ⟨ls, at'⟩ := at_set set hs
  have sid' : bytes s.group.val.sid.val = k.sid := rc.names.1.trans sid.symm
  let G (U : Sets Γ.row.T Γ.row.f) := word (Seeds.group S U)
  unfold key.Store.set_seeds
  simp only [bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
  step with Refine.Pingo.Sd.sets_spec s.group.val.d.row.t s.group.val.d.row.f me (by omega) (by omega) as ⟨sets, h1⟩
  rw [eT, ef] at h1
  obtain ⟨l, hl'⟩ := Refine.Pingo.Sd.exists_sets (T := Γ.row.T) (f := Γ.row.f) (by omega) (nats sets.val) fun u hu => by
    rw [h1, List.mem_filter, List.mem_range] at hu; exact ⟨hu.1, (of_decide_eq_true hu.2).1⟩
  have pw : (nats sets.val).Pairwise (· < ·) := h1 ▸ List.pairwise_lt_range.filter _
  have nd : l.Nodup := List.Nodup.of_map _ (hl' ▸ pw.imp ne_of_lt)
  have mem : ∀ U, U ∈ l ↔ j ∉ U.1 := fun U => by
    rw [← Refine.Pingo.Sd.testBit_word, ← List.mem_map_of_injective (f := fun U : Sets Γ.row.T Γ.row.f => word U.1)
      fun _ _ e => Subtype.ext (Refine.Pingo.Sd.word_inj e), ← hl', h1]
    simp [Refine.Pingo.Sd.word_lt, Refine.Pingo.Sd.ones_word (show Γ.row.T ≤ 32 by omega), U.2, hm]
  have ll : sets.val.length = l.length := by simpa using congrArg List.length hl'
  have gs (a : ℕ) (ha : a < l.length) : (sets.val[a]!).val = word l[a].1 := by
    have := congrArg (·[a]?) hl'
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem (ll ▸ ha : a < sets.val.length), Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos sets.val a (ll ▸ ha), this]
  have p17 : 2 ^ Γ.row.T ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) bT.2.1
  have lc : l.length ≤ 2 ^ Γ.row.T := by rw [← ll, ← nats_length, h1]; exact (List.length_filter_le ..).trans (by simp)
  step as ⟨o, eo, _⟩
  have vo : o.val = 2 ^ Γ.row.T := by rw [eo, eT, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  have : 0 < 2 ^ Γ.row.T := by positivity
  step as ⟨all, ea, _⟩
  step as ⟨n, en, _⟩
  · have := System.Platform.le_numBits; omega
  have us : Usize.size = 2 ^ 64 := by rw [Usize.size, Usize.numBits, UScalarTy.numBits, hw]
  have vn : n.val = 2 ^ Γ.row.T := by rw [en, eT, Nat.shiftLeft_eq, one_mul]; exact Nat.mod_eq_of_lt (by omega)
  refine spec_bind (Refine.Pingo.Mem.zeros_spec core.clone.CloneU32 n 0#u32 rfl) ?_
  rintro _ ⟨ix, rfl, ei⟩
  simp only [Refine.Pingo.branch_ok, bind_tc_ok, Refine.Pingo.Mem.space_eq]
  have one : key.Store.set_seeds_loop0 ⟨0#usize, sets.len⟩ set s.group sets all ix (alloc.vec.Vec.with_capacity _ sets.len) ⦃ ix X => ix.val.length = 2 ^ Γ.row.T ∧
      X.val.length = l.length ∧ ∀ a (ha : a < l.length), (ix.val[word l[a].1ᶜ]!).val = a ∧ Rooted k X.val[a]! (G l[a]) [] ⦄ := by
    unfold key.Store.set_seeds_loop0
    refine index_loop _ (fun m (y : alloc.vec.Vec U32 × Xofs) => y.1.val.length = 2 ^ Γ.row.T ∧ y.2.val.length = m ∧
      ∀ a (ha : a < l.length), a < m → (y.1.val[word l[a].1ᶜ]!).val = a ∧ Rooted k y.2.val[a]! (G l[a]) []) _ _ _ _ (by simp) ⟨by simp [ei, vn], rfl, nofun⟩ ?_ ?_
    · rintro a it it' ⟨ix, X⟩ ha e ⟨q1, q2, q3⟩
      have ha' : a.val < l.length := ll ▸ ha
      dsimp only at q1 q2 q3
      simp only [key.Store.set_seeds_loop0.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index,
        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
      step with uget sets a ha as ⟨u, eu⟩
      have vu : u.val = word l[a.val].1 := eu ▸ gs _ ha'
      have vc : (UScalar.cast .Usize (all ^^^ u)).val = word l[a.val].1ᶜ := by
        rw [cast_small _ (all ^^^ u).hBounds (.inl rfl), UScalar.val_xor, ea, vo, vu, ← Refine.Pingo.Rp.word_compl l[a.val].1ᶜ, compl_compl]
      step with umut ix _ (by rw [vc, q1]; exact Refine.Pingo.Sd.word_lt _) as ⟨_, back, _, eb⟩
      step with uget sets a ha as ⟨u', eu'⟩
      step with Refine.Pingo.Sd.group_spec S (by omega) (by omega) set hs l[a.val] u' (eu' ▸ gs _ ha') as ⟨w, ew⟩
      step with Refine.Pingo.Rp.root_head s.group.val.sid w as ⟨y, hy⟩
      step as ⟨X', eX⟩
      refine ⟨_, rfl, by simpa [eb] using q1, by simp [eX, q2], fun b hb lt => ?_⟩
      dsimp only
      rw [eb, vc, bang_set _ _ _ _ (q1 ▸ Refine.Pingo.Sd.word_lt _), eX]
      by_cases c : b = a.val
      · subst c
        rw [if_pos rfl, cast_small _ (by omega) (.inr (.inr rfl)), getElem!_pos _ _ (by simp [q2]), List.getElem_append_right (by omega)]
        exact ⟨rfl, by simpa [Rooted, q2, sid', ew] using hy⟩
      · rw [if_neg fun q => c (nd.getElem_inj_iff.1 (Subtype.ext (compl_injective (Refine.Pingo.Sd.word_inj q)))), getElem!_pos (X.val ++ _) b (by simp; omega),
          List.getElem_append_left (by omega), ← getElem!_pos X.val b (by omega)]
        exact q3 b hb (by omega)
    · rintro it it' ⟨ix, X⟩ e ⟨q1, q2, q3⟩
      simp only [key.Store.set_seeds_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q1, q2.trans ll, fun a ha => q3 a ha (by simpa [ll] using ha)⟩
  step with one as ⟨ix, X, li, lX, hX⟩
  step with mix_loop k S j h.bounds set hs hj me hm l nd mem _ _ eT ef s.held s.seeds hh hb hl ix li (fun a ha => (hX a ha).1) X lX
    (fun a ha => (hX a ha).2) as ⟨X, lX, hX⟩
  have four : key.Store.set_seeds_loop2 ⟨0#usize, sets.len⟩ set s.group sets X (alloc.vec.Vec.with_capacity _ X.len) ⦃ v =>
      v.val.map (bytes ·.val) = l.map fun U => k.sigma (G U) ⦄ := by
    unfold key.Store.set_seeds_loop2
    refine index_loop _ (fun m (v : alloc.vec.Vec (Std.Array U8 32#usize)) => v.val.map (bytes ·.val) = (l.take m).map fun U => k.sigma (G U)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro a it it' v ha e q
      have ha' : a.val < l.length := ll ▸ ha
      have lv : v.val.length = a.val := by simpa [ha'.le] using congrArg List.length q
      simp only [key.Store.set_seeds_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step with uget X a (by omega) as ⟨x, ex⟩
      obtain ⟨c1, c2⟩ := root_of k (G l[a.val]) (by
        rw [← hj, Refine.Pingo.Sd.testBit_word]; exact mem_map_of_mem _ (mem_compl.2 ((mem _).1 (List.getElem_mem ha')))) x (ex ▸ hX _ ha')
      rw [c1, bind_tc_ok]
      step with c2 as ⟨rt, ert⟩
      step with uget sets a ha as ⟨u, eu⟩
      step with Refine.Pingo.Sd.group_spec S (by omega) (by omega) set hs l[a.val] u (eu ▸ gs _ ha') as ⟨w, ew⟩
      step with seed_of_spec s.group.val.kid w rt as ⟨r, hr⟩
      step as ⟨v', ev⟩
      exact ⟨_, rfl, by rw [ev, List.take_succ_eq_append_getElem ha', List.map_append, List.map_append, q, List.map_singleton, hr, ew, ert, ← kid]; rfl⟩
    · intro it it' v e q
      simp only [key.Store.set_seeds_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at q⟩
  step with four as ⟨v, hv⟩
  step with Sd.new_spec hw hπ S set _ me v (by omega) hs ef as ⟨o, o1, o2⟩
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 (o1 (sizes_of_row h.2) (by omega) (by
    rw [show v.length = l.length by simpa using congrArg List.length hv, ← (Seeds.hiddenCount _ _ j).1, ← List.toFinset_card_of_nodup nd]
    exact congrArg _ (Finset.ext fun U => by simp [mem])))
  obtain ⟨a1, a2, a3, j', σ, b1, b2, b3, b4, b5, l', c1, c2, c3, c4, -, c6⟩ := o2 a rfl
  obtain rfl : j' = j := Fin.ext (by rw [← b3, a2, hm])
  obtain rfl : l' = l := by
    refine (List.map_injective_iff (f := fun U : Sets Γ.row.T Γ.row.f => word U.1)).2 (fun _ _ e => Subtype.ext (Refine.Pingo.Sd.word_inj e)) ?_
    refine List.Perm.eq_of_pairwise' (r := (· < ·)) (c3 ▸ a3) (hl' ▸ pw) (((List.perm_ext_iff_of_nodup c1 nd).2 fun U => (c2 U).trans (mem U).symm).map _)
  simp only [core.option.Option.ok_or]
  exact (spec_ok _).2 ⟨_, rfl, b1, b2, b3, b4, b5, l', c1, c2, c3, c4, a1 ▸ hv, c6⟩

end St

end Refine.PingoHelped
