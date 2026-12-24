import Aggregate.Outer.Proof.Scheme.Top
import Refine.Aggregate.Proof.Check.ModOpen
import Refine.Aggregate.Proof.Check.ModScreened
import Refine.Aggregate.Proof.ListsBall
import Refine.Aggregate.Proof.ListsParts
import Refine.Registry.Proof.Absent
open Aggregate.Iop.Fidelity Aggregate.Iop.Mod.Fidelity Aggregate.Iop.Mod.Indices Refine.Aggregate.Address Refine.Aggregate.Lists aggregate_verify.header aggregate_verify.key_list

namespace Refine.Aggregate
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod Refine.Aggregate Refine.Aggregate.Check Refine.Aggregate.Check.Mod
open Aggregate.Iop.KeyLists (Lst Salt tr)
open Aggregate.Iop.Fidelity (limbs)
open Aggregate.Iop.Mod.Indices (classOf)
open Refine.Registry (words Whole Expands)
open _root_.Aggregate

namespace Lists

theorem sizes {n : ℕ} (hn : n ≤ 16128) (lc ln : U8) (h : lc.val = (classOf n).lc ∧ ln.val = (classOf n).ln) :
    ∃ x ∈ End.classes, ∃ p, (End.classes.find? fun x => x.c.n = (classOf n).ln) = some x ∧
      par ln = ok (some p) ∧ p.val.map (·.val) = x.c.par ∧ 1 ≤ (classOf n).H ∧ (classOf n).H ≤ 2 ^ x.pins.n ∧
      n ≤ (classOf n).H * 2 ^ ((classOf n).lc - (classOf n).ln) ∧
      keys_a_shard .Module lc ln ⦃ r => r.val = (classOf n).H ⦄ ∧
      lc - ln ⦃ d => d.val = (classOf n).lc - (classOf n).ln ∧ (d.val = 0 ∨ d.val = 2) ⦄ := by
  have k := list_class lc ln h
  rcases class_cases n with ⟨a, e, eH⟩ | ⟨_, a, e, eH⟩ | ⟨_, e, eH⟩ <;> rw [eH, e] <;> rw [e] at h <;>
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at h
  all_goals
    refine ⟨_, ?_, _, rfl,
      by simp only [par, core.convert.IntoFrom.into, bind_tc_ok]; rfl, by decide, by norm_num, by decide,
      by dsimp only; omega, ?_, by step; omega⟩
    · simp [End.classes]
    unfold keys_a_shard
    simp only [wide_module, spare_module, bind_tc_ok, if_true]
    step*
  all_goals simp_all [U32.size, U32.numBits]

variable [X : aggregate_verify.Ext] {F : Fixed Nw}

theorem holds (hF : Commits F) (T) (L : Lst) (t : ℕ) : Refine.Registry.Holds T
    (((Built.keys L).drop ((classOf L.length).H * t)).take (classOf L.length).H)
    (End.shard F (Built.keys L) (Built.mats T L) t) := by
  have lk : (Built.keys L).length = L.length := by simp [Built.keys]
  have len : (((Built.keys L).drop ((classOf L.length).H * t)).take (classOf L.length).H).length =
      (classOf L.length).keysIn L.length t := by simp [Class.keysIn, lk]
  have get : ∀ i < (classOf L.length).keysIn L.length t, (classOf L.length).H * t + i < L.length ∧
      (((Built.keys L).drop ((classOf L.length).H * t)).take (classOf L.length).H).getD i [] =
        (Built.keys L).getD ((classOf L.length).H * t + i) [] := fun i hi => by
    rw [Class.keysIn] at hi
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  refine ⟨?_, fun i hi => ?_, hF.absent, fun i => ?_⟩ <;>
    simp only [End.shard, Class.reg, lk, len, Class.index]
  · rw [len] at hi
    obtain ⟨g1, g2⟩ := get i hi
    replace g1 := g1.trans_eq lk.symm
    rw [if_pos hi, g2, List.getD_eq_getElem _ _ g1, List.getD_eq_getElem _ _ g1]
  · split
    · rename_i hi
      obtain ⟨g1, g2⟩ := get i hi
      have g3 := g1.trans_eq lk.symm
      rw [g2, Built.mats, List.getD_eq_getElem _ _ (by simpa using g3), List.getElem_map, List.getD_eq_getElem _ _ g3]
    · rfl

theorem list_with_spec (hF : Commits F) {G} (hG : Frames X.sha512 G) {R : Type} (inst : register.fast.Runner R) (runner : R)
    (l : KeySlice) (salt : key_list.Salt) : aggregate_verify.key_list.register_with inst .Module .Module l salt runner ⦃ r =>
      Exactly r (Takes X.sha512 (keysOf l)) (KeyListIs F X.sha512 G (keysOf l) (saltOf X.sha512 (keysOf l) salt)) ∧
      ∀ e, r = .Err e → Refusal X.sha512 (keysOf l) e ⦄ := by
  obtain ⟨I, -⟩ := implements hG 0
  unfold aggregate_verify.key_list.register_with
  step with screened_spec l salt as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    refine ⟨fun t => t.1 hr.1, fun e' he' => ?_⟩
    cases he'
    have h2 := hr.2
    cases e <;> first | exact h2 | exact h2.elim
  | Ok x =>
    obtain ⟨trs, w⟩ := x
    obtain ⟨h, htrs, hw⟩ := hr
    dsimp only at htrs hw
    have hr' := (list_refuses l).not.1 h
    simp only [not_or, not_lt, not_le] at hr'
    obtain ⟨hne, hle, _, hsum, _⟩ := hr'
    have hpos : 1 ≤ l.val.length := List.length_pos_iff.2 hne
    have lL : (keysOf l).length = l.val.length := by simp [keysOf]
    have lk : (Built.keys (keysOf l)).length = l.val.length := by simp [Built.keys, lL]
    have ek : Built.keys (keysOf l) = l.val.map (bytes ·.1.val) := by simp [Built.keys, keysOf]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨n, hn⟩
    have hn' : n.val = l.val.length := by rw [hn]; simp
    step with class_of_spec as ⟨o, ho⟩
    rw [classForm_eq, hn', if_pos ⟨hpos, hle⟩] at ho
    obtain ⟨⟨lc, ln⟩, rfl, e⟩ := Option.map_eq_some_iff.1 ho
    obtain ⟨x, hx, p, find, hp, par, H1, Hn, room, hper, hsub⟩ := sizes hle lc ln (Prod.ext_iff.1 e)
    simp only [core.option.Option.ok_or, bind_tc_ok]
    step with sigma_of_spec (keysOf l) (by omega) salt trs.deref (by rw [list_deref]; exact htrs) as ⟨s, hs⟩
    generalize saltOf X.sha512 (keysOf l) salt = σ at hs ⊢
    simp only [hp, bind_tc_ok]
    step with hper as ⟨per, hper⟩
    step as ⟨per', hper'⟩
    have eper : per'.val = (classOf l.val.length).H := by rw [hper', ← hper]; simp
    set T := Refine.Registry.table (onBytes X.sha512) with hT
    set c := End.regCall limbs F (Built.keys (keysOf l)) (Built.mats T (keysOf l)) σ with hc
    have nk : ∀ t, (End.shard F (Built.keys (keysOf l)) (Built.mats T (keysOf l)) t).nKeys =
        min per'.val (l.val.length - per'.val * t) := fun t => by
      rw [(holds hF T (keysOf l) t).count, lL, ← eper]; simp [lk]
    have depth : c.depth = (classOf l.val.length).lc - (classOf l.val.length).ln := by rw [← lk]; rfl
    step with shards_spec inst runner p s l per' (W := Fine) (E := Expands Refine.Registry.absent)
      (fun t v => words v.val = Built.indexDig limbs c 0 t) hne hle (by omega) (fun t l' first e1 e2 e3 => by
        have ll : l'.val.length = min per'.val (l.val.length - per'.val * t) := by simp [e3]
        have hS := holds hF T (keysOf l) t
        rw [lL, ← eper, ek, ← List.map_drop, ← List.map_take, ← e3, ← ek] at hS
        refine spec_mono (shard_spec inst runner x hx p par s hs l' (by omega) first (by omega) _ hS) fun r hr => ?_
        cases r with
        | Err e => exact hr
        | Ok v =>
          refine ⟨hr.1, hr.2.trans ?_⟩
          have tree : End.tree F (Built.keys (keysOf l)) (Built.mats T (keysOf l)) σ t = ⟨x, End.rowsOf
              Built.expand (End.shard F (Built.keys (keysOf l)) (Built.mats T (keysOf l)) t), Built.saltOf σ⟩ := by
            rw [End.tree, lk, find, hF.expand]; rfl
          simp only [Built.indexDig, hc, End.regCall, nk, ← ll, tree]
          rw [if_pos (by omega), Shown.input, dif_pos (descriptor_short hx ..)]
          rfl) as ⟨r, hr⟩
    cases r with
    | Err e =>
      obtain ⟨g, i, rfl, hS1, hS2, hS3⟩ := hr
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, spec_ok]
      have kj : ∀ j (hj : j < l.val.length), _root_.Aggregate.Built.key (keysOf l) j = bytes (l.val[j]).1.val := by
        intro j hj
        simp [_root_.Aggregate.Built.key, _root_.Aggregate.Built.keys, keysOf, List.getD_eq_getElem?_getD, hj]
      refine ⟨fun t => g ⟨fun y hy => t.2 _ (ek ▸ List.mem_map_of_mem hy), Refine.Registry.absent_expands⟩, fun e' he' => ?_⟩
      cases he'
      obtain ⟨x, hx, nx⟩ := hS3.resolve_right (not_not.2 Refine.Registry.absent_expands)
      have hi : i.val < l.val.length := by
        by_contra c
        rw [List.drop_eq_nil_of_le (by omega)] at hx
        simp at hx
      refine ⟨h, lL ▸ hi, fun j hj => ?_, ?_⟩
      · have hjl : j < l.val.length := by omega
        rw [kj j hjl]
        have mem : l.val[j] ∈ l.val.take i.val := List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩
        exact hS2 _ mem
      · rw [List.head?_drop, List.getElem?_eq_getElem hi, Option.mem_def, Option.some.injEq] at hx
        rw [kj _ hi, hx]
        exact nx
    | Ok ds =>
    obtain ⟨⟨g1, -⟩, d1, d2, hD⟩ := hr
    simp only [key_list.ROOT_WORDS, shake.hw, bind_tc_ok]
    step with hsub as ⟨d, ed, hd⟩
    step with list_shift d hd as ⟨k, hk⟩
    simp only [show ¬ (4#usize = 3#usize) by decide, if_false, bind_tc_ok]
    step as ⟨z, hz, hz7⟩
    step with alloc.vec.Vec.resize_spec _ ds k z (list_clone z) as ⟨ds', hds⟩
    step with salt_of_spec hs as ⟨a, ha⟩
    have fits : ds.val.length ≤ k.val := by
      rw [hk, ed]
      rw [← eper] at room
      have : per'.val * ds.val.length < per'.val * (2 ^ ((classOf l.val.length).lc - (classOf l.val.length).ln) + 1) := by
        rw [Nat.mul_succ]; omega
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)
    have eds : ds'.val = ds.val ++ List.replicate (k.val - ds.val.length) z := by
      rw [hds, List.resize, if_pos (Nat.zero_le _), List.take_of_length_le fits]
    refine spec_bind (index_tree_spec a (Built.indexDig limbs c) (fun h j => by
      cases h with
      | zero => rw [Built.indexDig]; cases c.com j <;> simp [Built.hashed]
      | succ h => simp [Built.indexDig, Built.hashed]) (fun h j => by rw [ha]; rfl) ds' d.val (by omega)
      (by rw [eds, ← hk]; simp; omega) fun j hj => ?_) ?_
    · rw [eds]
      by_cases q : j < ds.val.length
      · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left q, ← getElem!_pos ds.val j q]; exact hD j q
      · have : per'.val * ds.val.length ≤ per'.val * j := Nat.mul_le_mul_left _ (not_lt.1 q)
        rw [getElem!_pos _ j (by simp; omega), List.getElem_append_right (not_lt.1 q), List.getElem_replicate, hz]
        simp only [Built.indexDig, hc, End.regCall, nk]
        rw [if_neg (by omega)]
        simp [words, Fields.word]
    rintro r ⟨v, hv, ⟨top, htop, root, hroot, hr⟩, hlev⟩
    obtain rfl : r = some v := hv
    have r7 : root.val.length = 7 := by
      have := congrArg List.length hr
      rcases hd with q | q <;> rw [q] at this
      · rw [Built.indexDig] at this
        cases e : c.com 0 <;> simpa [words, Built.hashed, e] using this
      · simpa [words, Built.indexDig, Built.hashed] using this
    simp only [core.slice.Slice.last, core.slice.Slice.first, list_deref, bind_tc_ok, Option.mem_def.1 htop,
      Option.mem_def.1 hroot]
    have hwl0 : w.val.length = l.val.length := by simp [hw]
    refine spec_bind (from_parts_spec I root.deref s w.deref (by simpa [list_deref] using r7) (by simpa [hwl0] using hpos)
      (by simpa [hwl0] using hle) (fun x hx => by
        rw [list_deref, hw] at hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
        exact y.2.property) (by simpa [list_deref, hw, u64s, keyedOf, Function.comp_def] using hsum)) ?_
    rintro o ⟨cm, rfl, hcm, -⟩
    simp only [bind_tc_ok, alloc.sync.Arc.new]
    refine spec_bind (list_keys_spec l _ (by simp [alloc.vec.Vec.with_capacity])) fun keys hkeys => (spec_ok _).2 ?_
    refine ⟨⟨⟨h, fun pk hpk => ?_⟩, ?_, by rw [hkeys, ek, List.map_map]; rfl, ?_⟩, by simp⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (ek ▸ hpk)
      exact g1 y hy
    · have eroot : wds root.val = List.ofFn (F.root (Built.keys (keysOf l)) (Built.mats T (keysOf l)) σ) := by
        refine List.ext_getElem (by simp [r7]) fun i h1 h2 => ?_
        rw [List.getElem_ofFn, hF.root, ← hc]
        dsimp only
        rw [depth, ← ed, ← hr, words_getD _ i (by simpa using h1)]
        simp [wds]
      have one : (∀ y ∈ w.val, y.val = 1) ↔ ∀ y ∈ keysOf l, y.2 = 1 := by
        simp only [hw, keysOf, List.forall_mem_map]
      have ew : wds w.val = (keysOf l).map fun y => KeyLists.wd y.2 := by
        rw [hw, wds, keysOf, List.map_map, List.map_map]
        exact List.map_congr_left fun y _ => Fin.ext (Nat.mod_eq_of_lt (UScalar.hBounds _)).symm
      have : cut (partsWords root.deref.val s.val w.deref.val) = build F (keysOf l) (Built.mats T (keysOf l)) σ := by
        refine Subtype.ext (congrArg (List.take Nw) ?_)
        simp only [partsWords, list_deref, eroot, show wds s.val = _ from hs, ew, one, hwl0, lL, wordsOf, Built.keys]
        split <;> simp
      rw [← this]
      exact hcm

    · dsimp only
      rw [← hc, depth, ← ed]
      exact hlev

omit X in
theorem same {g c c' com} (h : HeaderIs g c com) (h' : HeaderIs g c' com) : c = c' := by
  obtain ⟨_, a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨_, b1, b2, b3, b4, b5, b6⟩ := h'
  have e := Class.mk.inj (a4.trans b4.symm)
  have w : c.words.val = c'.words.val :=
    List.map_injective_iff.2 (fun x y q => UScalar.eq_of_val_eq (congrArg Fin.val q)) (a2.trans b2.symm)
  cases c
  cases c'
  simp only [Header.mk.injEq]
  exact ⟨a1.trans b1.symm, UScalar.eq_of_val_eq (a3.trans b3.symm), UScalar.eq_of_val_eq e.1, UScalar.eq_of_val_eq e.2,
    (alloc.vec.Vec.eq_iff _ _).2 w, UScalar.eq_of_val_eq (a5.trans b5.symm), Aeneas.Std.Array.ext _ _ (com_fn_inj.1 (a6.trans b6.symm))⟩

omit X in
theorem allM_eq : ∀ l m : List U64, l.length = m.length →
    List.allM (fun ((x, y) : U64 × U64) => core.cmp.PartialEqU64.eq x y) (l.zip m) = ok (decide (l = m))
  | [], [], _ => rfl
  | x :: l, y :: m, h => by
    have ih := allM_eq l m (by simpa using h)
    by_cases e : x = y <;>
      simp only [List.zip_cons_cons, List.allM, liftFun2, core.cmp.impls.PartialEqU64.eq, e, decide_true, decide_false,
        bind_tc_ok, List.cons.injEq, true_and, false_and]
    · exact ih
    · rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

omit X in
theorem eq_spec (c c' : Header) :
    Header.Insts.CoreCmpPartialEqHeader.eq c c' ⦃ r => r = true ↔ c = c' ⦄ := by
  have v : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU64 c.words c'.words ⦃ r => r = true ↔ c.words = c'.words ⦄ := by
    unfold alloc.vec.partial_eq.PartialEqVec.eq
    split
    · rw [allM_eq _ _ ‹_›, spec_ok, alloc.vec.Vec.eq_iff]; simp
    · exact (spec_ok _).2 ⟨by simp, fun q => absurd (congrArg _ q) ‹¬ _›⟩
  have no {p : Prop} (h : ¬ p) (k : c = c' → p) : (ok false : Result Bool) ⦃ r => r = true ↔ c = c' ⦄ :=
    (spec_ok _).2 ⟨by simp, fun q => absurd (k q) h⟩
  unfold Header.Insts.CoreCmpPartialEqHeader.eq
  simp only [list_version_eq, bind_tc_ok, decide_eq_true_eq]
  split_ifs with h1 h2 h3 h4 h5
  · refine spec_bind v fun b hb => ?_
    split
    · refine spec_mono (id_eq_spec _ _) fun r hr => ?_
      rw [hr, com_fn_inj]
      refine ⟨fun q => ?_, fun q => by rw [q]⟩
      have := hb.1 ‹_›
      replace q := Aeneas.Std.Array.ext _ _ q
      cases c
      cases c'
      simp_all
    · exact no ‹_› fun q => hb.2 (by rw [q])
  all_goals exact no ‹_› fun q => by rw [q]

end Lists

theorem registered : Registered := fun _ _ hF hG _ inst l salt runner => list_with_spec hF hG inst runner l salt

theorem rebuilt : Rebuilt := by
  intro X F G hF hG R inst l c com runner hc
  have ok' := HeaderOk.of hc
  have len := length_ge ok'.opens
  have lw := ok'.len
  unfold api.two_layer.rebuild rebuild_with
  simp only [Header.impl.version, ok'.version, list_version_eq, decide_true, base.demand_eq, if_true, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  step with sigma_spec ok' as ⟨s, hs⟩
  step with Rust.from_fn_spec 56#usize
    (rebuild_with.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 inst) s
    (fun j x => x.val = s.val[j / 8]!.val / 256 ^ (j % 8) % 256) (fun i hi => by
      unfold rebuild_with.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8
      simp only [rebuild_with.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut]
      step*
      rw [i5_post, UScalar.cast_val_eq, i4_post, i3_post, i2_post, i1_post, Nat.shiftRight_eq_div_pow, pow_mul,
        getElem!_pos s.val _ (by scalar_tac)]
      simp [i_post, UScalarTy.numBits]) as ⟨a, ha⟩
  have ea : List.ofFn (saltOf X.sha512 (keysOf l) (.Drawn a)) = bytesOf (wds s.val) := by
    have s7 : s.val.length = 7 := by simp
    refine List.ext_getElem (by simp [s7]) fun i h1 h2 => Fin.ext ?_
    have hi : i < 56 := by simpa using h1
    simp only [List.getElem_ofFn, saltOf, byte_val]
    rw [ha i hi]
    generalize s.val = L at s7 h2 ⊢
    match L, s7, h2 with
    | [x0, x1, x2, x3, x4, x5, x6], _, _ => interval_cases i <;> rfl
  have es : wds s.val = (com.1.drop 8).take 7 := by
    rw [← ok'.words, hs]
    refine List.ext_getElem (by simp; scalar_tac) fun i h1 h2 => ?_
    have hi : i < 7 := by simpa using h1
    simp [wds, List.getElem?_eq_getElem (show 8 + i < c.words.val.length by scalar_tac)]
  step with screened_spec l (.Drawn a) as ⟨r0, hr0⟩
  rcases r0 with x | e0
  swap
  · simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, spec_ok]
    exact fun t => t.1.1 hr0.1
  simp only [Header.impl.n, bind_tc_ok]
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  have fits : (keysOf l).length ≤ 16128 := by by_contra h; exact hr0.1 (.inr (Nat.lt_of_not_le h))
  have size : (keysOf l).length = l.val.length := by simp [keysOf]
  by_cases hn : i1 = i3
  swap
  · simp only [hn, decide_false, Bool.false_eq_true, if_false, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
    rintro ⟨t, σ, e⟩
    have n := ok'.n
    rw [e, (listSize_build F (by decide) (by omega) _ _).1, size] at n
    refine hn (UScalar.eq_of_val_eq ?_)
    rw [hi1, hi3, UScalar.cast_val_eq]
    scalar_tac
  simp only [hn, decide_true, if_true, bind_tc_ok]
  refine spec_bind (list_with_spec hF hG inst runner l (.Drawn a)) fun r ⟨hr, _⟩ => ?_
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, bind_tc_ok, spec_ok]
    exact fun t => hr t.1
  | Ok y =>
    obtain ⟨ht, hy, hk⟩ := hr
    simp only [KeyList.header, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine spec_bind (Lists.eq_spec _ c) fun b hb => ?_
    cases b
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, spec_ok]
      rintro ⟨_, σ, e⟩
      have : wds s.val = wordsOf (List.ofFn σ) := by
        have l7 := (Lists.bytesOf_wordsOf 7 (List.ofFn σ) (by simp)).2
        rw [es, e, build, List.drop_take, List.take_take, min_eq_left (by norm_num), List.cons_append, List.cons_append,
          List.drop_succ_cons, List.append_assoc, List.drop_left' (by simp), ← wordsOf, List.take_left' l7]
      rw [this, (Lists.bytesOf_wordsOf 7 (List.ofFn σ) (by simp)).1] at ea
      rw [List.ofFn_injective ea, ← e] at hy
      exact absurd (hb.2 (Lists.same hy hc)) (by simp)
    · have e := hb.1 rfl
      simp only [if_true, bind_tc_ok, spec_ok]
      exact ⟨⟨ht, _, Subtype.ext (hc.2.2.1.symm.trans (e ▸ hy.2.2.1))⟩, e, hk.1⟩

theorem screened : Screened := Ball.screened

end Refine.Aggregate
