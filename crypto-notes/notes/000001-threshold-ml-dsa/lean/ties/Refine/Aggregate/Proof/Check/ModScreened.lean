import Aggregate.Built.Proof.Shake
import Aggregate.Built.Statement
import Aggregate.Proof.Lazy
import Refine.Aggregate.Proof.Check.ModHeader
import Refine.Aggregate.Proof.Check.ModMathRepeat
import Refine.Aggregate.Proof.Check.Repeat
import Refine.Aggregate.Proof.Check.Screened
import Refine.Aggregate.Statement.Lists
import Refine.Digest.Proof.Decode
import Refine.Digest.Proof.Matrix
import Refine.Digest.Proof.Stream
import Refine.Mldsa.Proof.Keys
import Refine.Mldsa.Proof.Verify
open aggregate_verify.key_list

namespace Refine.Aggregate.Check.Mod
open Aggregate.Iop.Mod.Scheme Refine.Aggregate.Check
open Aggregate.Iop.CompileOuter hiding kindOf pinOf game Lost Unsound wordBuild
open Aggregate.Iop.Entries (Bytes Entry Call listed gives)
open Aggregate.Iop.KeyLists (Addr Salt Dig7 Lst addr tr wd saltOf bitWords Short207 Solver)
open Aggregate.Iop.Mod.Compiled (own kindOf pinOf)
open Aggregate.Iop.Mod.Indices (classOf)
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

theorem list_refuses (l : KeySlice) : Refuses (keyedOf l) ↔ l.val = [] ∨ 16128 < l.val.length ∨
    ¬ ((keyedOf l).map (tr ·.1)).Nodup ∨ 2 ^ 64 ≤ ((keyedOf l).map Prod.snd).sum ∨
      ¬ (((keyedOf l).map (tr ·.1)).map addrWord).Nodup := by
  rw [refuses_iff]
  · simp [keyedOf, Function.comp_def]
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact y.2.property
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    simp

theorem trs_of_spec (l : KeySlice) :
    trs_of l ⦃ v => v.val.map (bytes ·.val) = (keyedOf l).map (tr ·.1) ⦄ := by
  unfold trs_of trs_of_loop
  refine Messages.range_loop _ _ (fun k (o : alloc.vec.Vec (Array U8 64#usize)) =>
    o.val.map (bytes ·.val) = ((keyedOf l).take k).map (tr ·.1)) _ ?_ ?_ _ _ (by simp [alloc.vec.Vec.with_capacity])
  · rintro i it it' o hi ho e
    have hi' : i.val < l.val.length := by simpa using hi
    have hl : o.val.length = i.val := by simpa [keyedOf, hi'.le] using congrArg List.length ho
    simp only [trs_of_loop.body, e, bind_tc_ok, api.public_key.PublicKey.as_bytes, lift]
    step as ⟨k, w, ht⟩
    step with Refine.Mldsa.tr_spec as ⟨a, ha⟩
    step as ⟨o', ho'⟩
    refine .inl ⟨_, rfl, ?_⟩
    have hs : i.val < (keyedOf l).length := by simpa [keyedOf] using hi'
    rw [ho', List.take_succ_eq_append_getElem hs, List.map_append, List.map_append, ho]
    simp only [List.map_cons, List.map_nil, keyedOf, List.getElem_map, ← ht, tr, _root_.Aggregate.Built.Hash.shake_eq]
    rw [Array.val_to_slice] at ha
    exact congrArg (_ ++ [·]) ha
  · rintro it it' o k hk ho e
    simp only [trs_of_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simpa [keyedOf] using hk)] at ho

def Screens (l : Lst) : ListError → Prop
  | .Empty => l = []
  | .TooMany => 16128 < l.length
  | .Duplicate i j => l.length ≤ 16128 ∧ Repeats (fun k => tr (_root_.Aggregate.Built.key l k)) l.length i.val j.val
  | .Weights => l.length ≤ 16128 ∧ Distinct (fun k => tr (_root_.Aggregate.Built.key l k)) l.length ∧
      2 ^ 64 ≤ (l.map Prod.snd).sum
  | .SameAddress i j => l.length ≤ 16128 ∧ Distinct (fun k => tr (_root_.Aggregate.Built.key l k)) l.length ∧
      (l.map Prod.snd).sum < 2 ^ 64 ∧ Repeats (fun k => addr (_root_.Aggregate.Built.key l k)) l.length i.val j.val
  | _ => False

theorem distinct_of {α β : Type} {v : List α} {f : ℕ → β} {n : ℕ} (hn : n ≤ v.length) (nd : (v.take n).Nodup)
    (e : ∀ a b (ha : a < v.length) (hb : b < v.length), f a = f b → v[a] = v[b]) : Distinct f n := fun a b hab hb q => by
  have l : (v.take n).length = n := by rw [List.length_take, min_eq_left hn]
  have := (nd.getElem_inj_iff (i := a) (j := b) (hi := by omega) (hj := by omega)).1
    (by rw [List.getElem_take, List.getElem_take]; exact e a b (by omega) (by omega) q)
  omega

theorem key_tr {l : KeySlice} {trs : List (Array U8 64#usize)} (ht : trs.map (bytes ·.val) = (keyedOf l).map (tr ·.1))
    {i : ℕ} (hi : i < trs.length) : tr (_root_.Aggregate.Built.key (keyedOf l) i) = bytes trs[i].val := by
  have hl : trs.length = (keyedOf l).length := by simpa using congrArg List.length ht
  have hi' : i < (keyedOf l).length := hl ▸ hi
  have := congrArg (fun L => L[i]?) ht
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some,
    Option.some.injEq] at this
  rw [_root_.Aggregate.Built.key, _root_.Aggregate.Built.keys, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some, this]

theorem screened_spec (l : KeySlice) (salt : key_list.Salt) :
    screened .Module .Module l salt ⦃ r => match r with
      | .Ok x => ¬ Refuses (keyedOf l) ∧ x.1.val.map (bytes ·.val) = (keyedOf l).map (tr ·.1) ∧
          x.2.val = l.val.map fun y => y.2.val
      | .Err e => Refuses (keyedOf l) ∧ Screens (keyedOf l) e ⦄ := by
  unfold screened
  simp only [header.Version.serves, list_version_eq, bind_tc_ok, base.demand_eq, list_refuses,
    decide_true, if_true, core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
  step as ⟨b, hb⟩
  split
  · simp_all [Screens, keyedOf]
  rename_i hb'
  have hne : l.val ≠ [] := by simpa [hb] using hb'
  simp only [reduceCtorEq, decide_false, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, bind_tc_ok]
  step as ⟨n, hn⟩
  have hn' : n.val = l.val.length := by rw [hn]; simp
  step with class_of_spec as ⟨o, ho⟩
  rw [classForm_eq, hn'] at ho
  have hpos : 1 ≤ l.val.length := List.length_pos_iff.2 hne
  have sl : (keyedOf l).length = l.val.length := by simp [keyedOf]
  cases o with
  | none =>
    have : 16128 < l.val.length := by by_contra c; rw [if_pos ⟨hpos, by omega⟩] at ho; simp at ho
    simp [core.option.Option.ok_or, this, Screens, sl,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | some p =>
    have hle : ¬ 16128 < l.val.length := by intro c; rw [if_neg (by omega)] at ho; simp at ho
    simp only [core.option.Option.ok_or, bind_tc_ok]
    step with trs_of_spec l as ⟨trs, htrs⟩
    step with duplicate_pair as ⟨d, hd, hd2, hd3⟩
    rw [list_deref] at hd hd2 hd3
    have lt : trs.val.length = (keyedOf l).length := by simpa using congrArg List.length htrs
    have inj : Function.Injective fun x : Array U8 64#usize => bytes x.val :=
      fun a b e => Std.Array.ext _ _ (List.map_injective_iff.2 repeat_byte_inj e)
    have same : ∀ a b (ha : a < trs.val.length) (hb : b < trs.val.length), tr (_root_.Aggregate.Built.key (keyedOf l) a) =
        tr (_root_.Aggregate.Built.key (keyedOf l) b) → trs.val[a] = trs.val[b] := fun a b ha hb q =>
      inj (by rwa [key_tr htrs ha, key_tr htrs hb] at q)
    have all : d = none → Distinct (fun k => tr (_root_.Aggregate.Built.key (keyedOf l) k)) (keyedOf l).length := fun q =>
      distinct_of lt.ge (by rw [← lt, List.take_length]; exact (List.nodup_map_iff inj).1 (hd.1 q)) same
    rw [htrs] at hd
    cases d with
    | some q =>
      obtain ⟨a, b⟩ := q
      have : ¬ _ := fun z => by simpa using hd.2 z
      obtain ⟨hab, hbl, heq⟩ := hd2 a b rfl
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hbl, Option.some.injEq] at heq
      refine (spec_ok _).2 ⟨by tauto, by omega, hab, lt ▸ hbl, ?_, distinct_of hbl.le (hd3 a b rfl) same⟩
      beta_reduce
      rw [key_tr htrs (by omega), key_tr htrs hbl, heq]
    | none =>
      have hd' := hd.1 rfl
      step as ⟨w, hw⟩
      step as ⟨t, htot⟩
      have hsum : (u64s (alloc.vec.Vec.deref w).val).sum = ((keyedOf l).map Prod.snd).sum := by
        simp [alloc.vec.Vec.deref, hw, u64s, keyedOf, Function.comp_def]
      rw [hsum] at htot
      cases t with
      | none =>
        have : 2 ^ 64 ≤ ((keyedOf l).map Prod.snd).sum := by
          by_contra q
          rw [if_pos (by omega)] at htot
          simp at htot
        exact (spec_ok _).2 ⟨by tauto, by omega, all rfl, this⟩
      | some t =>
        refine (if_neg (c := (some t).isNone = true) (by simp)).symm ▸ ?_
        have hlt : ¬ 2 ^ 64 ≤ ((keyedOf l).map Prod.snd).sum := by
          intro q
          rw [if_neg (by omega)] at htot
          simp at htot
        step as ⟨ad, had⟩
        step with repeat_words_pair as ⟨a, ha, ha2, ha3⟩
        rw [list_deref] at had ha ha2 ha3
        have had' := had
        rw [had, htrs] at ha
        cases a with
        | none =>
          exact (spec_ok _).2 ⟨by have := ha.1 rfl; tauto, htrs, hw⟩
        | some q =>
          obtain ⟨x, y⟩ := q
          have : ¬ _ := fun z => by simpa using ha.2 z
          obtain ⟨hxy, hyl, heq⟩ := ha2 x y rfl
          have la : ad.val.length = trs.val.length := by simpa [wds] using congrArg List.length had'
          have at_ : ∀ k (hk : k < ad.val.length), wd ad.val[k] = addrWord (tr (_root_.Aggregate.Built.key (keyedOf l) k)) :=
            fun k hk => by
              have := congrArg (fun L => L[k]?) had'
              simp only [wds, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (la ▸ hk),
                Option.map_some, Option.some.injEq] at this
              rw [this, key_tr htrs (la ▸ hk)]
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hyl, Option.some.injEq] at heq
          refine (spec_ok _).2 ⟨by tauto, by omega, all rfl, by omega, hxy, by omega, ?_,
            distinct_of hyl.le (ha3 x y rfl) fun a b ha hb q => ?_⟩
          · beta_reduce
            rw [← addrWord_eq_iff, ← at_ x.val (by omega), ← at_ y.val hyl, heq]
          · rw [← addrWord_eq_iff, ← at_ a ha, ← at_ b hb] at q
            exact UScalar.eq_of_val_eq (by simpa using congrArg Fin.val q)

end Refine.Aggregate.Check.Mod
