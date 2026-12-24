import Refine.Aggregate.Proof.Field.Two
import Refine.Aggregate.Proof.Table.Eval
import Refine.Aggregate.Proof.Table.Lib
import Refine.Aggregate.Proof.Table.MathBridge
import Rust.AggregateVerify.Funs.OuterSteps
open Aggregate.Iop.Fields Aggregate.Reader Refine.Aggregate.Field Refine.Aggregate.Terms aggregate_verify.outer.embed aggregate_verify.subfield aggregate_verify.table aggregate_verify.table.regroup

namespace Refine.Aggregate.Table
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify Rust
open Aggregate.Iop.Fields (K E2 E4)
open Refine.Aggregate.Terms (laneList lanePt)

@[local step] theorem extend_len {T : Type} (inst : core.clone.Clone T) (v : alloc.vec.Vec T) (s : Slice T)
    (h : ∀ x, inst.clone x = ok x) (hl : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice inst v s ⦃ r => r.val = v.val ++ s.val ∧
      r.val.length = v.val.length + s.val.length ⦄ :=
  spec_mono (extend_spec inst v s h hl) fun r e => ⟨e, by rw [e, List.length_append]⟩

theorem to_vec_spec {T : Type} (inst : core.clone.Clone T) (s : Slice T) (h : ∀ x, inst.clone x = ok x) :
    alloc.slice.Slice.to_vec inst s ⦃ v => v.val = s.val ∧ v.val.length = s.val.length ⦄ :=
  spec_mono (alloc.slice.Slice.to_vec_spec inst s fun x _ => h x) fun v e => by rw [e]; exact ⟨rfl, rfl⟩

@[step] theorem lanes_point_spec {T : Type} (inst : core.marker.Copy T) (t : terms.Terms 4#usize) (b : U32)
    (p : Slice T) (hi : ∀ x, inst.cloneInst.clone x = ok x) (hc : 6 + b.val ≤ t.mu_max.val)
    (hr : 5 + b.val ≤ t.m_max.val) (hp : t.mu_max.val + t.m_max.val + 2 ≤ p.length) :
    point inst t b p ⦃ v => v.val = laneList t.mu_max.val t.m_max.val b.val p.val ⦄ := by
  unfold point
  have hmax : p.val.length ≤ Usize.max := p.property
  simp only [RB, CB, bind_tc_ok, Bool.false_eq_true, if_false]
  step as ⟨b1, e1⟩
  step as ⟨i, e2⟩
  have hb1 : b1.val = b.val := by scalar_tac
  have hmu : i.val = t.mu_max.val := by scalar_tac
  step as ⟨col, rest, c1, c2, c3, c4⟩
  step as ⟨i1, e3⟩
  have hm : i1.val = t.m_max.val := by scalar_tac
  clear e1 e2 e3
  step as ⟨row, rest1, r1, r2, r3, r4⟩
  iterate 5 step
  step with to_vec_spec
  step*
  · simp only [Slice.length] at *; omega
  · simp only [Slice.length] at *; omega
  simp only [*, laneList, List.slice, List.drop_drop, List.drop_zero]
  simp

@[step] theorem own_lifted_spec (p : Slice S2) :
    own.lifted p ⦃ v => v.val.map toE4 = p.val.map fun z => Fields.iota (toE2 z) ⦄ := by
  choose g hg using fun z => spec_imp_exists (two_iota_spec z)
  unfold own.lifted
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default, bind_tc_ok]
  have hy := yields_map (A := core.iter.traits.iterator.IteratorSliceIter S2)
    (inst := own.lifted.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2E4) (f := ()) (g := g)
    (yields_slice_zero p) fun x _ => by
      simp [own.lifted.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2E4.call_mut, (hg x).1]
  rw [collect_spec (A := core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator _ _) hy
    (by simpa using p.property)]
  simp [(hg _).2]

@[simp] theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem iota_zero : Fields.iota 0 = 0 := by rw [iota_eq, map_zero]

theorem pt4_lifted {v : List (field.E 4#usize)} {p : List S2}
    (h : v.map toE4 = p.map fun z => Fields.iota (toE2 z)) : pt4 v = fun k => Fields.iota (pt2 p k) := by
  have := Terms.pt_map Fields.iota iota_zero (p.map toE2)
  rw [List.map_map] at this
  exact (congrArg Aggregate.Reader.pt h).trans this

@[step] theorem own_at_spec (S : Sys K E2 E4) (o : own.Own) (p : Slice S2) (h : OwnOk S o) :
    own.Own.«at» o p ⦃ r => if p.length = S.MU + S.M + 2 + S.lty then
      ∃ t q, r = .Ok (t, q) ∧ (absTerms t).Formed ∧ q.val.length = t.mu_max.val + t.m_max.val + 2 + t.lty.val ∧
        (TypeZero S (fun k => Fields.iota (pt2 p.val k)) →
          value t (fun k => Fields.iota (pt2 q.val k)) = S.tab fun k => Fields.iota (pt2 p.val k))
      else ∃ e, r = .Err e ⦄ := by
  obtain ⟨⟨hf, hmu, hm, hlty⟩, h⟩ := h
  have hb := hf
  obtain ⟨_, b1, _, b2, b3, -⟩ := hb
  simp only [absTerms] at b1 b2 b3
  unfold own.Own.«at»
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  have hn : i4.val = S.MU + S.M + 2 + S.lty := by scalar_tac
  split
  · rename_i hne
    have : ¬ p.length = S.MU + S.M + 2 + S.lty := by scalar_tac
    simp [this]
  · rename_i hne
    have hp : p.val.length = S.MU + S.M + 2 + S.lty := by scalar_tac
    cases hl : o.lanes with
    | none =>
      rw [hl] at h
      dsimp only at h ⊢
      step with to_vec_spec S2.Insts.CoreCloneClone p (fun _ => rfl) as ⟨v, hv, _⟩
      rw [if_pos hp]
      exact ⟨_, _, rfl, hf, by rw [hv, hp, hmu, hm, hlty], fun hz => by rw [hv]; exact h _ hz⟩
    | some bt =>
      obtain ⟨b, t⟩ := bt
      rw [hl] at h
      dsimp only at h ⊢
      obtain ⟨hc, hr, ⟨tf, t1, t2, t3⟩, h⟩ := h
      step with lanes_point_spec S2.Insts.CoreMarkerCopy o.list b p (fun _ => rfl) (by omega) (by omega)
        (by simp only [Slice.length]; omega) as ⟨v, hv⟩
      rw [hmu, hm] at hv
      rw [if_pos hp]
      have hp' : S.MU + S.M + 2 ≤ (p.val.map toE2).length := by rw [List.length_map]; omega
      refine ⟨_, _, rfl, tf, ?_, fun hz => ?_⟩
      · rw [hv, laneList_length hc hr (by omega), t1, t2, t3]
      · rw [← h _ hz]
        refine tf.value_congr fun k hk => ?_
        simp only [absTerms, t1, t2, t3] at hk
        have := pt_laneList hc hr hp' k hk
        rw [laneList_map, ← hv] at this
        exact congrArg Fields.iota this

@[step] theorem own_listed_spec (S : Sys K E2 E4) (o : own.Own) (p : Slice S2)
    (lam : Lam) (ρ : E2) (h : OwnOk S o) (h0 : S.p₀ = p0L) (h1 : S.p₁ = p1L)
    (hl : LamOk lam ρ) (hz : ∀ i < S.lty, pt2 p.val (S.MU + S.M + 2 + i) = 0) :
    own.Own.listed o p lam ⦃ r => if p.length = S.MU + S.M + 2 + S.lty then
      ∃ v, r = .Ok v ∧ toE2 v = S.tabLam ρ (pt2 p.val) else ∃ e, r = .Err e ⦄ := by
  have hz4 : TypeZero S fun k => Fields.iota (pt2 p.val k) := fun i hi => by
    show Fields.iota _ = 0
    rw [hz i hi, iota_zero]
  unfold own.Own.listed
  step with own_at_spec S o p h as ⟨r, hr⟩
  split at hr
  · rename_i hp
    obtain ⟨t, q, rfl, tf, hq, hv⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step as ⟨v, ev⟩
    have hlen : v.val.length = q.val.length := by simpa using congrArg List.length ev
    step as ⟨r1, hr1⟩
    rw [if_pos (by simpa [hlen] using hq)] at hr1
    obtain ⟨x, rfl, hx⟩ := hr1
    simp only [bind_tc_ok]
    step as ⟨z, hz'⟩
    rw [if_pos hp]
    refine ⟨_, rfl, ?_⟩
    rw [deref_val] at ev hx
    rw [hz' ρ hl, hx, ← tower_mlam S h0 h1, ← hv hz4]
    exact congrArg (fun P => Fields.lam ρ (value t P)) (pt4_lifted ev)
  · rename_i hp
    obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch, hp,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

@[step] theorem own_value_spec (S : Sys K E2 E4) (o : own.Own) (p : Slice S2)
    (lam : Lam) (ρ : E2) (h : OwnOk S o) (h0 : S.p₀ = p0L) (h1 : S.p₁ = p1L)
    (hl : LamOk lam ρ) :
    own.Own.value o p lam ⦃ r =>
      if p.length = S.MU + S.M + 2 + S.lty ∧ ∀ i < S.lty, pt2 p.val (S.MU + S.M + 2 + i) = 0 then
        ∃ v, r = .Ok v ∧ toE2 v = S.tabLam ρ (pt2 p.val) else ∃ e, r = .Err e ⦄ := by
  have hlty : o.list.lty.val = S.lty := h.1.2.2.2
  unfold own.Own.value
  step as ⟨i1, e1⟩
  have hi1 : i1.val = S.lty := by scalar_tac
  have hs := saturating_sub_val p.len i1
  simp only [lift, bind_tc_ok]
  step as ⟨s, es, _⟩
  · scalar_tac
  have hf : ∀ x ∈ s.val, own.Own.value.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2Bool.call_mut () x =
      ok (decide (toE2 x ≠ 0), ()) := fun x _ => by
    have := core.cmp.PartialEq.ne.trait_default.spec S2.Insts.CoreCmpPartialEqS2 x S2.ZERO
      (spec_mono (S2_eq_spec x _) fun b hb => hb.trans toE2_inj)
    obtain ⟨b, hb, eb⟩ := spec_imp_exists this
    unfold own.Own.value.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2Bool.call_mut
    rw [hb, bind_tc_ok]
    rw [ne_eq, ← toE2_inj, toE2_ZERO] at eb
    cases b <;> simp_all
  obtain ⟨a', ha⟩ := any_spec (A := core.iter.traits.iterator.IteratorSliceIter S2)
    (inst := own.Own.value.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2Bool) (yields_slice_zero s) hf
  simp only [core.slice.Slice.iter, bind_tc_ok,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any, ha, own.Own.planned]
  have hs' : s.val = p.val.drop (p.val.length - S.lty) := by rw [es, hs, hi1]; rfl
  have key : p.val.length = S.MU + S.M + 2 + S.lty →
      ((s.val.any fun x => decide (toE2 x ≠ 0)) = true ↔ ¬ ∀ i < S.lty, pt2 p.val (S.MU + S.M + 2 + i) = 0) := by
    intro hp
    have hat : ∀ i (hi : i < s.val.length), pt2 p.val (S.MU + S.M + 2 + i) = toE2 s.val[i] := fun i hi => by
      have : S.MU + S.M + 2 + i < p.val.length := by rw [hs', List.length_drop] at hi; omega
      simp [pt2, Aggregate.Reader.pt, hs', hp, List.getElem?_eq_getElem this]
    have hlen : s.val.length = S.lty := by rw [hs', List.length_drop]; omega
    simp only [List.any_eq_true, decide_eq_true_eq, List.mem_iff_getElem, not_forall]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
      exact ⟨i, hlen ▸ hi, by rwa [hat i hi]⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨_, ⟨i, hlen ▸ hi, rfl⟩, by rwa [← hat i (hlen ▸ hi)]⟩
  show (if (s.val.any fun x => decide (toE2 x ≠ 0)) = true then _ else _) ⦃ _ ⦄
  split
  · rename_i hb
    rw [spec_ok, if_neg fun hc => (key hc.1).1 hb hc.2]
    exact ⟨_, rfl⟩
  · rename_i hb
    by_cases hp : p.val.length = S.MU + S.M + 2 + S.lty
    · have hz := not_not.1 (mt (key hp).2 hb)
      refine spec_mono (own_listed_spec S o p lam ρ h h0 h1 hl hz) fun r hr => ?_
      rw [if_pos hp] at hr
      rwa [if_pos ⟨hp, hz⟩]
    · unfold own.Own.listed
      step with own_at_spec S o p h as ⟨r, hr⟩
      rw [if_neg hp] at hr
      obtain ⟨e, rfl⟩ := hr
      simp [core.result.Result.Insts.CoreOpsTry.branch, hp,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Refine.Aggregate.Table
