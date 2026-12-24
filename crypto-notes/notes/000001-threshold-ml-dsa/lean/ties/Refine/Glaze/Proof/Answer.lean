import Refine.Glaze.Proof.Answer.Reply
import Refine.Glaze.Proof.Answer.Respond
/-! # Answer -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Rules

namespace Ans
theorem br_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) = ok (.Continue v) := rfl
theorem br_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem resid {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem four_ne (a b : Std.Array Fp 4#usize) (ha : Canons a.val) (hb : Canons b.val) :
    core.array.equality.PartialEqArray.ne glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a b ⦃ r => r = true ↔ fourOf a ≠ fourOf b ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp
    a.to_slice b.to_slice fun x y => by
      simp [core.cmp.PartialEq.ne.default, glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp.eq])
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : core.array.equality.PartialEqArray.eq glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  simp only [core.array.equality.PartialEqArray.ne, e', bind_tc_ok, spec_ok, decide_eq_true_eq, h, this, Ne, fourOf_inj ha hb]

end Ans
open Ans in
theorem answer_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) :
    Runs (p.answer g K msg) ((poolOf p).answer O (setting g) (keyOf K) (bytes msg.val)) (Gave text) := by
  have hw := S.words
  have big := hw.max
  have same (e : session.Abort) : Gave text (.Err e, p) (.error (abort e), poolOf p) := ⟨rfl, rfl, h.words⟩
  unfold session.Pool.answer Pool.answer
  refine Runs.step (spec_mono (reader_new_spec msg hm) fun r ⟨rb, _, hr⟩ => ?_)
  refine Runs.step (spec_mono (array_spec hr 32#usize) fun ⟨r1, r2⟩ ⟨b2, h2⟩ => ?_)
  rw [uncurry_apply_pair]
  have ml : (bytes msg.val).length = msg.val.length := bytes_length _
  by_cases c1 : 32 ≤ (bytes msg.val).length
  swap
  · rw [show (Parse.take (32#usize : Usize).val).run (bytes msg.val) = none from if_neg c1] at h2
    cases (show r1 = _ from h2)
    rw [if_pos (by omega)]
    simp only [br_err, resid, bind_tc_ok]
    exact Runs.ok (same .Malformed)
  rw [show (Parse.take (32#usize : Usize).val).run (bytes msg.val) = some (_, _) from if_pos c1] at h2
  obtain ⟨id, e1, eid, h2⟩ := h2
  cases (show r1 = _ from e1)
  simp only [br_ok, bind_tc_ok]
  refine Runs.step (spec_mono (u16_spec h2) fun ⟨r3, r4⟩ ⟨b4, h4⟩ => ?_)
  rw [uncurry_apply_pair]
  have n32 : (32#usize : Usize).val = 32 := rfl
  rw [n32] at h4 eid
  by_cases c2 : 2 ≤ ((bytes msg.val).drop 32).length
  swap
  · rw [show (Parse.num 2).run ((bytes msg.val).drop 32) = none by
      rw [Parse.num, StateT.run_map, show (Parse.take 2).run _ = none from if_neg c2]; rfl] at h4
    cases (show r3 = _ from h4)
    rw [if_pos (by simp at c2 ⊢; omega)]
    simp only [br_err, resid, bind_tc_ok]
    exact Runs.ok (same .Malformed)
  rw [show (Parse.num 2).run ((bytes msg.val).drop 32) = some (number (((bytes msg.val).drop 32).take 2), ((bytes msg.val).drop 32).drop 2) by
    rw [Parse.num, StateT.run_map, show (Parse.take 2).run _ = some (_, _) from if_pos c2]; rfl] at h4
  obtain ⟨b16, e3, eb, h4⟩ := h4
  cases (show r3 = _ from e3)
  have c34 : 34 ≤ msg.val.length := by simp at c2; omega
  rw [if_neg (by omega)]
  have a4 : r4.at.val = 34 := by
    obtain ⟨x1, x3⟩ := h4
    have b4' : r4.b = msg := (show r4.b = r2.b from b4).trans ((show r2.b = r.b from b2).trans rb)
    rw [b4'] at x1 x3
    have := congrArg List.length x3
    simp at this x1; omega
  simp only [br_ok, lift, bind_tc_ok, array_ne]
  generalize eb' : UScalar.cast .Usize b16 = b
  have vb : b.val = number (((bytes msg.val).drop 32).take 2) := by rw [← eb', ← eb]; simp
  rw [← vb, ← eid]
  split
  · rename_i c
    rw [if_neg fun x => by simp [Aeneas.Std.Array.ext _ _ (bytes_inj.1 x.1)] at c]
    exact Runs.ok (same .Coordinator)
  rename_i c
  obtain rfl : id = p.id := by simpa using c
  split
  · rename_i c
    rw [if_neg fun x => absurd (show b.val < p.blocks.val from x.2) (by simpa using c)]
    exact Runs.ok (same .Coordinator)
  rename_i c3
  have hb : b.val < p.blocks.val := by simpa using c3
  rw [if_pos ⟨rfl, hb⟩]
  have G := h.good
  have sl : b.val < p.state.val.length := by have := G.each.2.2; simp only [poolOf, List.length_map] at this; omega
  refine Runs.step ?_; step as ⟨st, est⟩
  have es : (poolOf p).state[b.val]! = blockOf st := by rw [est]; exact Rules.map_get _ sl
  have gb := G.state b.val hb
  have wb := h.words.state st (est ▸ List.getElem_mem _)
  rw [es] at gb ⊢
  rcases st with _ | _ | _ | ⟨y, links, bd, k, sent⟩ | _
  rotate_left 3
  iterate 4
    swap
    · simp only [bind_tc_ok, Bool.false_eq_true, if_false, blockOf]
      exact Runs.ok (same .Coordinator)
  simp only [bind_tc_ok, if_true, blockOf]
  refine Runs.step ?_; step as ⟨x, e4, eback⟩
  obtain ⟨b4, back⟩ := x
  rw [← est] at e4
  cases (show b4 = _ from e4)
  cases (show back = _ from eback)
  simp only [uncurry_apply_pair]
  generalize hp' : ({ p with state := p.state.set b .Used } : session.Pool) = p'
  have ep : poolOf p' = (poolOf p).put b.val .used := by
    rw [← hp']; simp only [poolOf, Pool.put, alloc.vec.Vec.set_val_eq, List.map_set, blockOf]
  have wp : PoolWords p' := by
    rw [← hp']
    refine ⟨h.words.coins, h.words.link, h.words.toss, fun x hx => ?_⟩
    rw [alloc.vec.Vec.set_val_eq] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    exacts [h.words.state x hx, trivial]
  have gone (e : session.Abort) : Gave text (.Err e, p') (.error (abort e), (poolOf p).put b.val .used) := ⟨rfl, ep, wp⟩
  obtain ⟨gy, -, ⟨lp, -, gc⟩, hk, ls, -, -, some'⟩ := gb
  obtain ⟨w1, -, w3⟩ := wb
  have hp : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  have hk' : k.val < g.per_block.val := hk
  have hB : p.blocks.val < 2 ^ 16 := G.blocks.2.1
  have m2 : b.val * g.per_block.val ≤ 2 ^ 16 * 2 ^ 10 := Nat.mul_le_mul (by omega) hp
  unfold Pool.release
  refine Runs.step (spec_mono (spans_spec hw p msg hm r4.at p.set.len (by rw [a4]; exact c34) (by simp)) fun sp hsp => ?_)
  rw [a4] at hsp
  generalize (poolOf p).replies.all ((bytes msg.val).drop 34) = R at hsp
  rcases sp with sp | e <;> rcases R with R | rs <;> try exact hsp.elim
  swap
  · cases (show abort e = R from hsp)
    simp only [br_err, resid, bind_tc_ok, run_err, Option.map_some]
    exact Runs.ok (gone e)
  obtain ⟨l1, -, hr⟩ := hsp
  simp only [br_ok, bind_tc_ok, run_ok]
  refine Runs.step ?_; step as ⟨i, ei⟩
  refine Runs.step ?_; step as ⟨gk, egk⟩
  have egk' : b.val * (setting g).perBlock + k.val = gk.val := by rw [egk, ei]; rfl
  rw [egk']
  simp only [core.option.Option.as_ref, bind_tc_ok]
  rcases et : p.toss with _ | t
  · have : (poolOf p).toss = none := by simp only [poolOf, et, Option.map_none]
    have sl' : b.val < (poolOf p).state.length := by simpa [poolOf] using sl
    have := G.early this _ (List.getElem_mem sl')
    rw [← getElem!_pos (poolOf p).state b.val sl', es] at this
    cases this
  have et' : (poolOf p).toss = some (tossOf t.seed t.lambda t.links) := by simp only [poolOf, et, Option.map_some]
  obtain ⟨tw1, tw2⟩ := h.words.toss t et
  have ready : (poolOf p).link = .ready ∧ t.links.val.length = p.coins.val.length := by
    have := G.link
    generalize (poolOf p).link = L at this
    cases L <;> simp only [LinkGood, et'] at this <;> simp_all [tossOf, poolOf]
  rw [et', show orElse (some (tossOf t.seed t.lambda t.links)) Abort.coordinator = .ok _ from rfl, run_ok]
  simp only [core.option.Option.ok_or, br_ok, bind_tc_ok]
  have kp : k.val < bd.picks.val.length := by simp only [boundOf, List.length_map] at lp; omega
  refine Runs.step ?_; step as ⟨o1, eo⟩
  have epick : (boundOf bd).picks[k.val]! = o1.map pickOf := by rw [eo]; exact Rules.map_get _ kp
  rw [epick] at some' ⊢
  rcases o1 with _ | pick
  · cases some'
  have hc : Small 1 (ip pick.c) := gc _ (List.mem_map.2 ⟨_, List.getElem_mem kp, rfl⟩) (pickOf pick) (by rw [← eo]; rfl)
  rw [show orElse (Option.map pickOf (some pick)) Abort.coordinator = .ok (pickOf pick) from rfl, run_ok, run_bind]
  simp only [br_ok, bind_tc_ok]
  have rl : p.roots.val.length = p.set.val.length := by
    have := (G.lists (by rw [ready.1]; nofun)).1
    simpa [poolOf, strs] using this
  have loop := Ans.replies_runs S { p with toss := some t, state := p.state.set b .Used } ⟨hB, rl⟩ t tw1 b k hb hk
    bd.content pick hc msg hm sent w3 (by simpa [poolOf] using ls) sp rs p.set.len (by simp) l1 hr links w1
  rw [← Option.map_eq_map, map_bind]
  refine Runs.bind loop ?_
  rintro sum Y - hs
  rcases sum with sum | e <;> rcases Y with Y | Y <;> try exact hs.elim
  swap
  · cases (show abort e = Y from hs)
    simp only [br_err, resid, bind_tc_ok]
    exact Runs.ok (gone e)
  obtain ⟨cs, rfl⟩ := hs
  simp only [br_ok, bind_tc_ok]
  have gl : gk.val < t.links.val.length := by
    have := G.attempts.1
    simp only [poolOf, List.length_map] at this
    rw [ready.2, this, ← egk']
    calc _ < b.val * (setting g).perBlock + (setting g).perBlock := by omega
      _ = (b.val + 1) * (setting g).perBlock := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  refine Runs.step ?_; step as ⟨a, ea⟩
  refine Runs.step (spec_mono (four_ne sum a cs (ea ▸ tw2 _ (List.getElem_mem _))) fun b7 e7 => ?_)
  rw [show (tossOf t.seed t.lambda t.links).links[gk.val]! = fourOf a by rw [ea]; exact Rules.map_get _ gl]
  split
  · rename_i c
    rw [need_neg (e7.1 c), run_err]
    exact Runs.ok (gone .Nobody)
  rename_i c
  rw [need_pos (by_contra fun x => c (e7.2 x)), run_ok]
  refine Runs.step ?_; step as ⟨v1, ev1⟩
  refine Runs.step (spec_mono (Ans.respond_spec hw g K O S.computes.H (poolOf p) p.set.deref bd.content gk pick.c v1.deref
    (by rw [deref_val]; rfl) S.key G.fits (by have := G.set.2.2.1; simpa [poolOf] using this) (fun j hj => (G.set.2.2.2.2 j hj).1) hc
    (by rw [deref_val, ev1]; exact gy)) fun v ev => ?_)
  rw [deref_val, ev1] at ev
  exact Runs.ok ⟨congrArg Except.ok ev, ep, wp⟩

end Refine.Glaze
