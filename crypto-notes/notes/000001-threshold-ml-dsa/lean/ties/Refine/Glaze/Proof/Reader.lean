import Refine.Glaze.Proof.Reader.Put
import Refine.Glaze.Proof.Reader.Lists
/-! # Reading and writing messages -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Rd

theorem read_opening_spec (hw : Words64) (b : Std.Array U8 50#usize) : session.read_opening b ⦃ r =>
    Res (fun a y => Canons a.1.val ∧ threeOf a.1 = y.1 ∧ bytes a.2.val = y.2) r
      (Parse.all (do pure (three (← Parse.elements 3), ← Parse.take 32)) (bytes b.val)) ⦄ := by
  unfold session.read_opening
  simp only [lift, bind_tc_ok]
  step with reader_new_spec b.to_slice (by simp) as ⟨r0, _, _, l0⟩
  rw [to_slice_val] at l0
  step with fps_spec hw l0 3#usize (by simp) as ⟨x, r1, hx⟩
  rcases hx.cases with ⟨v, y, s1, e1, h1, q1, l1, -⟩ | ⟨e1, h1, -⟩ <;> dsimp only at h1 <;> subst h1
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    rw [all_bind_none (show (Parse.elements 3).run _ = _ from e1)]; rfl
  simp only [branch_ok, bind_tc_ok]
  rw [all_bind_some (show (Parse.elements 3).run _ = _ from e1)]
  have n1 : v.val.length = 3 := q1.length.trans (elements_length e1)
  have m1 : s1.length = 32 := by
    rw [run_elements, Parse.many, run_map, run_take, if_pos (by simp)] at e1
    simp only [Option.map_some, Option.bind_some] at e1
    split at e1
    · cases e1; simp
    · cases e1
  step with array_spec l1 32#usize as ⟨x, r2, hx⟩
  rcases hx.cases with ⟨a, z, s2, e2, h1, q2, l2, -⟩ | ⟨e2, h1, -⟩ <;> dsimp only at h1 <;> subst h1
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    rw [all_bind_none (show (Parse.take 32).run _ = _ from e2)]; rfl
  simp only [branch_ok, bind_tc_ok]
  rw [all_bind_some (show (Parse.take 32).run _ = _ from e2), all_pure',
    if_pos (by rw [(take_some e2).2.2]; exact List.drop_eq_nil_of_le (by simp [m1]))]
  step as ⟨f0, h0⟩
  step as ⟨f1, h1⟩
  step as ⟨f2, h2⟩
  have ev : [f0, f1, f2] = v.val := by
    rw [h0, h1, h2]
    exact List.ext_getElem (by simp [n1]) fun i _ hi => by
      rcases i with _ | _ | _ | i <;> first | rfl | omega
  refine ⟨?_, ?_, q2⟩
  · show Canons _
    rw [make_val, ev]; exact q1.1
  · show three _ = three y
    rw [make_val, ev, q1.2]

def ProvedIs (a : session.Proved) (y : Pool.Proved) : Prop :=
  Canons a.links.val ∧ fourOf a.links = y.links ∧ Holds a.opened.val y.values ∧ a.opened.length = 1035 ∧ bytes a.salt.val = y.salt ∧
  strs a.path.val = y.path ∧ bytes a.block.val = y.block ∧ strs a.block_path.val = y.blockPath ∧ bytes a.proof.val = y.proof ∧
  a.proof.length < 2 ^ 32

theorem Rd.LEAF_spec : glaze_proof.relation.LEAF ⦃ r => r.val = 1035 ⦄ := by
  unfold glaze_proof.relation.LEAF glaze_proof.relation.TAIL_LEN
  have : glaze_proof.relation.NA.val = 257 := by simp [glaze_proof.relation.NA]
  have : glaze_proof.relation.A_DIGITS.val = 4 := by simp [glaze_proof.relation.A_DIGITS]
  step*

/-- One read, and then the rest, which gives Malformed if the read does. -/
theorem Rd.read_then {α β γ δ : Type} {R : α → β → Prop} {p : Parse β} {s r x} (h : Parsed R p s r x) {Q : γ → δ → Prop}
    {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible session.Abort) α →
      Result (core.result.Result γ session.Abort)} {g : β → Parse δ}
    (hb : f (.Break (.Err .Malformed)) = ok (.Err .Malformed))
    (hc : ∀ a y s', p.run s = some (y, s') → R a y → Left x.2 s' → x.2.b = r.b → f (.Continue a) ⦃ r => Res Q r ((g y).all s') ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch x.1 >>= f) ⦃ r => Res Q r ((p >>= g).all s) ⦄ := by
  rcases h.cases with ⟨a, y, s', e, h1, q, l, hr⟩ | ⟨e, h1, -⟩ <;> rw [h1]
  · rw [branch_ok, bind_tc_ok, all_bind_some e]; exact hc a y s' e q l hr
  · rw [branch_err, bind_tc_ok, hb, spec_ok, all_bind_none e]; rfl

theorem read_proved_spec (hw : Words64) (g : session.Group) (d : Usize) (hd : d.val < 2 ^ 10) (b : Slice U8) (h : b.length < 2 ^ 32) :
    session.read_proved g d b ⦃ r => Res (fun a y => ProvedIs a y ∧ a.salt.length = (setting g).salt) r
      ((Pool.readProved (setting g) d.val).all (bytes b.val)) ⦄ := by
  unfold session.read_proved Pool.readProved Parse.string
  simp only [bind_assoc]
  step with reader_new_spec b h as ⟨r0, _, _, l0⟩
  step with take_spec l0 72#usize as ⟨x1, r1, h1⟩
  refine read_then h1 (residual_err _) fun _ _ _ _ _ l1 _ => ?_
  step with fps_spec hw l1 4#usize (by simp) as ⟨x2, r2, h2⟩
  refine read_then h2 (residual_err _) fun v y2 _ e2 q2 l2 _ => ?_
  step with LEAF_spec as ⟨n, hn⟩
  step with fps_spec hw l2 n (by omega) as ⟨x3, r3, h3⟩
  rw [hn] at h3
  refine read_then h3 (residual_err _) fun opened y3 _ e3 q3 l3 _ => ?_
  step with take_spec l3 g.proof.salt_bytes as ⟨x4, r4, h4⟩
  refine read_then h4 (residual_err _) fun salt y4 _ e4 q4 l4 _ => ?_
  step with arrays_spec hw l4 64#usize d (by scalar_tac) as ⟨x5, r5, h5⟩
  refine read_then h5 (residual_err _) fun path y5 _ _ q5 l5 _ => ?_
  step with array_spec l5 64#usize as ⟨x6, r6, h6⟩
  refine read_then h6 (residual_err _) fun block y6 _ _ q6 l6 _ => ?_
  step with arrays_spec hw l6 64#usize d (by scalar_tac) as ⟨x7, r7, h7⟩
  refine read_then h7 (residual_err _) fun bpath y7 _ _ q7 l7 _ => ?_
  step with u32_spec l7 as ⟨x8, r8, h8⟩
  refine read_then h8 (residual_err _) fun len y8 _ _ q8 l8 _ => ?_
  step as ⟨m, hm⟩
  have em : m.val = y8 := by rw [hm, ← q8]; scalar_tac
  step with take_spec l8 m as ⟨x9, r9, h9⟩
  rw [em] at h9
  refine read_then h9 (residual_err _) fun proof y9 s9 e9 q9 l9 _ => ?_
  step with done_spec l9 as ⟨z, hz⟩
  rw [all_pure', hz]
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]; rfl
  simp only [branch_ok, bind_tc_ok]
  have n1 : v.val.length = 4 := q2.length.trans (elements_length e2)
  step as ⟨f0, g0⟩
  step as ⟨f1, g1⟩
  step as ⟨f2, g2⟩
  step as ⟨f3, g3⟩
  have ev : [f0, f1, f2, f3] = v.val := by
    rw [g0, g1, g2, g3]
    exact List.ext_getElem (by simp [n1]) fun i _ hi => by
      rcases i with _ | _ | _ | _ | i <;> first | rfl | omega
  refine ⟨⟨?_, ?_, q3, q3.length.trans (elements_length e3), q4, q5, q6, q7, q9, ?_⟩, ?_⟩
  · show Canons _
    rw [make_val, ev]; exact q2.1
  · show four _ = four y2
    rw [make_val, ev, q2.2]
  · have := take_length e9
    rw [← q9, bytes_length, ← q8] at this
    scalar_tac
  · have := take_length e4
    rwa [← q4, bytes_length] at this

/-- span reads one string after its length. -/
theorem Rd.span_spec (msg : Slice U8) (h : msg.length < 2 ^ 32) (a : Usize) (ha : a.val ≤ msg.length) : session.span msg a ⦃ r =>
    match Parse.string.run ((bytes msg.val).drop a.val) with
    | some (y, s') => ∃ i j, r = .Ok (i, j) ∧ i.val ≤ j.val ∧ j.val ≤ msg.length ∧
        y = ((bytes msg.val).take j.val).drop i.val ∧ s' = (bytes msg.val).drop j.val
    | none => r = .Err .Malformed ⦄ := by
  have big := @usize_big
  unfold session.span
  have l0 : Left ⟨msg, a⟩ ((bytes msg.val).drop a.val) := ⟨ha, rfl⟩
  step with u32_spec l0 as ⟨x, r1, hx⟩
  rw [Parse.string, run_bind]
  rcases hx.cases with ⟨v, y, s1, e1, h1, q1, l1, b1⟩ | ⟨e1, h1, -⟩ <;> dsimp only at h1 <;> subst h1 <;> rw [e1]
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok, Option.bind_none]
  simp only [branch_ok, bind_tc_ok, Option.bind_some]
  step as ⟨m, hm⟩
  have em : m.val = y := by rw [hm, ← q1]; scalar_tac
  step with take_spec l1 m as ⟨x, r2, hx⟩
  rw [em] at hx
  rcases hx.cases with ⟨w, z, s2, e2, h1, q2, l2, b2⟩ | ⟨e2, h1, -⟩ <;> dsimp only at h1 <;> subst h1 <;> rw [e2]
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
  simp only [branch_ok, bind_tc_ok]
  rw [Parse.num, run_map] at e1
  obtain ⟨⟨y0, t0⟩, e0, e1⟩ := Option.map_eq_some_iff.1 e1
  obtain ⟨c0, -, rfl⟩ := take_some e0
  obtain ⟨c2, rfl, e3⟩ := take_some e2
  obtain rfl : s1 = ((bytes msg.val).drop a.val).drop 4 := by cases e1; rfl
  simp only [List.length_drop, bytes_length, List.drop_drop] at c0 c2 e3 ⊢
  obtain ⟨p1, p2⟩ := l2
  dsimp only at p1 p2 b1 b2
  rw [b2, b1] at p1 p2
  have p3 : r2.at.val = a.val + 4 + y := by
    have := congrArg List.length (e3.symm.trans p2)
    simp only [List.length_drop, bytes_length] at this
    scalar_tac
  step as ⟨i, hi⟩
  refine ⟨i, r2.at, rfl, by omega, p1, ?_, p2⟩
  rw [List.drop_take, hi, p3]
  congr 1; omega

/-- The spans cut the replies out of the request. -/
theorem spans_spec (hw : Words64) (p : session.Pool) (msg : Slice U8) (h : msg.length < 2 ^ 32) (a t : Usize) (ha : a.val ≤ msg.length)
    (ht : t.val = p.set.length) : session.spans msg a t p.place ⦃ r =>
      Res (fun v rs => v.length = t.val ∧ rs.length = t.val ∧ ∀ l < t.val, (v.val[l]!).1.val ≤ (v.val[l]!).2.val ∧
        (v.val[l]!).2.val ≤ msg.length ∧ rs[l]! = ((bytes msg.val).take (v.val[l]!).2.val).drop (v.val[l]!).1.val) r
      ((poolOf p).replies.all ((bytes msg.val).drop a.val)) ⦄ := by
  let one (l : ℕ) : Parse Bytes := if l = p.place.val then pure [] else Parse.string
  let Cut (k : ℕ) (v : Vec (Usize × Usize)) (rs : List Bytes) : Prop := rs.length = k ∧ ∀ l < k,
    (v.val[l]!).1.val ≤ (v.val[l]!).2.val ∧ (v.val[l]!).2.val ≤ msg.length ∧
      rs[l]! = ((bytes msg.val).take (v.val[l]!).2.val).drop (v.val[l]!).1.val
  let I (k : ℕ) (x : Vec (Usize × Usize) × Usize × Bool) : Prop := x.1.val.length = k ∧ x.2.1.val ≤ msg.length ∧
    match ((List.range k).mapM one).run ((bytes msg.val).drop a.val) with
    | some (rs, s') => x.2.2 = true ∧ s' = (bytes msg.val).drop x.2.1.val ∧ Cut k x.1 rs
    | none => x.2.2 = false
  have next (k : ℕ) (s : Bytes) : ((List.range (k + 1)).mapM one).run s =
      (((List.range k).mapM one).run s).bind fun x => ((one k).run x.2).map fun y => (x.1 ++ [y.1], y.2) := by
    rw [List.range_succ, List.mapM_append, run_bind]
    congr 1; funext x
    simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, run_bind]
    cases (one k).run x.2 <;> rfl
  have push {k v rs} {w : Vec (Usize × Usize)} {i j : Usize} {y} (hk : v.val.length = k) (c : Cut k v rs) (hw : w.val = v.val ++ [(i, j)])
      (h1 : i.val ≤ j.val) (h2 : j.val ≤ msg.length) (h3 : y = ((bytes msg.val).take j.val).drop i.val) : Cut (k + 1) w (rs ++ [y]) := by
    refine ⟨by simp [c.1], fun l hl => ?_⟩
    by_cases e : l = k
    · have e1 : w.val[l]! = (i, j) := by rw [hw, e, ← hk]; simp
      have e2 : (rs ++ [y])[l]! = y := by rw [e, ← c.1]; simp
      rw [e1, e2]; exact ⟨h1, h2, h3⟩
    · have e1 : w.val[l]! = v.val[l]! := by
        rw [hw, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      have e2 : (rs ++ [y])[l]! = rs[l]! := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by have := c.1; omega)]
      rw [e1, e2]; exact c.2 l (by omega)
  have loop : session.spans_loop ⟨0#usize, t⟩ msg p.place (alloc.vec.Vec.with_capacity _ t) a true ⦃ x => I t.val x ⦄ := by
    have hb := t.hBounds
    unfold session.spans_loop
    refine index_loop _ I _ _ _ _ (by simp) ⟨rfl, ha, rfl, rfl, rfl, nofun⟩ ?_ ?_
    · rintro i it it' ⟨v, b, c⟩ hi e ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [session.spans_loop.body, e, bind_tc_ok]
      cases e0 : ((List.range i.val).mapM one).run ((bytes msg.val).drop a.val) with
      | none =>
        rw [e0] at h3
        subst h3
        simp only [Bool.false_eq_true, if_false, bind_tc_ok]
        step as ⟨w, hw⟩
        refine ⟨_, rfl, by simp [hw, h1], h2, ?_⟩
        rw [next, e0]; rfl
      | some x =>
        obtain ⟨rs, s'⟩ := x
        rw [e0] at h3
        obtain ⟨rfl, rfl, h4⟩ := h3
        simp only [if_true]
        refine show (ite _ _ _ >>= _) ⦃ _ ⦄ from ?_
        by_cases c : (i != p.place) = true
        · simp only [c, if_true]
          have eo : one i.val = Parse.string := if_neg (by scalar_tac)
          simp only [bind_assoc]
          step with span_spec msg h b h2 as ⟨r, hr⟩
          cases e1 : Parse.string.run ((bytes msg.val).drop b.val) with
          | none =>
            rw [e1] at hr
            subst hr
            simp only [bind_tc_ok]
            step as ⟨w, hw⟩
            refine ⟨_, rfl, by simp [hw, h1], h2, ?_⟩
            rw [next, e0, Option.bind_some, eo, e1]; rfl
          | some y =>
            rw [e1] at hr
            obtain ⟨i1, j1, rfl, p1, p2, p3, p4⟩ := hr
            dsimp only
            step as ⟨w, hw⟩
            refine ⟨_, rfl, by simp [hw, h1], p2, ?_⟩
            rw [next, e0, Option.bind_some, eo, e1]
            exact ⟨rfl, p4, push h1 h4 hw p1 p2 p3⟩
        · simp only [c, Bool.false_eq_true, if_false]
          have eo : one i.val = pure [] := if_pos (by scalar_tac)
          simp only [bind_tc_ok]
          step as ⟨w, hw⟩
          refine ⟨_, rfl, by simp [hw, h1], h2, ?_⟩
          rw [next, e0, Option.bind_some, eo]
          exact ⟨rfl, rfl, push h1 h4 hw le_rfl (by simp) (by simp)⟩
    · rintro it it' ⟨v, b, c⟩ e hv
      simp only [session.spans_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  unfold session.spans
  step with loop as ⟨v, b, c, h1, h2, h3⟩
  have er : (poolOf p).replies = (List.range t.val).mapM one := by
    rw [Pool.replies, show (poolOf p).set.length = t.val by simp [poolOf, ht]]; rfl
  rw [er]
  cases e0 : ((List.range t.val).mapM one).run ((bytes msg.val).drop a.val) with
  | none =>
    rw [e0] at h3
    subst h3
    rw [all_none e0]
    exact (spec_ok _).2 rfl
  | some x =>
    obtain ⟨rs, s'⟩ := x
    rw [e0] at h3
    obtain ⟨rfl, rfl, h4⟩ := h3
    rw [all_some e0]
    simp only [if_true]
    split
    · rename_i c
      rw [if_pos (List.drop_eq_nil_of_le (by simp; scalar_tac))]
      exact (spec_ok _).2 ⟨h1, h4.1, h4.2⟩
    · rename_i c
      rw [if_neg (by rw [List.drop_eq_nil_iff]; simp; scalar_tac)]
      exact (spec_ok _).2 rfl

end Refine.Glaze
