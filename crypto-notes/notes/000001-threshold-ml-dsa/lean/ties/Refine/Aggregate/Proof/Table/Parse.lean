import Refine.Aggregate.Proof.Field.Wide
import Refine.Aggregate.Proof.Table.Loop
import Refine.Aggregate.Proof.Table.MathAcc
import Rust.AggregateVerify.Funs.SystemsSystem
open Aggregate.Reader aggregate_verify.systems

namespace Refine.Aggregate.Table
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop aggregate_verify
open Refine.Aggregate.Terms (ParseOk elWords accPoint accValue payloadOf)

@[step] theorem zeros_spec (w : Slice U64) :
    statement.zeros w ⦃ r => r = true ↔ ∀ x ∈ w.val, x = 0#u64 ⦄ := by
  obtain ⟨a, e⟩ := Rust.all_spec (A := core.iter.traits.iterator.IteratorSliceIter U64)
    (inst := statement.zeros.closure.Insts.CoreOpsFunctionFnMutTupleSharedU64Bool) (f := ())
    (p := fun x => decide (x = 0#u64)) (Rust.yields_slice_zero w) fun _ _ => rfl
  unfold statement.zeros core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all core.slice.Slice.iter
  simp [e]

theorem wds_getD (l : List U64) (i : ℕ) : (wds l).getD i 0 = wd l[i]! := by
  simp only [wds, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem!_eq_getElem?_getD]
  cases l[i]? <;> rfl

@[step] theorem element_spec (stmt : Slice U64) (start i : Usize) (hs : start.val = 32)
    (h : 36 + 4 * i.val ≤ stmt.val.length) :
    statement.element 4#usize stmt start i ⦃ e => toE4 e = e4 (elWords (wds stmt.val) i.val) ⦄ := by
  have hl := stmt.length_ineq
  unfold statement.element
  step as ⟨per, hper⟩
  have hper : per.val = 4 := by simpa using hper
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨f, hf⟩
  step as ⟨p, hp⟩
  have hp : p.val = 32 + 4 * i.val := by scalar_tac
  step as ⟨q, hq⟩
  step as ⟨s, h1, h2⟩
  refine spec_mono (E_join_spec s) fun e he => ?_
  have hq : q.val - p.val = 4 := by scalar_tac
  have get (l : ℕ) (hl : l < 4) : s.val[l]! = stmt.val[32 + 4 * i.val + l]! := by
    rw [h1, List.slice, hq, hp]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hl, List.getElem?_drop]
  rw [he.2, e4_apply, get 0 (by omega), get 1 (by omega), get 2 (by omega), get 3 (by omega)]
  simp only [elWords, wds_getD, wd_val]
  rfl

theorem padding_loop_spec (stmt : Slice U64) (per start m : Usize) (padded : Bool) (hp : per.val = 4)
    (hs : start.val = 32) (h : 32 + 16 * m.val ≤ stmt.val.length) :
    statement.parse_statement_loop0 4#usize ⟨0#usize, m⟩ stmt per start padded ⦃ r => r = padded ⦄ := by
  have hl := stmt.length_ineq
  unfold statement.parse_statement_loop0
  refine range_loop _ m.val (fun _ x => x = padded) _ _ _ rfl (by simp) rfl ?_ ?_
  · rintro i it it' x hi e rfl
    unfold statement.parse_statement_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    step as ⟨k, hk⟩
    step as ⟨s, h1, h2⟩
    step as ⟨z, hz⟩
    have : s.val = [] := List.eq_nil_of_length_eq_zero (by scalar_tac)
    simp [hz.2 (by simp [this])]
  · rintro it x e rfl
    unfold statement.parse_statement_loop0.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, rfl⟩

theorem point_loop_spec (stmt : Slice U64) (n start : Usize) (v : alloc.vec.Vec (field.E 4#usize))
    (hv : v.val = []) (hs : start.val = 32) (h : 36 + 4 * n.val ≤ stmt.val.length) :
    statement.parse_statement_loop1 ⟨0#usize, n⟩ stmt n start v ⦃ r =>
      r.val.map toE4 = accPoint e4 (wds stmt.val) n.val ⦄ := by
  have hl := stmt.length_ineq
  unfold statement.parse_statement_loop1
  refine range_loop _ n.val (fun i (x : alloc.vec.Vec (field.E 4#usize)) =>
    x.val.map toE4 = (List.range i).map fun k => e4 (elWords (wds stmt.val) (n.val - 1 - k)))
    _ _ _ rfl (by simp) (by simp [hv]) ?_ ?_
  · rintro i it it' x hi e hx
    have hlen : x.val.length = i.val := by simpa using congrArg List.length hx
    unfold statement.parse_statement_loop1.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, List.map_append, hx, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hc,
      show b.val = n.val - 1 - i.val by scalar_tac]
  · rintro it x e hx
    unfold statement.parse_statement_loop1.body
    dsimp only; rw [e]; simp only [bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hx, accPoint, ← List.map_reverse]
    apply List.ext_getElem <;> simp

theorem gap_zero (l : List U64) (hl : 32 ≤ l.length) :
    (∀ x ∈ (l.drop 23).take (32 - 23), x = 0#u64) ↔ ∀ i, 23 ≤ i → i < 32 → (wds l).getD i 0 = 0 := by
  have z (x : U64) : wd x = 0 ↔ x = 0#u64 := wd_inj (y := 0#u64)
  simp only [wds_getD, z]
  constructor
  · intro h i h1 h2
    refine h _ (List.mem_iff_getElem?.2 ⟨i - 23, ?_⟩)
    rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, show 23 + (i - 23) = i by omega,
      getElem!_pos l i (by omega), List.getElem?_eq_getElem]
  · intro h x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
    rw [List.getElem?_take] at hi
    split at hi
    · rw [List.getElem?_drop] at hi
      have := h (23 + i) (by omega) (by omega)
      rwa [List.getElem!_eq_getElem?_getD, hi] at this
    · cases hi

def Parsed (n : ℕ) (st : List Word) (P : Prop) : core.result.Result (statement.Statement 4#usize) base.Error → Prop
  | .Ok s => P ∧ (∃ p v, s.acc = some (p, v) ∧ p.val.map toE4 = accPoint e4 st n ∧ toE4 v = accValue e4 st n) ∧
      wds s.payload.val = payloadOf st n
  | .Err _ => ¬ P

set_option maxHeartbeats 600000 in
@[step] theorem parse_statement_spec (stmt : Slice U64) (hw n sl : Usize) (hhw : hw.val = 7) (hn : n.val ≤ 2 ^ 10) :
    statement.parse_statement 4#usize stmt hw (some n) sl ⦃ r =>
      Parsed n.val (wds stmt.val) (ParseOk sl.val n.val (wds stmt.val)) r ⦄ := by
  have hl := stmt.length_ineq
  unfold statement.parse_statement
  split
  · exact (spec_ok _).2 fun h => by have := h.1; scalar_tac
  have hsl : sl.val ≤ 30 := by scalar_tac
  have h32 : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨top, htop⟩
  have htop : top.val = 2 ^ sl.val := by
    have h1 : 2 ^ sl.val ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hsl
    rw [htop, Nat.shiftLeft_eq]
    simp only [one_mul]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  split
  · exact (spec_ok _).2 fun h => by have := h.2.1; simp only [wds_length] at this; scalar_tac
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 fun h => by have := h.2.2.2.1; simp only [wds_length] at this; scalar_tac
  step as ⟨w0, hw0⟩
  have h0 : (wds stmt.val).getD 0 0 = 1 ↔ w0 = 1#u64 := by
    rw [wds_getD, hw0, getElem!_pos stmt.val 0 (by scalar_tac)]
    exact wd_inj (y := 1#u64)
  rw [check_eq]
  by_cases e0 : w0 = 1#u64
  swap
  · simp only [e0, decide_false, Bool.false_eq_true, if_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 fun h => e0 (h0.1 h.2.2.1)
  rw [if_pos (decide_eq_true e0), bind_tc_ok]
  refine spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec ()) fun cf hcf => ?_
  subst hcf
  step as ⟨c, hc⟩
  step as ⟨p, hp⟩
  replace hp : p.val = 23 := by omega
  by_cases big : n > Slice.len stmt
  · rw [if_pos big]
    replace big : stmt.val.length < n.val := big
    exact (spec_ok _).2 fun h => by have := h.2.2.2.1; simp only [wds_length] at this; omega
  rw [if_neg big]
  clear big
  step as ⟨per, hper⟩
  have hper : per.val = 4 := by simpa using hper
  step as ⟨total, htotal⟩
  step as ⟨d, hd⟩
  have hd : d.val = 2 := by simpa [hp] using hd
  step as ⟨start, hstart⟩
  replace hstart : start.val = 32 := by omega
  step as ⟨blocks, hblocks⟩
  have hblocks : blocks.val = (n.val + 1 + 3) / 4 := by rw [hblocks, hper, htotal]; rfl
  step as ⟨f, hf⟩
  step as ⟨g, hg⟩
  step as ⟨last, hlast⟩
  step as ⟨f', hf'⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  step as ⟨stop, hstop⟩
  replace hstop : stop.val = 36 + 4 * n.val := by rw [hper] at hg; omega
  split
  · exact (spec_ok _).2 fun h => by have := h.2.2.2.1; simp only [wds_length] at this; scalar_tac
  have hlen : 36 + 4 * n.val ≤ stmt.val.length := by scalar_tac
  step as ⟨s, hs, hs'⟩
  step as ⟨padded, hpadded⟩
  step as ⟨m, hm⟩
  refine spec_bind (padding_loop_spec stmt per start m padded hper hstart (by omega)) fun r hr => ?_
  subst hr
  have hz : r = true ↔ ∀ i, 23 ≤ i → i < 32 → (wds stmt.val).getD i 0 = 0 := by
    rw [hpadded, hs, List.slice, hp, hstart]
    exact gap_zero _ (by omega)
  rw [check_eq]
  cases r
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 fun h => Bool.false_ne_true (hz.2 h.2.2.2.2)
  simp only [if_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  refine spec_bind (point_loop_spec stmt n start _ rfl hstart hlen) fun point hpoint => ?_
  step as ⟨v, hv⟩
  step as ⟨rest, hrest, hrest'⟩
  refine ⟨⟨hsl, by simp only [wds_length]; scalar_tac, h0.2 e0, by simpa using hlen, hz.1 rfl⟩,
    ⟨_, _, rfl, hpoint, hv⟩, ?_⟩
  simp only [hrest, hstop, payloadOf, wds, List.map_drop]

@[step] theorem parsed_spec (stmt : Slice U64) (n payload sl : Usize) (h0 : 0 < n.val) (hn : n.val ≤ 2 ^ 10) :
    system.parsed 4#usize stmt n payload sl ⦃ r => Parsed n.val (wds stmt.val)
      (ParseOk sl.val n.val (wds stmt.val) ∧ stmt.val.length = 36 + 4 * n.val + payload.val) r ⦄ := by
  unfold system.parsed shake.hw core.bool.Bool.then_some
  have hpos : n > 0#usize := by scalar_tac
  simp only [show ¬ (4#usize = 3#usize) by decide, if_false, bind_tc_ok, hpos, decide_true, if_true]
  refine spec_bind (parse_statement_spec stmt 7#usize n sl rfl hn) fun r hr => ?_
  cases r with
  | Err e =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 fun h => hr h.1
  | Ok s =>
    obtain ⟨h1, h2, h3⟩ := hr
    have hl := congrArg List.length h3
    have hle := h1.2.2.2.1
    simp only [wds_length, payloadOf, List.length_drop] at hl hle
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, check_eq]
    by_cases e : Slice.len s.payload = payload
    · simp only [e, decide_true, if_true, bind_tc_ok]
      exact (spec_ok _).2 ⟨⟨h1, by scalar_tac⟩, h2, h3⟩
    · simp only [e, decide_false, Bool.false_eq_true, if_false, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 fun h => e (by have := h.2; scalar_tac)

end Refine.Aggregate.Table
