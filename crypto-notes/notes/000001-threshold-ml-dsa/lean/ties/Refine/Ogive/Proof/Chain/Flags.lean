import Refine.Ogive.Proof.Chain.Bodies
import Refine.Ogive.Proof.Chain.OnList
/-! # Flags -/
noncomputable section
namespace Refine.Ogive.Chain
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} (hX : Computes φ) {x : keeper.Keeper} {K : Keeper} (hx : IsKeeper x K) {xp : pool.Pool} {p : Pool}
  (hp : IsPool K.s.g.τ xp p) (pairs : K.s.g.τ.form ≠ .three) (link : Array U8 32#usize) (n : Usize) (room : K.lists.length < 16)
include hX hx hp pairs room
/-- The bodies, and the list that goes back. -/
theorem send_bodies {y l} (hl : Mid K.s.g.τ y l) (hn : l.done + n.val ≤ l.attempts.length) (load : K.load + l.attempts.length ≤ 1024)
    (head : alloc.vec.Vec U8) (small : head.val.length ≤ 64) : (do
      let (w, y') ← chain.bodies x.s.g xp link y n
      let out ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 head (alloc.vec.Vec.deref w)
      let v ← alloc.vec.Vec.push x.lists { y' with step := list.Step.Tested }
      ok ((core.result.Result.Ok out : Res _), ({ x with lists := v } : keeper.Keeper))) ⦃ r x' => Stepped x (.ok ({ K with lists := K.lists ++
        [{ (bodies φ K.s.g p (bytes link.val) l n.val).1 with last := .tested }] },
        bytes head.val ++ (bodies φ K.s.g p (bytes link.val) l n.val).2)) r x' ⦄ := by
  have big := usize_big
  have ll := hx.lists.1.length_eq
  refine spec_bind (bodies_spec hX hx.s.group hp hl pairs link n hn) ?_
  rintro ⟨w, y'⟩ ⟨h1, h2, h3⟩
  refine spec_bind (extend_spec _ _ (by rw [deref_val]; omega)) fun out ho => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v hv =>
    (spec_ok _).2 (Stepped.pass ?_ (hx.pushList h3 room load hv))
  rw [Same, ho, bytes_append, deref_val, h1]
omit hx hp pairs room in
theorem flags_spec {x K} (h : IsKeeper x K) (b : Slice U8) :
    chain.Keeper.flags x b ⦃ r x' => Moves IsKeeper Same (K.flags φ (bytes b.val)) r x' ⦄ := by
  unfold chain.Keeper.flags Keeper.flags
  refine on_list h b _ _ _ (by simp) (fun _ => rfl) (by simp) fun y l x' rest h16 hy hx' room load => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine spec_bind (pool_spec hx' _) fun r hr => ?_
  rw [hy.names.2.1] at hr
  rcases hr.cases with ⟨m, _, rfl, e, rfl⟩ | ⟨e, rfl, he⟩
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, he, step_err]; exact (spec_ok _).2 (Stepped.err ..)
  simp only [branch_ok, bind_tc_ok, e, step_ok, bytes_length, lift]
  refine spec_bind (pools_index hx' m (Keeper.pool_ok e).1) fun xp ⟨hp, _⟩ => ?_
  dsimp only at hp
  generalize K.pools[m.val]! = p at hp ⊢
  have hlk := hp.link
  split
  next c => rw [← hlk.1, c]; exact (spec_ok _).2 (Stepped.err _ .Refused)
  next link c =>
    have pairs : K.s.g.τ.form ≠ .three := fun k => by have := hlk.1.trans (hlk.2 k); simp [c] at this
    have exp : { xp with link := some link } = xp := by rw [← c]
    rw [← hlk.1, c, exp, step_eq, hy.names.2.2.2.2.2.2]
    simp only [Option.map_some, must, step_ok, bind_tc_ok, show last .Listed = .listed from rfl]
    have bad (k : ¬ b.val.length = if l.last = .listed then 82 else 18) {α : Type} {g : Unit → Step α} :
        (need (b.val.length = if l.last = .listed then 82 else 18) .malformed >>= g) = .error (why .Malformed) := by rw [need_neg k]; rfl
    refine spec_bind (reader_new _) fun r0 h0 => spec_bind (skip_ok h0 b 16#usize (by simpa using h16)) ?_
    rintro ⟨_, r1⟩ ⟨⟨_, rfl, -⟩, h1⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    replace h1 : At r1 16 .Malformed := h1
    by_cases c17 : 16 + 1 ≤ b.length
    swap
    · rw [byte_err h1 b h16 c17, bad (by simp only [Slice.length] at c17; split_ifs <;> omega)]
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (Stepped.err ..)
    refine spec_bind (byte_ok h1 b c17) ?_
    rintro ⟨_, r2⟩ ⟨⟨a, rfl, ha⟩, h2⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    by_cases c18 : 16 + 1 + 1 ≤ b.length
    swap
    · rw [byte_err h2 b c17 c18, bad (by simp only [Slice.length] at c18; split_ifs <;> omega)]
      simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (Stepped.err ..)
    refine spec_bind (byte_ok h2 b c18) ?_
    rintro ⟨_, r3⟩ ⟨⟨n8, rfl, hn⟩, h3⟩
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    have ea : (core.convert.num.FromUsizeU8.from a).val = num (bytes b.val) 16 1 := by rw [← ha]; simp
    have en : (core.convert.num.FromUsizeU8.from n8).val = num (bytes b.val) 17 1 := by rw [← hn]; simp
    generalize core.convert.num.FromUsizeU8.from a = fr at ea ⊢
    generalize core.convert.num.FromUsizeU8.from n8 = n at en ⊢
    rw [← ea, ← en]
    have la := hy.attempts.1.length_eq
    obtain ⟨ed, dn⟩ := hy.done
    have es := hy.slots.1
    -- The tests of from and n, before a step that both branches share.
    have tests {next : Result (Res (alloc.vec.Vec U8) × keeper.Keeper)} {s : Step (Keeper × Bytes)}
        (k : l.done + n.val ≤ l.attempts.length → next ⦃ r x'' => Stepped x' s r x'' ⦄) : (do
          let left ← y.attempts.len - y.done
          if fr != y.done then ok (.Err .Refused, x') else if n < 1#usize then ok (.Err .Refused, x') else
          if n > left then ok (.Err .Refused, x') else
          if y.slots > 0#usize then if n != y.attempts.len then ok (.Err .Refused, x') else next else next) ⦃ r x'' =>
        Stepped x' (need (fr.val = l.done ∧ 1 ≤ n.val ∧ l.done + n.val ≤ l.attempts.length ∧ (0 < l.slots → n.val = l.attempts.length))
          .refused >>= fun _ => s) r x'' ⦄ := by
      step as ⟨left, hleft⟩
      have no (c : ¬ (fr.val = l.done ∧ 1 ≤ n.val ∧ l.done + n.val ≤ l.attempts.length ∧ (0 < l.slots → n.val = l.attempts.length))) :
          ok ((.Err .Refused : Res (alloc.vec.Vec U8)), x') ⦃ r x'' => Stepped x' (need (fr.val = l.done ∧ 1 ≤ n.val ∧
            l.done + n.val ≤ l.attempts.length ∧ (0 < l.slots → n.val = l.attempts.length)) .refused >>= fun _ => s) r x'' ⦄ := by
        rw [need_neg c]; exact (spec_ok _).2 (Stepped.err _ .Refused)
      split_ifs with c1 c2 c3 c4 c5
      · exact no fun h => by scalar_tac
      · exact no fun h => by scalar_tac
      · exact no fun h => by scalar_tac
      · exact no fun h => by have := h.2.2.2 (by scalar_tac); scalar_tac
      · rw [need_pos ⟨by scalar_tac, by scalar_tac, by scalar_tac, fun _ => by scalar_tac⟩]; exact k (by scalar_tac)
      · rw [need_pos ⟨by scalar_tac, by scalar_tac, by scalar_tac, fun _ => by scalar_tac⟩]; exact k (by scalar_tac)
    by_cases first : l.last = .listed
    · simp only [first, decide_true, if_true] at bad ⊢
      by_cases c82 : 16 + 1 + 1 + (64#usize).val ≤ b.length
      swap
      · rw [take_err h3 b _ c18 c82, bad (by simp at c82; omega)]
        simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (Stepped.err ..)
      refine spec_bind (take_ok h3 b _ c82) ?_
      rintro ⟨_, r4⟩ ⟨⟨coin, rfl, hc⟩, h4⟩
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, done_eq h4]
      by_cases c : 16 + 1 + 1 + (64#usize).val = b.length
      swap
      · rw [if_neg c, bad (by simp at c; omega)]
        simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (Stepped.err ..)
      rw [if_pos c]
      replace c : b.val.length = 82 := by simp at c; omega
      have ec : (bytes b.val).drop 18 = bytes coin.val := by
        rw [hc, bytes_part, part, List.take_of_length_le (by simp; omega)]
      simp only [branch_ok, bind_tc_ok, need_pos c, step_ok, ec]
      refine tests fun k => spec_bind (open_chain_spec hX hx'.s.group hp pairs link hy first coin
        (by rw [hc, part_length _ (by simp; omega)]; rfl)) ?_
      rintro ⟨r, y₁⟩ hr
      rcases Gave.cases hr with ⟨v, z, rfl, e, h1, h2, h3, h4, h5⟩ | ⟨e, rfl, he⟩
      · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, e, step_ok, step_pure]
        rw [← show bytes v.val = z.2 from h1]
        exact send_bodies hX hx' hp pairs link n room h3 (by rw [h4, h5]; exact k) (by rw [h4]; exact load) v h2.le
      · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, he, step_err]
        exact (spec_ok _).2 (Stepped.err ..)
    · simp only [first, decide_false, Bool.false_eq_true, if_false] at bad ⊢
      refine spec_bind (take_ok h3 b _ (by simpa using c18)) ?_
      rintro ⟨_, r4⟩ ⟨⟨_, rfl, -⟩, h4⟩
      simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, done_eq h4]
      by_cases c : 16 + 1 + 1 + (0#usize).val = b.length
      swap
      · rw [if_neg c, bad (by simp at c; omega)]
        simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 (Stepped.err ..)
      rw [if_pos c]
      replace c : b.val.length = 18 := by simp at c; omega
      simp only [branch_ok, bind_tc_ok, need_pos c, step_ok, step_pure]
      have mid : Mid K.s.g.τ y l := ⟨⟨hy.names.1, hy.names.2.1, hy.names.2.2.1, hy.names.2.2.2.1, hy.names.2.2.2.2.1,
        hy.names.2.2.2.2.2.1, rfl⟩, hy.slots, hy.attempts, hy.done, ⟨hy.stage.1, hy.stage.2.1, by simp⟩, hy.chain,
        by simp, fun _ _ => hy.far.2.1 pairs first, hy.far.2.2⟩
      exact tests fun k => send_bodies hX hx' hp pairs link n room mid k load (alloc.vec.Vec.new U8) (by simp)
end Refine.Ogive.Chain
