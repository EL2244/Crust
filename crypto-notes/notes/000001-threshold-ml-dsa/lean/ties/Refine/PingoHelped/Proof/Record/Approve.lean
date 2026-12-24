import Refine.PingoHelped.Proof.Record.Places
import Refine.PingoHelped.Proof.Pieces
import Refine.PingoHelped.Proof.Covered
import Refine.Pingo.Proof.Keys.Load
/-! # A new store, and approval from outside -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (run_bind run_need run_orElse run_done run_take run_pure run_map Reading branch_ok branch_err residual_err)

theorem seed_of_spec (kid : Digest) (G : U64) (root : Digest) :
    key.seed_of kid G root ⦃ r => bytes r.val = hashed "pingo/key-sigma" (bytes kid.val ++ le 8 G.val ++ bytes root.val) 32 ⦄ := by
  unfold key.seed_of
  simp only [lift, bind_tc_ok]
  refine spec_bind (Refine.Pingo.Rp.head_of "pingo/key-sigma" _ (by decide) (by decide) (by decide)) fun y hy => ?_
  step with Mldsa.with_spec y _ hy as ⟨y1, h1⟩
  step with Mldsa.with_spec y1 _ h1 as ⟨y2, h2⟩
  step with Mldsa.with_spec y2 _ h2 as ⟨y3, h3⟩
  refine spec_mono (Mldsa.digest32_spec y3 h3) fun r hr => hr.trans ?_
  rw [List.append_assoc, List.append_assoc, ← Refine.Pingo.Four.cshake_eq _ (by decide), hashed, List.append_assoc]
  simp [u64_to_le]

theorem IsRecord.n {g x y} (h : IsRecord g x y) : g.d.row.n.val = x.row.N ∧ x.row.N ≤ 25 := ⟨h.row.1.N, h.plan.2.small.row.2.2.1⟩

theorem store_new_spec (hw : Words64) (g : alloc.sync.Arc key.Group) {x y} (h : IsRecord g.val x y) (i : Usize) (seeds : alloc.vec.Vec U8) :
    key.Store.new g i seeds ⦃ r => let k : Keyed := ⟨x, y.sid, y.salt, bytes g.val.kid.val, i.val, fun _ => []⟩
      if ¬ i.val < x.row.N then r = .Err .Refused else if seeds.length ≠ 32 * k.held.length then r = .Err .Malformed else
        ∃ s, r = .Ok s ∧ IsStore s y { k with seed := fun H => slice (bytes seeds.val) 32 (k.held.idxOf H) } ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, hs, -⟩ := listed hw g.val.plan x h.plan.1 h.plan.2
  obtain ⟨n1, n2⟩ := h.n
  obtain ⟨s1, s2, -⟩ := h.plan.2.small.seeded
  have m64 := hw.max
  unfold key.Store.new
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  split
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  have hi : i.val < x.row.N := by scalar_tac
  refine spec_bind hs ?_
  rintro _ ⟨all, rfl, ea⟩
  simp only [Refine.Pingo.branch_ok, bind_tc_ok]
  refine spec_bind (held_at h.plan.1 h.plan.2) fun room _ => ?_
  simp only [Refine.Pingo.branch_ok, bind_tc_ok, Refine.Pingo.Mem.space_eq]
  have la : all.val.length = x.seeded.length := by rw [← ea]; simp [nats]
  have l0 : key.Store.new_loop0 ⟨0#usize, all.len⟩ i (.with_capacity _ room) all ⦃ v => nats v.val = x.seeded.filter (·.testBit i.val) ⦄ := by
    unfold key.Store.new_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec U64) => nats v.val = (nats (all.val.take k)).filter (·.testBit i.val)) _ _ _ _ (by simp) (by simp [nats, alloc.vec.Vec.with_capacity]) ?_ ?_
    · intro m it it' v hm e hv
      have hm : m.val < all.val.length := by simpa using hm
      have lv : v.val.length ≤ m.val := by
        have := congrArg List.length hv
        have f := List.length_filter_le (·.testBit i.val) (nats (all.val.take m.val))
        simp only [nats, List.length_map, List.length_take] at this f
        omega
      simp only [key.Store.new_loop0.body, e, bind_tc_ok, lift]
      step as ⟨H, eH⟩
      step with Refine.Pingo.Sto.bit_spec H i (by omega) as ⟨b, hb⟩
      rw [List.take_succ_eq_append_getElem hm, nats_append, List.filter_append, ← hv, ← eH]
      split
      · rename_i c
        step as ⟨H', eH'⟩
        step as ⟨v1, e1⟩
        exact ⟨_, rfl, by rw [e1, nats_append, eH', ← eH]; simp [nats, hb.1 c]⟩
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, by simp [nats, mt hb.2 c]⟩
    · intro it it' v e hv
      simp only [key.Store.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by simpa [ea] using hv⟩
  step with l0 as ⟨held, eh⟩
  set k : Keyed := ⟨x, y.sid, y.salt, bytes g.val.kid.val, i.val, fun _ => []⟩ with hk
  have eh : nats held.val = k.held := eh
  have lh : held.val.length = k.held.length := by rw [← eh]; simp [nats]
  have lk : k.held.length ≤ 2 ^ 25 := (List.length_filter_le ..).trans s2
  step as ⟨n, en⟩
  split
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  have ls : seeds.val.length = 32 * k.held.length := by scalar_tac
  simp only [covered_eq h.plan.1 h.plan.2 hi held.deref (by rw [deref_val]; exact eh), bind_tc_ok, if_true, Refine.Pingo.branch_ok]
  set k' : Keyed := { k with seed := fun H => slice (bytes seeds.val) 32 (k.held.idxOf H) } with hk'
  obtain ⟨f1, f2⟩ := Refine.Pingo.Kg.flat_slices k.held (s1.filter _) (bytes seeds.val) (by simpa using ls)
  have sd : Seeded k' held.val seeds.val := ⟨eh, f1.symm, f2⟩
  have l1 : key.Store.new_loop1 ⟨0#usize, g.val.d.row.n⟩ i g held seeds (alloc.vec.Vec.with_capacity _ g.val.d.row.n) ⦃ v =>
      v.val.map (bytes ·.val) = (range x.row.N).map fun p => k'.sigma (2 ^ i.val ||| 2 ^ p) ⦄ := by
    unfold key.Store.new_loop1
    refine index_loop _ (fun n (v : alloc.vec.Vec (Std.Array U8 32#usize)) => v.val.map (bytes ·.val) = (range n).map fun p => k'.sigma (2 ^ i.val ||| 2 ^ p))
      _ _ _ _ (by simp) rfl ?_ ?_
    · intro j it it' v hj e hv
      have lv : v.val.length = j.val := by simpa using congrArg List.length hv
      simp only [key.Store.new_loop1.body, e, bind_tc_ok, lift, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step with shl_one i (by omega) as ⟨a, ea⟩
      step with shl_one j (by omega) as ⟨b, eb⟩
      have ep : (a ||| b).val = 2 ^ i.val ||| 2 ^ j.val := by rw [UScalar.val_or, ea, eb]
      step with root_spec k' g.val.sid (a ||| b) held.deref seeds.deref h.names.1 (by rw [deref_val, deref_val]; exact sd)
        (by rw [ep]; simp [hk', hk]) as ⟨r, er⟩
      step with seed_of_spec g.val.kid (a ||| b) r.val as ⟨t, et⟩
      step as ⟨v1, e1⟩
      exact ⟨_, rfl, by rw [e1, List.range_succ, List.map_append, List.map_append, hv, List.map_singleton, List.map_singleton, et, er, ep]; rfl⟩
    · intro it it' v e hv
      simp only [key.Store.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, n1 ▸ hv⟩
  step with l1 as ⟨v, ev⟩
  rw [if_neg (not_not.2 ls)]
  exact ⟨_, rfl, ⟨h, rfl, rfl, rfl⟩, ⟨rfl, hi⟩, sd, ev⟩

theorem approves : Approves := by
  intro hw s y k m a h
  obtain ⟨hr, -, -, ek⟩ := h.group
  obtain ⟨-, hall, -, -, hopen, -⟩ := listed hw s.group.val.plan k.x hr.plan.1 hr.plan.2
  obtain ⟨n1, n2⟩ := hr.n
  obtain ⟨p1, p2⟩ := h.party
  have pf := hr.plan.1.2.2.2.2.2
  have m64 := hw.max
  have err (e : Abort) : Runs (ok (.Err e : core.result.Result (alloc.vec.Vec U8) Abort)) (some (.error e : Except Abort (Bytes × Bytes)))
    (Res fun r z => bytes r.val = z.1) := Runs.ok rfl
  have n8 (u v) := ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq u v)
  unfold key.Store.approve Keyed.approve rows.Plan.impl.forms
  refine Runs.step ?_; step with Refine.Pingo.reader_new_spec m as ⟨r, _, h0⟩
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Refine.Pingo.Nm.full_index, n8, hopen, Array.val_to_slice, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i c; rw [if_neg fun z => c (bytes_inj.1 (z.trans hr.did.symm))]; exact err _
  rename_i c0
  rw [if_pos (show bytes a.did.val = y.did by rw [not_not.1 c0]; exact hr.did)]
  split
  · rename_i c; rw [if_neg fun z => c (bytes_inj.1 (z.1.trans ek))]; exact err _
  rename_i c1
  split
  · rw [if_neg fun z => by have := z.2.1; scalar_tac]; exact err _
  rename_i c2
  split
  swap
  · rename_i c; rw [if_neg fun z => c z.2.2.1]; exact err _
  rename_i c3
  split
  · rw [if_neg fun z => by have := z.2.2.2; scalar_tac]; exact err _
  rw [if_pos ⟨by rw [ek, not_not.1 c1], by scalar_tac, c3, by scalar_tac⟩]
  have rd := read_group_reads h0
  unfold Reading at rd
  rw [run_map] at rd
  dsimp only
  rcases e8 : (take 8 (bytes m.val)).run with _ | e | ⟨b, t⟩ <;> rw [e8] at rd
  · rw [run_take] at e8; cases e8
  · refine Runs.step (spec_mono rd ?_)
    rintro ⟨_ | e', r'⟩ ⟨-, q⟩
    · exact q.elim
    · cases (show e' = e from q); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact err _
  refine Runs.step (spec_mono rd ?_)
  rintro ⟨V | e', r'⟩ ⟨-, q⟩
  swap; · exact q.elim
  obtain ⟨eV, l⟩ : V.val = number b ∧ Left r' t := q
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, run_bind, run_done, ← eV]
  refine Runs.step ?_; step with Refine.Pingo.done_spec l as ⟨d, hd⟩
  subst hd
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact err _
  simp only [branch_ok, bind_tc_ok, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  split
  · rw [if_neg fun z => z.1 (by scalar_tac)]; exact err _
  rename_i c5
  refine Runs.step ?_; step with hall as ⟨w, ew⟩
  simp only [lift, bind_tc_ok, bne_iff_ne, ne_eq, Rc.andnot_zero, ew, ← Rc.sub_iff]
  split
  · rename_i c; rw [if_neg fun z => c z.2.1]; exact err _
  rename_i c6
  refine Runs.step ?_; step with Refine.Pingo.Sto.bit_spec V s.party (by omega) as ⟨u, hu⟩
  rw [p1] at hu
  split
  · rename_i c; rw [if_neg fun z => z.2.2 (hu.1 c)]; exact err _
  rename_i c7
  rw [if_pos ⟨by scalar_tac, not_not.1 c6, mt hu.2 c7⟩]
  refine Runs.step ?_; step with mu_spec' s.group.val.public.tr a.ctx.deref a.message.deref as ⟨o, ho⟩
  rw [deref_val, deref_val, hr.key.2.2.2.2.1] at ho
  simp only [run_bind, run_orElse, ← ho, Option.bind_eq_bind, Option.bind_some]
  rcases o with _ | mu
  · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact err _
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.map_some, Option.elim, run_pure]
  refine Runs.some ?_
  step with Refine.Pingo.Sto.count_spec V as ⟨c, ec⟩
  have : (UScalar.cast .Usize c).val ≤ 64 := by
    rw [UScalar.cast_val_eq]; exact (Nat.mod_le ..).trans (ec ▸ (List.length_filter_le ..).trans (by simp))
  step as ⟨z, ez⟩
  have ll : s.links.val.length = k.x.row.N := by simpa using congrArg List.length h.links
  have lp : key.Store.approve_loop s ⟨0#usize, s.group.val.d.row.n⟩ s.links s.group V mu (alloc.vec.Vec.with_capacity U8 z) ⦃ v => bytes v.val =
      ((range k.x.row.N).filter V.val.testBit).flatMap fun p => approvalKey (k.sigma (2 ^ k.i ||| 2 ^ p)) k.kid (bytes mu.val) k.i p ⦄ := by
    unfold key.Store.approve_loop
    refine index_loop _ (fun n (v : alloc.vec.Vec U8) => v.val.length ≤ 32 * n ∧ bytes v.val =
      ((range n).filter V.val.testBit).flatMap fun p => approvalKey (k.sigma (2 ^ k.i ||| 2 ^ p)) k.kid (bytes mu.val) k.i p) _ _ _ _ (by simp)
      ⟨Nat.le_refl 0, rfl⟩ ?_ ?_
    · rintro j it it' v hj e ⟨lv, hv⟩
      simp only [key.Store.approve_loop.body, e, bind_tc_ok, lift, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
      step with Refine.Pingo.Sto.bit_spec V j (by omega) as ⟨b, hb⟩
      rw [List.range_succ, List.filter_append, List.flatMap_append, ← hv]
      split
      · rename_i c
        step as ⟨t, et⟩
        have : bytes t.val = k.sigma (2 ^ k.i ||| 2 ^ j.val) := by
          have := List.getElem_of_eq h.links (i := j.val) (by simp; omega)
          simpa [et] using this
        step with approval_spec hw t s.group.val.kid mu s.party j as ⟨q, eq⟩
        step as ⟨v1, e1⟩
        exact ⟨_, rfl, by simp [e1]; omega, by rw [e1, bytes_append]; simp [hb.1 c, eq, this, ek, p1]⟩
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [mt hb.2 c]⟩
    · rintro it it' v e ⟨-, hv⟩
      simp only [key.Store.approve_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, n1 ▸ hv⟩
  step with lp as ⟨v, ev⟩
  have : members V.val = (range k.x.row.N).filter V.val.testBit :=
    Rc.rising_ext (List.pairwise_lt_range.filter _) (List.pairwise_lt_range.filter _) fun i => by
      simp only [members, List.mem_filter, List.mem_range]
      exact and_congr_left fun c => ⟨fun _ => (Rc.all_bit _ _).1 ((Rc.sub_iff _ _).1 (not_not.1 c6) i c), fun _ => by omega⟩
  show bytes v.val = _
  rw [ev, this]

end Refine.PingoHelped
