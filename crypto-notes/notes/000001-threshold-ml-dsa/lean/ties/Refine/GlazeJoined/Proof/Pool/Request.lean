import Refine.GlazeJoined.Statement.PoolCalls
import Refine.GlazeJoined.Proof.Gates.Place
import Refine.GlazeJoined.Proof.Base.Hash
import Refine.MoulinUnaided.Proof.Driver
/-! # The request of src/pool.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeJoined.Pooled
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire (Wide partsOf branch_ok branch_err residual_err)
open Refine.Glaze (cshake stream digest draw_new_spec fill_spec back_val)
open Refine.MoulinUnaided.Prog.Pl (ite_spec array_at vec_at sub_is add_is mul_is ceil_is push_is nats_push nats_len)
open Refine.JoinedGates.Prog (PlacementIs new_spec)
variable [X : glaze_joined.Ext]

/-- The members rise and lie below 128 and below n. -/
theorem Asked.members_spec (v : alloc.vec.Vec Usize) (n : Usize) (b : Bool) : pool.Request.placement_loop ⟨0#usize, v.len⟩ n v b ⦃ x =>
    x = true ↔ b = true ∧ (nats v.val).IsChain (· < ·) ∧ ∀ i ∈ nats v.val, i < 128 ∧ i < n.val ⦄ := by
  let Q (k : ℕ) : Prop := (v.val[k]!.val < 128 ∧ v.val[k]!.val < n.val) ∧ (k = 0 ∨ v.val[k - 1]!.val < v.val[k]!.val)
  unfold pool.Request.placement_loop
  refine index_loop _ (fun k (x : Bool) => x = true ↔ b = true ∧ ∀ j < k, Q j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' x hk e hx
    have hk : k.val < v.val.length := by simpa using hk
    simp only [pool.Request.placement_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vec_at v hk) fun a ea => ?_
    subst ea
    refine spec_bind (Pₘ := fun y : Span × Bool => y.1 = it' ∧ (y.2 = true ↔ Q k.val)) (ite_spec (fun c => spec_bind (vec_at v hk) ?_)
      fun c => (spec_ok _).2 ⟨rfl, nofun, fun h => absurd h.1.1 c⟩) ?_
    · rintro _ rfl
      refine ite_spec (fun d => spec_bind (Pₘ := fun z : Bool => z = true ↔ k.val = 0 ∨ v.val[k.val - 1]!.val < v.val[k.val]!.val) (ite_spec
        (fun c => (spec_ok _).2 (by simp [c])) fun c => ?_) fun z hz => (spec_ok _).2 ⟨rfl, hz.trans (and_iff_right ⟨c, d⟩).symm⟩)
        fun d => (spec_ok _).2 ⟨rfl, nofun, fun h => absurd h.1.2 d⟩
      have c : k.val ≠ 0 := fun d => c (UScalar.eq_of_val_eq d)
      refine spec_bind (sub_is (n := k.val - 1) (by simp; omega)) fun j hj => spec_bind (vec_at v (by omega)) fun s es => ?_
      refine spec_bind (vec_at v hk) fun t et => (spec_ok _).2 ?_
      rw [es, et, hj]; simp [c]
    · rintro ⟨_, y⟩ ⟨rfl, hy⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [Bool.and_eq_true, hx, hy, Nat.forall_lt_succ_right, and_assoc]⟩
  · intro it it' x e hx
    simp only [pool.Request.placement_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, hx.trans (and_congr_right fun _ => ?_)⟩
    have at' (j) (hj : j < (nats v.val).length) : (nats v.val)[j] = v.val[j]!.val := by
      rw [getElem!_pos v.val j (by simpa [nats] using hj)]; simp [nats]
    have len : (alloc.vec.Vec.len v).val = (nats v.val).length := by simp [nats]
    rw [len, List.isChain_iff_getElem, List.forall_mem_iff_forall_getElem]
    refine ⟨fun h => ⟨fun j hj => ?_, fun j hj => at' j hj ▸ (h j hj).1⟩, fun h j hj => ⟨at' j hj ▸ h.2 j hj, ?_⟩⟩
    · rw [at', at']; simpa using (h (j + 1) hj).2
    · rcases j with _ | j
      · exact .inl rfl
      · have := h.1 j hj
        rw [at', at'] at this; exact .inr this
variable (w : Wide) {q : pool.Request}
omit X in
theorem Asked.kinds (f : pool.Family) : pool.Family.Insts.CoreCmpPartialEqFamily.eq f .Kinds = ok (decide (f = .Kinds)) := by
  cases f <;> simp [pool.Family.Insts.CoreCmpPartialEqFamily.eq, read_discriminant, pool.Family.read_discriminant]
/-- The tests before the layout. -/
def Asked.Fits (a : Ask) : Prop := 2 ≤ a.set.length ∧ a.set.length = a.signers ∧ a.blocks ≤ 2 ^ 16 ∧ a.per ≤ 2 ^ 10 ∧ 2 ≤ a.T ∧ a.T ≤ a.set.length ∧
  a.set.IsChain (· < ·) ∧ (∀ i ∈ a.set, i < 128 ∧ i < a.parties) ∧ a.chain ≤ 23
theorem Asked.head (q : pool.Request) : (¬ Asked.Fits (askOf q) → q.placement = ok (.Err .Task)) ∧
    (Asked.Fits (askOf q) → q.family = .Kinds → q.placement = do
      let G ← listing.Setting.quartets q.setting
      let o ← place.Placement.new G q.chain q.comb
      ok (o.elim (.Err .Task) fun p => .Ok (.Kinds p))) ∧ ∀ pl, q.placement = ok (.Ok (.Kinds pl)) → q.family = .Kinds := by
  have bits : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp [*]
  obtain ⟨m, em, hm⟩ := spec_imp_exists (show pool.MOST_BLOCKS ⦃ m => m.val = 2 ^ 16 ⦄ by
    unfold pool.MOST_BLOCKS; step as ⟨m, hm⟩; rw [hm]; cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *])
  obtain ⟨l, el, hl⟩ := spec_imp_exists (show pool.LONGEST ⦃ l => l.val[0]!.val = 23 ∧ l.val[1]!.val = 2 ^ 10 ⦄ by
    unfold pool.LONGEST; step as ⟨m, hm⟩; refine ⟨rfl, hm.trans ?_⟩; cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *])
  obtain ⟨_, e0, rfl⟩ := spec_imp_exists (array_at l (i := 0#usize) (by decide))
  obtain ⟨_, e1, rfl⟩ := spec_imp_exists (array_at l (i := 1#usize) (by decide))
  obtain ⟨tr, tree⟩ : ∃ b, pool.Family.Insts.CoreCmpPartialEqFamily.eq q.family .Tree = ok b := ⟨_, rfl⟩
  have pull (c : Prop) [Decidable c] (x : Bool) : (if c then ok x else ok false : Result Bool) = ok (decide c && x) := by split_ifs <;> simp [*]
  unfold pool.Request.placement
  simp only [em, el, e0, e1, bind_tc_ok, pull]
  generalize hb : ((_ && _ : Bool) && _ : Bool) = b
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (Asked.members_spec q.setting.set q.parties b)
  have hx : x = true ↔ Asked.Fits (askOf q) := by
    rw [hx, ← hb]
    simp only [Asked.Fits, askOf, Bool.and_eq_true, decide_eq_true_eq, nats, List.length_map]
    constructor <;> intro h <;> simp only [h, and_true, true_and] <;> scalar_tac
  rw [ex, bind_tc_ok]
  cases x
  · simp only [Wire.check_eq, branch_err, residual_err, bind_tc_ok, Bool.false_eq_true, if_false]
    exact ⟨fun _ => trivial, fun f => absurd (hx.2 f) nofun, fun _ h => nomatch Result.ok_injective h⟩
  simp only [Wire.check_eq, branch_ok, bind_tc_ok, if_true, tree, Asked.kinds, decide_eq_true_eq]
  refine ⟨fun f => absurd (hx.1 rfl) f, fun _ f => ?_, fun pl h => by_contra fun c => ?_⟩
  · simp only [f, if_true]
    exact congrArg _ (funext fun G => congrArg _ (funext fun o => by cases o <;> simp [core.option.Option.ok_or, branch_ok, branch_err, residual_err]))
  have step {α : Type} {x : Result α} {f : α → Result (core.result.Result pool.Plan error.Abort)} (h : (x >>= f) = ok (.Ok (.Kinds pl))) :
      ∃ a, f a = ok (.Ok (.Kinds pl)) := by
    cases x
    · exact ⟨_, by simpa using h⟩
    all_goals simp at h
  simp only [c, if_false] at h
  obtain ⟨_, h⟩ := step h
  obtain ⟨_, h⟩ := step h
  obtain ⟨_ | _, h⟩ := step h <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok, Bool.false_eq_true, if_false, if_true] at h
  · cases Result.ok_injective h
  obtain ⟨_ | _, h⟩ := step h <;> simp only [core.option.Option.ok_or, branch_ok, branch_err, residual_err, bind_tc_ok] at h
  · cases Result.ok_injective h
  obtain ⟨_ | _, h⟩ := step h <;> simp only [core.option.Option.ok_or, branch_ok, branch_err, residual_err, bind_tc_ok] at h <;> cases Result.ok_injective h
include w
theorem placement_spec (q : pool.Request) (hf : q.family = .Kinds) : if (askOf q).Placed then ∃ pl G, q.placement = ok (.Ok (.Kinds pl)) ∧
    G.val = (askOf q).quartets ∧ place.Placement.new G q.chain q.comb = ok (some pl) ∧ PlacementIs (askOf q).model pl else q.placement = ok (.Err .Task) := by
  obtain ⟨no, e, -⟩ := Asked.head q
  by_cases f : Asked.Fits (askOf q)
  swap
  · rw [if_neg fun c : (askOf q).Placed => f ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1, c.2.2.2.2.2.2.2.1,
      c.2.2.2.2.2.2.2.2.1.2.2.1⟩, no f]
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := id f
  obtain ⟨G, eG, hG⟩ := spec_imp_exists (show listing.Setting.quartets q.setting ⦃ G => G.val = (askOf q).quartets ⦄ from
    spec_bind (mul_is rfl ((Nat.mul_le_mul f3 f4).trans_lt (by norm_num))) fun i hi => spec_mono (ceil_is (d := 4) rfl (by decide)) fun _ h => by rw [h, hi]; rfl)
  obtain ⟨o, eo, h1, h2⟩ := spec_imp_exists (JoinedGates.Prog.places w G q.chain q.comb q.far.val f9)
  obtain ⟨o', eo', -, h3⟩ := spec_imp_exists (new_spec w G q.chain q.comb q.far.val)
  obtain rfl : o = o' := Result.ok_injective (eo.symm.trans eo')
  rw [hG] at h1 h3
  rw [e f hf, eG, bind_tc_ok, eo, bind_tc_ok]
  split_ifs with c
  · obtain ⟨pl, rfl⟩ := Option.isSome_iff_exists.1 (h1.2 c.2.2.2.2.2.2.2.2)
    exact ⟨pl, G, rfl, hG, eo, h3 _ rfl⟩
  · cases o
    · rfl
    · exact absurd ⟨f1, f2, f3, f4, f5, f6, f7, f8, h1.1 rfl⟩ c
theorem placed {pl} (h : q.placement = ok (.Ok (.Kinds pl))) : (askOf q).Placed ∧ PlacementIs (askOf q).model pl ∧
    ∃ G, G.val = (askOf q).quartets ∧ place.Placement.new G q.chain q.comb = ok (some pl) := by
  have := placement_spec w q ((Asked.head q).2.2 _ h)
  split_ifs at this with c
  · obtain ⟨pl', G, e, a, b, r⟩ := this
    cases Result.ok_injective (e.symm.trans h)
    exact ⟨c, r, G, a, b⟩
  · cases Result.ok_injective (this.symm.trans h)
theorem seed_spec (q : pool.Request) : q.seed ⦃ s => bytes s.val = (askOf q).seed cshake ⦄ := by
  unfold pool.Request.seed
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec_bind (draw_new_spec (named _ (by simp)) _ (by simp)) fun d hd => spec_bind (fill_spec d _ hd) fun ⟨_, y⟩ ⟨g1, g2, _⟩ => (spec_ok _).2 ?_
  rw [back_val (N := 64#usize) _ y (by simpa using g1), g2]
  simp [parts, Glaze.digest, Ask.seed, askOf]
theorem task_spec (h : (askOf q).Placed) (pl) :
    q.task (.Kinds pl) ⦃ t => partsOf t = (askOf q).task cshake ∧ t.kind = .Batch ∧ nats t.signers.val = (askOf q).indices ⦄ := by
  have big := usize_big
  have inside := h.2.2.2.2.2.2.2.1
  have low (i) (hi : i < q.setting.set.val.length) : q.setting.set.val[i]!.val < 128 :=
    (inside _ (List.mem_map_of_mem (by rw [getElem!_pos q.setting.set.val i hi]; exact List.getElem_mem hi))).1
  have len : q.setting.set.val.length ≤ 128 := by
    have := ((List.isChain_iff_pairwise.1 h.2.2.2.2.2.2.1).nodup.subperm (l₂ := List.range 128) fun i hi => List.mem_range.2 (inside i hi).1).length_le
    simpa [askOf, nats] using this
  unfold pool.Request.task
  simp only [Std.lift, bind_tc_ok]
  generalize hc : (Std.Array.make 4#usize _ _ : Std.Array U32 4#usize) = c
  refine spec_bind (Pₘ := fun v => bytes v.val = (c.val.map (·.val)).flatMap (le 4) ∧ v.val.length = 16) ?_ fun v hv => ?_
  · unfold pool.Request.task_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = ((c.val.take k).map (·.val)).flatMap (le 4) ∧ v.val.length = 4 * k) _ _ _ _ (by simp)
      ⟨rfl, rfl⟩ (fun k it it' v hk e hv => ?_) fun it it' v e hv => ?_ <;> simp only [pool.Request.task_loop0.body, e, bind_tc_ok, Std.lift]
    · have hk : k.val < 4 := by simpa using hk
      step as ⟨x, hx⟩
      step as ⟨u, hu⟩
      refine ⟨_, rfl, ?_, by simp [hu, hv.2]; omega⟩
      rw [hu, bytes_append, hv.1, to_slice_val, u32_to_le, List.take_succ_eq_append_getElem (by simpa using hk), List.map_append, List.flatMap_append, hx]
      simp
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.take_of_length_le (by simp)] at hv; exact ⟨hv.1, by simpa using hv.2⟩⟩
  have counts : (c.val.map (·.val)).flatMap (le 4) = [(askOf q).blocks, (askOf q).per, (askOf q).chain, (askOf q).comb].flatMap (le 4) := by
    have one (x : Usize) : le 4 (UScalar.cast .U32 x).val = le 4 x.val := by rw [← four_bytes, u32_to_le]
    rw [← hc]; simp only [Std.Array.make, Array.from_val, List.map_cons, List.map_nil, List.flatMap_cons, one, askOf]
  refine spec_bind (draw_new_spec (named _ (by simp)) _ (by simp [hv.2])) fun d hd => ?_
  simp only [Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec_bind (fill_spec d _ hd) fun ⟨_, y⟩ ⟨g1, g2, _⟩ => ?_
  have l64 : y.val.length = 64 := by simpa using g1
  refine spec_bind (Pₘ := fun s => nats s.val = (List.range q.setting.set.val.length).map fun i => q.setting.set.val[i]!.val + 1) ?_ fun s hs => ?_
  · unfold pool.Request.task_loop1
    refine index_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = (List.range k).map fun i => q.setting.set.val[i]!.val + 1) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' s hk e hs
      have hk : k.val < q.setting.set.val.length := by simpa using hk
      have := low _ hk
      simp only [pool.Request.task_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
      refine spec_bind (vec_at _ hk) fun a ea => spec_bind (add_is (n := a.val + 1) rfl (by rw [ea]; omega)) fun b hb => ?_
      refine spec_bind (push_is _ _ (by rw [nats_len hs]; omega)) fun s' e' => (spec_ok _).2 ⟨_, rfl, e' ▸ nats_push hs ?_⟩
      rw [UScalar.cast_val_eq, hb, ea]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 8 by omega)
    · intro it it' s e hs
      simp only [pool.Request.task_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
  have e : nats s.val = (askOf q).indices := hs.trans (List.ext_getElem (by simp [Ask.indices, askOf, nats]) fun i h1 _ => by
    have hi : i < q.setting.set.val.length := by simpa using h1
    simp [Ask.indices, askOf, nats, hi])
  have ls : s.val.length = (askOf q).set.length := by simpa [nats, Ask.indices] using congrArg List.length e
  have nm : bytes pool.DESIGN.val = Wire.ascii "glaze/jn" := by unfold pool.DESIGN; decide
  refine (spec_ok _).2 ⟨?_, rfl, e⟩
  simp only [partsOf, Ask.task, nm, e, ls, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, List.append_nil,
    back_val (N := 64#usize) _ y l64, g2, ← counts, ← hv.1]
  simp [parts, Glaze.digest, askOf, Glaze.eight, u64_to_le, funext₂ Wire.le_eq]
omit w in
theorem requests' : Requests := fun w => by
  refine ⟨fun g A Φ set blocks hg => ?_, fun r => ?_, fun q hf => ?_⟩
  · obtain ⟨p1, p2⟩ := hg.row.2
    have k (x : U8) (hx : x.val ≠ 1) : g.row.form.kind ≠ x := fun e => hx (e ▸ p1)
    unfold pool.Request.new pool.Request.of form.Form.secret form.Form.tossed
    simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, if_neg (k form.BOUND (by unfold form.BOUND; decide)),
      if_neg (k form.LATE (by unfold form.LATE; decide)), k form.TOSSED (by unfold form.TOSSED; decide), decide_false]
    refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize set fun _ _ => rfl) fun v hv => ?_
    refine spec_bind (Pₘ := fun s : Usize => s.val = secretOf g.row.form) (ite_spec (fun c => (spec_ok _).2 (if_pos (congrArg UScalar.val c)).symm)
      fun c => (spec_ok _).2 (if_neg fun d => c (UScalar.eq_of_val_eq d)).symm) fun s hs => (spec_ok _).2 ⟨⟨hg.follows.numbers.2, ?_, ?_, rfl, rfl, p1 ▸ by decide⟩, ?_⟩
    · rw [hs, secretOf]; split_ifs <;> omega
    · exact hg.follows.widened.2.2.2 ▸ Nat.mod_lt _ (by decide)
    · simp only [askOf, setting, hs, hv, hg.follows.widened.2.2.2]; rfl
  · unfold pool.Ready.public
    rw [Prog.Pl.clone_vec fun _ => rfl, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · have := placement_spec w q hf
    split_ifs at this ⊢
    · exact this.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
    · refine ⟨this, fun c => ?_, fun E I => ⟨?_, fun c K y n u => ?_⟩⟩
      · simp only [pool.Request.expand, this, branch_err, residual_err, bind_tc_ok]
      · simp only [pool.Pool.coordinator, this, branch_err, residual_err, bind_tc_ok]
      · obtain ⟨b, eb⟩ : ∃ b, form.Form.bare K.form = ok b := by unfold form.Form.bare form.Form.tossed; split_ifs <;> exact ⟨_, rfl⟩
        simp only [pool.Pool.party, pool.Pool.begin, keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref, eb, this, bind_tc_ok, Wire.check_eq]
        cases b <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok, Bool.false_eq_true, if_false, if_true]
end Refine.GlazeJoined.Pooled
