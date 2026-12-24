import Refine.GlazeLevers.Proof.Pool.Fill
import Refine.GlazeSamples.Proof.Pool
/-! # Requests, tasks and fields -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLevers.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store Sends
open GlazeLasting.Pool hiding Ask Run Next RequestIs TaskIs Requests Reads RunIs NextIs Starts Laws Fns Seat Drawn Went Sits Took
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs Runs.step Runs.bind Runs.map Runs.some)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb readMod residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open GlazeSamples.Pool (plain_eq)
open MoulinUnaided.Wire (One encode partsOf leftEncode routeOf)

theorem members_spec (v : Slice Usize) (n : Usize) (b : Bool) : pool.Request.new_loop ⟨0#usize, v.len⟩ v n b ⦃ x =>
    x = true ↔ b = true ∧ (nats v.val).Pairwise (· < ·) ∧ ∀ i ∈ nats v.val, i < n.val ⦄ := by
  let Q (k : ℕ) : Prop := v.val[k]!.val < n.val ∧ (k = 0 ∨ v.val[k - 1]!.val < v.val[k]!.val)
  unfold pool.Request.new_loop
  refine index_loop _ (fun k (x : Bool) => x = true ↔ b = true ∧ ∀ j < k, Q j) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' x hk e hx
    have hk : k.val < v.val.length := by simpa using hk
    simp only [pool.Request.new_loop.body, e, plumb, MoulinUnaided.Wire.slice_at v hk]
    refine spec_bind (Pₘ := fun y : Span × Bool => y.1 = it' ∧ (y.2 = true ↔ Q k.val)) (ite_spec (fun c => ?_)
      fun c => (spec_ok _).2 ⟨rfl, nofun, fun h => absurd h.1 c⟩) ?_
    · refine spec_bind (Pₘ := fun z : Bool => z = true ↔ k.val = 0 ∨ v.val[k.val - 1]!.val < v.val[k.val]!.val) (ite_spec
        (fun c => (spec_ok _).2 (by simp [c])) fun c => ?_) fun z hz => (spec_ok _).2 ⟨rfl, hz.trans (and_iff_right c).symm⟩
      have c : k.val ≠ 0 := fun d => c (UScalar.eq_of_val_eq d)
      step as ⟨j, hj⟩
      rw [MoulinUnaided.Wire.slice_at v (by omega), bind_tc_ok]
      refine (spec_ok _).2 ?_
      rw [hj]; simp [c]
    · rintro ⟨_, y⟩ ⟨rfl, hy⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [Bool.and_eq_true, hx, hy, Nat.forall_lt_succ_right, and_assoc]⟩
  · intro it it' x e hx
    simp only [pool.Request.new_loop.body, e, plumb]
    refine (spec_ok _).2 ⟨_, rfl, hx.trans (and_congr_right fun _ => ?_)⟩
    have at' (j) (hj : j < (nats v.val).length) : (nats v.val)[j] = v.val[j]!.val := by
      rw [getElem!_pos v.val j (by simpa [nats] using hj)]; simp [nats]
    have len : v.len.val = (nats v.val).length := by simp [nats]
    rw [len, ← List.isChain_iff_pairwise, List.isChain_iff_getElem, List.forall_mem_iff_forall_getElem]
    refine ⟨fun h => ⟨fun j hj => ?_, fun j hj => at' j hj ▸ (h j hj).1⟩, fun h j hj => ⟨at' j hj ▸ h.2 j hj, ?_⟩⟩
    · rw [at', at']; simpa using (h (j + 1) hj).2
    · rcases j with _ | j
      · exact .inl rfl
      · have := h.1 j hj
        rw [at', at'] at this; exact .inr this

section
variable [Ext] (w : Words64) [Class.Laws] [Layout.Laws] [Strings.Laws] [Plan.Laws] [GlazeSamples.Prover.Sized]
include w
omit w [Class.Laws] [Layout.Laws] [Strings.Laws] [Plan.Laws] [GlazeSamples.Prover.Sized] in
theorem numbers_spec {g A Φ} (h : Built g A Φ) : pool.numbers g ⦃ r => GlazeSamples.Score.numbersOf r = rowOf (GlazeJoined.setting g A Φ) ⦄ := by
  unfold pool.numbers
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, plumb]
  refine spec_bind (Glaze.KeyCheck.tau_spec _) fun t ⟨ht, few⟩ => (spec_ok _).2 ?_
  have c : (UScalar.hcast .I64 t).val = t.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
  simp only [GlazeSamples.Score.numbersOf, rowOf, GlazeJoined.setting, ← h.follows.numbers.1, GlazeJoined.numbersOf, c, ht, ← h.key.2.1]
  rfl
theorem new_spec {g A Φ} (h : Built g A Φ) (store form) (set : Slice Usize) (blocks groups : Usize) (tree) :
    pool.Request.new g store form set blocks groups tree ⦃ r => Alike RequestIs r
      (Ask.of g (rowOf (GlazeJoined.setting g A Φ)) (bytes store.val) form (nats set.val) blocks.val groups.val tree) ⦄ := by
  have n25 := h.sizes.signers
  unfold pool.Request.new Ask.of
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, plain_eq, plumb]
  refine spec_bind (numbers_spec h) fun nb hnb => ?_
  rw [← hnb]
  refine spec_bind (Pₘ := fun y : _ × Bool => y.1 = g.row.core ∧ (y.2 = true ↔ g.row.form = glaze_joined.form.Form.PLAIN ∧ set.val.length = g.row.core.signers.val ∧
    (GlazeSamples.Score.numbersOf nb).Taken)) (ite_spec (fun c => spec_bind (Pₘ := fun b : Bool => b = true ↔ set.val.length = g.row.core.signers.val ∧ (GlazeSamples.Score.numbersOf nb).Taken)
      (ite_spec (fun d => spec_mono (GlazeSamples.Prover.Sized.takes nb) fun b hb => by rw [hb, and_iff_right (by scalar_tac)]) fun d => (spec_ok _).2 (by
        simp only [Bool.false_eq_true, false_iff]; exact fun z => d (by scalar_tac))) fun b hb => (spec_ok _).2 ⟨rfl, hb.trans (and_iff_right (of_decide_eq_true c)).symm⟩)
      fun c => (spec_ok _).2 ⟨rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun z => c (by simpa using z.1)⟩) ?_
  rintro ⟨_, fits⟩ ⟨rfl, hfits⟩
  simp only [plumb, glaze_lasting_samples.params.MOST_PARTIES]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 2 ≤ g.row.core.t.val ∧ g.row.core.t.val ≤ set.val.length ∧ set.val.length ≤ 32) ?_ fun b hb => ?_
  · refine ite_spec (fun c => ite_spec (fun d => (spec_ok _).2 ?_) fun d => (spec_ok _).2 ?_) fun c => (spec_ok _).2 ?_ <;> scalar_tac
  refine spec_bind (members_spec set _ _) fun x hx => ?_
  refine ex_bind (check_need .Task (hx.trans ?_)) (fun r _ _ hr => ?_) fun r e hr => ?_
  · simp only [Bool.and_eq_true, hb, show fits = true ↔ _ from hfits, nats_length, and_assoc]
  · obtain ⟨_, rfl, -, c1, c0, c2, c3, c4, c5, c6⟩ := alike_ok hr
    simp only [branch_ok, plumb]
    refine spec_bind (Layout.Laws.new _ _ _ _ _ _ _) fun o ho => ?_
    generalize Layout.of .. = y at ho ⊢
    cases ho with
    | none => simp only [core.option.Option.ok_or, branch_err, residual_err, plumb]; exact (spec_ok _).2 rfl
    | @some l L hl =>
      simp only [core.option.Option.ok_or, branch_ok, plumb]
      refine spec_bind (Pₘ := fun y : Bool × Bool => y.1 = tree.ahead ∧ (y.2 = true ↔ (tree.ahead → L.rounds ≤ 4))) (ite_spec (fun c =>
        spec_bind (Layout.Laws.counts hl).2.2.2.2.2.1 fun i hi => (spec_ok _).2 ⟨c.symm, by simp [c, ← hi, pool.MOST_AHEAD]⟩) fun c => (spec_ok _).2 (by simp [c])) ?_
      rintro ⟨_, y⟩ ⟨rfl, hy⟩
      simp only [plumb]
      refine ex_bind (check_need .Task hy) (fun r _ _ hr => ?_) fun r e hr => by rw [alike_err hr]; simp [branch_err, residual_err, Alike]
      obtain ⟨_, rfl, -⟩ := alike_ok hr
      simp only [branch_ok, plumb]
      refine spec_bind (Layout.Laws.plan hl) fun p hp => ?_
      refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize set fun _ _ => rfl) fun v hv => (spec_ok _).2 ?_
      have far : g.follows.far.val < Moulin.P := by rw [h.follows.widened.2.2.2]; exact Nat.mod_lt _ (by decide)
      exact ⟨congrArg (nats ·.val) hv.symm, hl, by simp [planOf, Ask.plan, Layout.plan, hp], rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp only; omega, c4, c5, fun i hi => by have := c6 i hi; omega, hl.fits.1, far, c0⟩
  · rw [alike_err hr]; simp [branch_err, residual_err, Alike]
variable {q : pool.Request} {a : Ask} (h : RequestIs q a)
include h
theorem entry_spec : q.entry ⦃ r => r.val = a.entry ⦄ := by
  have := h.fits.blocks; have b := h.layout.fields.2.1; have := w.max
  unfold pool.Request.entry Ask.entry
  rw [short_eq]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega
theorem counts_spec : pool.Request.impl.set q ⦃ r => nats r.val = a.set ⦄ ∧ q.counts ⦃ r => nats r.val = [a.L.blocks, a.L.groups] ⦄ ∧
    q.entry ⦃ r => r.val = a.entry ⦄ ∧ pool.Request.Insts.CoreCloneClone.clone q = .ok q := by
  refine ⟨(spec_ok _).2 (by simpa using h.set), (spec_ok _).2 (by simp [nats, h.layout.fields]), entry_spec w h, ?_⟩
  unfold pool.Request.Insts.CoreCloneClone.clone
  simp only [MoulinUnaided.Wire.vec_clone core.clone.CloneUsize _ fun _ => rfl, (Layout.Laws.counts h.layout).2.2.2.2.2.2.2, Plan.Laws.clone, array_clone, plumb,
    glaze_lasting_samples.params.Form.Insts.CoreCloneClone.clone, glaze_lasting_samples.relation.Numbers.Insts.CoreCloneClone.clone]
theorem stage_spec (r : Usize) (hr : r.val < 2 ^ 32) : q.stage r ⦃ s => stageOf s = a.stage r.val ⦄ := by
  have := w.max
  unfold pool.Request.stage Ask.stage
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 2 < r.val ∧ a.hashed) (ite_spec (fun c => spec_mono (hashed_spec h) fun b hb => by rw [hb, and_iff_right (by scalar_tac)])
    fun c => (spec_ok _).2 (by simp only [Bool.false_eq_true, false_iff]; exact fun z => c (by scalar_tac))) fun b hb => ?_
  simp only [plumb]
  have cast : (UScalar.cast_fromBool .Usize b).val = if b then 1 else 0 := by cases b <;> simp
  refine spec_bind (Usize.add_spec (by rw [cast]; split <;> omega)) fun i hi => ?_
  rw [show (if 2 < r.val ∧ a.hashed then r.val + 1 else r.val) = i.val by rw [hi, cast]; simp only [← hb]; split <;> rfl]
  split <;> rename_i c
  · have c : i.val < 5 := by simpa using c
    refine spec_mono (Array.index_usize_spec _ i (by simpa using c)) fun s hs => ?_
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
    rcases this with e | e | e | e | e <;> simp only [e] at hs ⊢ <;> rw [hs] <;> rfl
  · have c : 5 ≤ i.val := by simpa using c
    exact (spec_ok _).2 (by rw [List.getD_eq_default _ _ (by simpa using c)]; rfl)
theorem write_spec {t} (ht : TaskIs t a) : t.write ⦃ y => bytes y.val = encode (a.task cshake) ∧ y.length < 2 ^ 20 ⦄ := by
  have big := w.max
  have len : t.signers.val.length ≤ 128 := by
    have := congrArg List.length ht.2.2.1; have := h.fits.size
    simp at *; omega
  have six : (partsOf t).length = 6 := by rw [ht.1]; rfl
  have all : ∀ p ∈ partsOf t, p.length ≤ 1000 := fun p hp => by
    have n : ((t.name.map (bytes ·.val)).getD []).length ≤ 64 := by cases t.name <;> simp
    simp only [partsOf, ht.2.2.2, Option.map_none, Option.getD_none, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | omega | (simp [MoulinUnaided.Wire.wide_length, nats, -List.length_flatMap] <;> omega)
  unfold moulin_mpc.task.Task.write
  refine spec_bind (MoulinUnaided.Wire.parts_spec (by omega)) fun v hv => ?_
  rw [← deref_val] at hv
  refine spec_bind (MoulinUnaided.Wire.encode_owned_spec _ (hv ▸ fun p hp => by have := all p hp; omega) ?_) fun u hu => ?_
  · have := List.sum_le_card_nsmul ((partsOf t).map (·.length + 10)) 1010 (by simpa using fun p hp => by have := all p hp; omega)
    rw [hv]; simp only [List.length_map, smul_eq_mul] at this; omega
  simp only [plumb]
  refine spec_mono (to_vec_spec _) fun r hr => ⟨by rw [hr, deref_val, hu, hv, ht.1], ?_⟩
  show r.val.length < _
  rw [← bytes_length, hr, deref_val, hu, hv]
  have := List.sum_le_card_nsmul ((partsOf t).map fun p => (leftEncode (8 * p.length) ++ p).length) 2000 (by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro p hp
    have := all p hp
    have : Nat.clog 256 (8 * p.length + 1) ≤ 2 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
    simp [leftEncode]; omega)
  rw [encode, List.length_flatMap]
  simp only [List.length_map, smul_eq_mul, six] at this
  exact this.trans_lt (by norm_num)
theorem task_spec : q.task ⦃ t => TaskIs t a ⦄ := by
  have big := w.max
  have len : q.set.val.length = a.set.length := by rw [← h.set, nats_length]
  have few := h.fits.size
  have low (i) (hi : i < q.set.val.length) : q.set.val[i]!.val < 128 :=
    h.fits.2.2.2.1 _ (h.set ▸ List.mem_map_of_mem (by rw [getElem!_pos q.set.val i hi]; exact List.getElem_mem hi))
  unfold pool.Request.task
  refine spec_bind (Class.Laws.number _) fun cls hcls => ?_
  rw [show q.plan.class = a.L.cls from congrArg Plan.cls h.plan] at hcls
  simp only [Std.lift, bind_tc_ok]
  generalize hc : (Std.Array.make 8#usize _ _ : Std.Array Usize 8#usize) = c
  refine spec_bind (Pₘ := fun v => bytes v.val = (c.val.map (·.val)).flatMap (le 4) ∧ v.val.length = 32) ?_ fun v hv => ?_
  · unfold pool.Request.task_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = ((c.val.take k).map (·.val)).flatMap (le 4) ∧ v.val.length = 4 * k) _ _ _ _ (by simp)
      ⟨rfl, rfl⟩ (fun k it it' v hk e hv => ?_) fun it it' v e hv => ?_ <;> simp only [pool.Request.task_loop0.body, e, bind_tc_ok, Std.lift]
    · have hk : k.val < 8 := by simpa using hk
      step as ⟨x, hx⟩
      step as ⟨u, hu⟩
      refine ⟨_, rfl, ?_, by simp [hu, hv.2]; omega⟩
      rw [hu, bytes_append, hv.1, to_slice_val, GlazeJoined.four_bytes, List.take_succ_eq_append_getElem (by simpa using hk), List.map_append, List.flatMap_append, hx]
      simp
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.take_of_length_le (by simp)] at hv; exact ⟨hv.1, by simpa using hv.2⟩⟩
  have counts : c.val.map (·.val) = [a.L.blocks, a.L.per, a.L.groups, a.L.chain, a.L.index, a.L.tree.toNat, (kind a.L.cls).number, a.ahead.toNat] := by
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.layout.fields
    rw [← hc, ← l1, ← l2, ← l3, ← l4, ← l5, ← l6, ← hcls, ← h.ahead]
    cases q.layout.tree <;> cases q.ahead <;> simp
  refine spec_bind (Pₘ := fun x : Std.Array U8 5#usize => bytes x.val = [a.form.number.val, a.form.rank.val, a.form.own.val, a.form.depths.val[0]!.val, a.form.depths.val[1]!.val].flatMap (le 1)) ?_ fun fb hfb => ?_
  · have one (x : Usize) : le 1 x.val = [byte (UScalar.cast .U8 x)] := by
      rw [← le_one, UScalar.cast_val_eq, ← GlazeJoined.le_mod 1 x.val]; rfl
    unfold glaze_lasting_samples.params.Form.bytes
    simp only [plumb]
    step as ⟨x, hx⟩; step as ⟨y, hy⟩
    exact by simp [← h.form, one, le_one, hx, hy]
  refine spec_bind (Glaze.draw_new_spec (l := "glaze-levers/pool-task") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _
    (by simp [hv.2])) fun d hd => ?_
  simp only [Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec_bind (Glaze.fill_spec d _ hd) fun ⟨_, y⟩ ⟨g1, g2, _⟩ => ?_
  have l64 : y.val.length = 64 := by simpa using g1
  refine spec_bind (Pₘ := fun s => nats s.val = (List.range q.set.val.length).map fun i => q.set.val[i]!.val + 1) ?_ fun s hs => ?_
  · unfold pool.Request.task_loop1
    refine index_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = (List.range k).map fun i => q.set.val[i]!.val + 1) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' s hk e hs
      have hk : k.val < q.set.val.length := by simpa using hk
      have := low _ hk
      have ls : s.val.length = k.val := by simpa using congrArg List.length hs
      simp only [pool.Request.task_loop1.body, e, plumb, vec_at _ hk]
      step as ⟨b, hb⟩
      refine spec_bind (alloc.vec.Vec.push_spec s _ (by omega)) fun s' e' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [e', nats_append, hs, List.range_succ, List.map_append]
      simp only [nats, List.map_singleton, UScalar.cast_val_eq, hb]
      rw [Nat.mod_eq_of_lt (show _ < 2 ^ UScalarTy.U8.numBits from (by omega : _ < 256))]
    · intro it it' s e hs
      simp only [pool.Request.task_loop1.body, e, plumb]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
  have e : nats s.val = a.indices := hs.trans (List.ext_getElem (by simp [len]) fun i h1 _ => by
    have hi : i < q.set.val.length := by simpa using h1
    simp [Ask.indices, ← h.set, nats, hi])
  have ls : s.val.length = a.set.length := by simpa using congrArg List.length e
  have nm : bytes pool.DESIGN.val = MoulinUnaided.Wire.ascii "glaze/lv" := by unfold pool.DESIGN; decide
  refine (spec_ok _).2 ⟨?_, rfl, e, rfl⟩
  simp only [partsOf, Ask.task, nm, e, ls, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, List.append_nil,
    Glaze.back_val (N := 64#usize) _ y l64, g2, ← counts, ← hv.1, ← hfb, ← h.key, ← h.sn, ← h.store, ← h.far]
  simp [parts, Glaze.digest, Glaze.eight, u64_to_le, funext₂ MoulinUnaided.Wire.le_eq]
theorem fields_spec (r : Usize) (hr : r.val < 2 ^ 32) : q.fields r ⦃ v => FieldsAre v.val a.ps (a.fields r.val) ⦄ := by
  have big := w.max
  have en := h.fits.entry
  have join (m) {u : alloc.vec.Vec moulin_mpc.wire.Field} {x} (hu : FieldsAre u.val a.ps x) (l : u.val.length ≤ 2) :
      (do let v ← session.fields m q.plan; let (z, _) ← alloc.vec.Vec.append Global u v; ok z) ⦃ z => FieldsAre z.val a.ps (x ++ a.plan.fields (moveOf m)) ⦄ := by
    refine spec_bind (Plan.Laws.fields m q.plan a.ps) fun v hv => ?_
    rw [h.plan] at hv
    have : v.val.length = 1 := by rw [hv.size]; cases m <;> rfl
    exact spec_bind (MoulinUnaided.Wire.append_val u v (by omega)) fun ⟨z, _⟩ hz => (spec_ok _).2 (by
      rw [show z.val = _ from hz]; exact fields_append hu hv (by rw [← hu.size, ← hv.size]; omega))
  have nil : FieldsAre (alloc.vec.Vec.new moulin_mpc.wire.Field).val a.ps [] := ⟨rfl, by simp, nofun, nofun⟩
  unfold pool.Request.fields Ask.fields
  refine spec_bind (entry_spec w h) fun n hn => ?_
  simp only [plumb]
  refine MoulinUnaided.Wire.bytes_one (ps := a.ps) .Listed nofun nofun (by omega) fun f hf => ?_
  rw [hn] at hf
  refine spec_bind (stage_spec w h r hr) fun s hs => ?_
  rw [← hs]
  cases s <;> simp only [stageOf, plumb, LawfulMonad.bind_assoc]
  · exact spec_bind (MoulinUnaided.Wire.nonces_spec big h.fits.fine .Signers) fun v hv => (spec_ok _).2 hv
  · refine spec_bind (MoulinUnaided.Wire.commitments_one (ps := a.ps) 1#usize (by simp)) fun c hc => ?_
    exact join .Listed (x := [_, _]) (by rw [MoulinUnaided.Wire.listed_val]; exact fields_append hc hf (by simp)) (by rw [MoulinUnaided.Wire.listed_val]; simp)
  · rw [secret_eq]
    step as ⟨i, hi⟩
    refine MoulinUnaided.Wire.bytes_one (ps := a.ps) (.Echo (.Toss 1#u8)) nofun (fun _ e => by cases e; simp) (by omega) fun f hf => spec_bind (hashed_spec h) fun b hb => ?_
    rw [hi] at hf
    cases b
    · simp only [Bool.false_eq_true, if_false, plumb, if_neg (mt hb.2 nofun)]
      exact (spec_ok _).2 (by rw [MoulinUnaided.Wire.listed_val]; exact hf)
    · simp only [if_true, plumb, if_pos (hb.1 rfl)]
      exact join .Project (x := [_]) (by rw [MoulinUnaided.Wire.listed_val]; exact hf) (by rw [MoulinUnaided.Wire.listed_val]; simp)
  · exact join .Project nil (by simp)
  · exact join .Early nil (by simp)
  · exact (spec_ok _).2 nil
theorem listed_spec {g A Φ} (hg : Built g A Φ) : q.listed g ⦃ r => r.val = a.listed (GlazeJoined.setting g A Φ).per ∧ r.val < 2 ^ 14 ⦄ := by
  have big := w.max
  have per := hg.sizes.per
  unfold pool.Request.listed Ask.listed
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, plumb, short_eq]
  refine spec_bind (Strings.Laws.depth _ (by omega)) fun d hd => ?_
  have : d.val ≤ 16 := by rw [hd]; exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
  step as ⟨i, hi⟩
  refine spec_bind (GlazeSamples.Prover.Sized.listed _ (h.row ▸ h.fits.taken)) fun n ⟨hn, few⟩ => ?_
  step as ⟨j, hj⟩
  exact ⟨by rw [hj, hi, hd, hn, h.row]; rfl, by omega⟩
omit w h in
theorem moved_spec {x : U64} {v} (e : MoulinUnaided.Word x v) : pool.moved x ⦃ y => Canon y ∧ fp y = v ⦄ := by
  unfold pool.moved
  rw [MoulinUnaided.fp_value, bind_tc_ok]
  exact spec_mono (Glaze.new_spec x) fun y hy => ⟨hy.1, by rw [hy.2, e, ZMod.natCast_zmod_val]⟩
omit w h
theorem new_other (g : glaze_joined.keys.Group) (store form) (set : Slice Usize) (blocks groups tree) (n : g.row.form ≠ glaze_joined.form.Form.PLAIN) :
    pool.Request.new g store form set blocks groups tree = .ok (.Err .Task) := by
  obtain ⟨t, et, -⟩ := spec_imp_exists (Glaze.KeyCheck.tau_spec g.row.core.format)
  unfold pool.Request.new pool.numbers
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, plain_eq, plumb, et, n, decide_false, Bool.false_eq_true, if_false, glaze_lasting_samples.params.MOST_PARTIES]
  obtain ⟨b, eb⟩ : ∃ b, (if 2#usize ≤ g.row.core.t then if g.row.core.t ≤ set.len then ok (decide (set.len ≤ 32#usize)) else ok false
      else ok false : Result Bool) = ok b := by split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (members_spec set g.row.core.n (false && b))
  obtain rfl : x = false := by simpa using hx
  simp only [eb, ex, plumb, GlazeLasting.Pool.check_eq, branch_err, residual_err, Bool.false_eq_true, if_false]
end
theorem requests : RequestsClaim := fun w _ _ _ _ _ =>
  ⟨fun _ _ _ _ _ _ _ _ _ h => new_spec w h .., new_other, numbers_spec, fun h => counts_spec w h, fun r h => stage_spec w h r, fun h hg => listed_spec w h hg,
    fun h => spec_mono (task_spec w h) fun _ ht => ⟨ht, write_spec w h ht⟩, fun r h => fields_spec w h r, moved_spec⟩
end Refine.GlazeLevers.Pool
