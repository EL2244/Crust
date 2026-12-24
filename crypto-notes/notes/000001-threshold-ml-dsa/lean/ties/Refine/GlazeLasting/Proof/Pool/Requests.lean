import Refine.GlazeLasting.Proof.Pool.Fill
import Refine.GlazeLasting.Proof.Use.Group
import Refine.MoulinUnaided.Proof.StoredTask
/-! # Requests, tasks and fields -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeLasting.Pool
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (F Four Runs Words64 Holds Canon Small cshake stream digest two eight four fourOf fp ip text strs)
open GlazeJoined (Key Words context cut keyWith zeros)
open MoulinUnaided.Wire (Awaits Came Chan Coin CoinsIs Field FieldsAre Fits Form Heard Holding Landed LandedIs Parties Round RoundIs Side Sized TossesIs Wide
  branch_err branch_ok calls coinOf commitments len nonces packMod plain plumb residual_err senders tossName vec_at)
attribute [local irreducible] Glaze.Runs
open MoulinUnaided.Wire (One encode partsOf leftEncode routeOf)

theorem ite_spec {α} {c : Prop} [Decidable c] {x y : Result α} {Q : α → Prop} (a : c → x ⦃ Q ⦄) (b : ¬ c → y ⦃ Q ⦄) : (if c then x else y) ⦃ Q ⦄ := by
  split
  exacts [a ‹_›, b ‹_›]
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
theorem tossed_eq (f : glaze_joined.form.Form) : f.tossed = ok (decide (f.kind.val = 4)) := by
  unfold glaze_joined.form.Form.tossed glaze_joined.form.TOSSED
  congr 1; simp [UScalar.eq_equiv]
theorem bare_eq (f : glaze_joined.form.Form) : f.bare = ok (decide (f.kind.val = 1 ∨ f.kind.val = 4)) := by
  unfold glaze_joined.form.Form.bare glaze_joined.form.PLAIN
  split <;> rename_i c
  · simp [c]
  · have : f.kind.val ≠ 1 := fun e => c (UScalar.eq_of_val_eq e)
    simp [tossed_eq, this]
theorem fields_append {a b : List moulin_mpc.wire.Field} {ps x y} (h : FieldsAre a ps x) (h' : FieldsAre b ps y) (few : x.length + y.length ≤ 1024) :
    FieldsAre (a ++ b) ps (x ++ y) :=
  ⟨by rw [List.map_append, h.eq, h'.eq], by simpa using few, List.forall_mem_append.2 ⟨h.fine, h'.fine⟩, List.forall_mem_append.2 ⟨h.digit, h'.digit⟩⟩
theorem short_eq : strings.SHORT = 48#usize := by unfold strings.SHORT; rfl
theorem secret_eq : strings.SECRET = 32#usize := by unfold strings.SECRET; rfl

variable [Ext] (w : Words64) [Layout.Laws] [Session.Base]
include w
theorem new_spec {g A Φ} (h : Built g A Φ) (store form) (set : Slice Usize) (blocks groups : Usize) (tree) :
    pool.Request.new g store form set blocks groups tree ⦃ r => Alike RequestIs r (Ask.of g (bytes store.val) form (nats set.val) blocks.val groups.val tree) ⦄ := by
  obtain ⟨k, lv⟩ := h.row.2
  have bare : g.row.form.bare = ok true := by
    unfold glaze_joined.form.Form.bare glaze_joined.form.PLAIN
    split
    · rfl
    · rename_i c
      rw [tossed_eq, decide_eq_true (k.resolve_left fun e => c (UScalar.eq_of_val_eq e))]
  have l192 : g.row.form.level = 192#u8 := UScalar.eq_of_val_eq lv
  have n25 := h.sizes.signers
  unfold pool.Request.new Ask.of
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bare, plumb, if_true, if_pos l192, params.MOST_PARTIES]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ 2 ≤ g.row.core.t.val ∧ g.row.core.t.val ≤ set.val.length ∧ set.val.length ≤ 32) ?_ fun b hb => ?_
  · refine ite_spec (fun c => ite_spec (fun d => (spec_ok _).2 ?_) fun d => (spec_ok _).2 ?_) fun c => (spec_ok _).2 ?_ <;> scalar_tac
  refine spec_bind (members_spec set _ _) fun x hx => ?_
  refine ex_bind (check_need .Task (hx.trans ?_)) (fun r _ _ hr => ?_) fun r e hr => ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq, hb, UScalar.eq_equiv, nats_length, show Bare g.row.form from ⟨k, lv⟩, true_and]
    simp [and_assoc]
  · obtain ⟨_, rfl, -, c1, c2, c3, c4, c5, c6⟩ := alike_ok hr
    simp only [branch_ok, plumb]
    refine spec_bind (Layout.new_spec _ _ _ _ _ _) fun o ho => ?_
    generalize Layout.of .. = y at ho ⊢
    cases ho with
    | none => simp only [core.option.Option.ok_or, branch_err, residual_err, plumb]; exact (spec_ok _).2 rfl
    | @some l L hl =>
      simp only [core.option.Option.ok_or, branch_ok, plumb, tossed_eq]
      refine spec_bind (Pₘ := fun i : Usize => i.val = if g.row.form.kind.val = 4 then 3 else 5) (by split <;> simp_all) fun i hi => ?_
      refine spec_bind (Layout.plan_spec hl i) fun p hp => ?_
      refine spec_bind (alloc.slice.Slice.to_vec_spec core.clone.CloneUsize set fun _ _ => rfl) fun v hv => (spec_ok _).2 ?_
      have far : g.follows.far.val < Moulin.P := by rw [h.follows.widened.2.2.2]; exact Nat.mod_lt _ (by decide)
      exact ⟨congrArg (nats ·.val) hv.symm, hl, by simp [planOf, Ask.plan, hp, hi], rfl, rfl, rfl, rfl, rfl, rfl,
        by simp only; omega, c4, c5, fun i hi => by have := c6 i hi; omega, hl.fits, far⟩
  · rw [alike_err hr]; simp [branch_err, residual_err, Alike]
variable {q : pool.Request} {a : Ask} (h : RequestIs q a)
include h
theorem entry_spec : q.entry ⦃ r => r.val = a.entry ⦄ := by
  have := h.fits.layout.blocks_le; have b := h.layout.blocks; have := w.max
  unfold pool.Request.entry Ask.entry
  rw [short_eq]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  omega
theorem counts_spec : pool.Request.impl.set q ⦃ r => nats r.val = a.set ⦄ ∧ q.counts ⦃ r => nats r.val = [a.L.blocks, a.L.groups] ⦄ ∧
    q.rounds ⦃ r => r.val = a.rounds ⦄ ∧ q.seeded ⦃ r => r.val = if a.tossed then 4 else 2 ⦄ ∧ q.entry ⦃ r => r.val = a.entry ⦄ ∧
    pool.Request.Insts.CoreCloneClone.clone q = .ok q := by
  refine ⟨(spec_ok _).2 (by simpa using h.set), (spec_ok _).2 (by simp [nats, h.layout.blocks, h.layout.groups]), ?_, ?_, entry_spec w h, ?_⟩
  · have := h.fits.layout.rounds_le; have := w.max
    unfold pool.Request.rounds pool.MULTIPLY Ask.rounds
    refine spec_bind (Layout.rounds_spec h.layout) fun i hi => ?_
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    omega
  · unfold pool.Request.seeded
    rw [h.tossed]; split <;> simp
  · unfold pool.Request.Insts.CoreCloneClone.clone
    simp only [MoulinUnaided.Wire.vec_clone core.clone.CloneUsize _ fun _ => rfl, Layout.clone_eq h.layout, Session.Base.clone, array_clone, plumb,
      params.Form.Insts.CoreCloneClone.clone]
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
  simp only [Std.lift, bind_tc_ok]
  generalize hc : (Std.Array.make 7#usize _ _ : Std.Array Usize 7#usize) = c
  refine spec_bind (Pₘ := fun v => bytes v.val = (c.val.map (·.val)).flatMap (le 4) ∧ v.val.length = 28) ?_ fun v hv => ?_
  · unfold pool.Request.task_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec U8) => bytes v.val = ((c.val.take k).map (·.val)).flatMap (le 4) ∧ v.val.length = 4 * k) _ _ _ _ (by simp)
      ⟨rfl, rfl⟩ (fun k it it' v hk e hv => ?_) fun it it' v e hv => ?_ <;> simp only [pool.Request.task_loop0.body, e, bind_tc_ok, Std.lift]
    · have hk : k.val < 7 := by simpa using hk
      step as ⟨x, hx⟩
      step as ⟨u, hu⟩
      refine ⟨_, rfl, ?_, by simp [hu, hv.2]; omega⟩
      rw [hu, bytes_append, hv.1, to_slice_val, GlazeJoined.four_bytes, List.take_succ_eq_append_getElem (by simpa using hk), List.map_append, List.flatMap_append, hx]
      simp
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.take_of_length_le (by simp)] at hv; exact ⟨hv.1, by simpa using hv.2⟩⟩
  have counts : c.val.map (·.val) = [a.L.blocks, a.L.per, a.L.groups, a.L.chain, a.L.index, a.L.tree.toNat, a.plan.lanes] := by
    have l := h.layout
    rw [← hc, ← l.blocks, ← l.per, ← l.groups, ← l.chain, ← l.index, ← l.tree, ← h.plan]
    cases q.layout.tree <;> simp [planOf]
  refine spec_bind (Pₘ := fun x : Std.Array U8 3#usize => bytes x.val = [a.form.number.val, a.form.rank.val, a.form.digit.val].flatMap (le 1)) ?_ fun fb hfb => ?_
  · have one (x : Usize) : le 1 x.val = [byte (UScalar.cast .U8 x)] := by
      rw [← le_one, UScalar.cast_val_eq, ← GlazeJoined.le_mod 1 x.val]; rfl
    unfold params.Form.bytes
    simp only [plumb]
    exact (spec_ok _).2 (by simp [← h.form, one, le_one])
  refine spec_bind (Glaze.draw_new_spec (l := "glaze-lasting/pool-task") ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩ _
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
  have nm : bytes pool.DESIGN.val = MoulinUnaided.Wire.ascii "glaze/lp" := by unfold pool.DESIGN; decide
  refine (spec_ok _).2 ⟨?_, rfl, e, rfl⟩
  simp only [partsOf, Ask.task, nm, e, ls, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, List.append_nil,
    Glaze.back_val (N := 64#usize) _ y l64, g2, ← counts, ← hv.1, ← hfb, ← h.key, ← h.sn, ← h.store, ← h.far]
  simp [parts, Glaze.digest, Glaze.eight, u64_to_le, funext₂ MoulinUnaided.Wire.le_eq]
omit h in
theorem echo_spec {ps} (t : U8) (ht : t.val ≤ 9) (n : Usize) (hn : n.val ≤ 96) :
    pool.echo t n ⦃ v => FieldsAre v.val ps [plain (.echo (tossName t.val)) [.bytes n.val] .signers .signers] ⦄ := by
  simp only [pool.echo, plumb]
  exact MoulinUnaided.Wire.bytes_one (.Echo (.Toss t)) nofun (fun _ e => by cases e; exact ht) (by omega) fun f hf =>
    (spec_ok _).2 (by rw [MoulinUnaided.Wire.listed_val]; exact hf)
theorem fields_spec (r : Usize) : q.fields r ⦃ v => FieldsAre v.val a.ps (a.fields r.val) ⦄ := by
  have big := w.max
  have len : q.set.len.val = a.set.length := by rw [← h.set, nats_length]; simp
  have few := h.fits.size; have en := h.fits.entry
  have step (m) : session.fields m q.plan q.set.len ⦃ v => FieldsAre v.val a.ps (a.plan.fields a.set.length (moveOf m)) ∧ v.val.length ≤ 2 ⦄ := by
    have := Session.Base.fields m q.plan q.set.len a.ps (h.plan ▸ h.fits.plan) (by omega) (by omega) (by simp [len])
    rw [h.plan, len] at this
    exact spec_mono this fun v hv => ⟨hv, by rw [hv.size]; cases m <;> simp [moveOf, Plan.fields]⟩
  have join {u v : alloc.vec.Vec moulin_mpc.wire.Field} {x y} (hu : FieldsAre u.val a.ps x) (hv : FieldsAre v.val a.ps y) (l : u.val.length ≤ 2 ∧ v.val.length ≤ 2) :
      (do let (z, _) ← alloc.vec.Vec.append Global u v; ok z) ⦃ z => FieldsAre z.val a.ps (x ++ y) ⦄ :=
    spec_bind (MoulinUnaided.Wire.append_val u v (by omega)) fun ⟨z, _⟩ hz => (spec_ok _).2 (by
      rw [show z.val = _ from hz]; exact fields_append hu hv (by rw [← hu.size, ← hv.size]; omega))
  unfold pool.Request.fields
  refine spec_bind (entry_spec w h) fun n hn => ?_
  simp only [plumb]
  refine MoulinUnaided.Wire.bytes_one (ps := a.ps) .Listed nofun nofun (by omega) fun f hf => ?_
  rw [hn] at hf
  split
  next e => rw [e]; exact MoulinUnaided.Wire.nonces_spec big h.fits.fine .Signers
  next e =>
    rw [e]
    refine spec_bind (MoulinUnaided.Wire.commitments_one (ps := a.ps) 2#usize (by simp)) fun c hc => spec_bind (step .Upload) fun v hv => ?_
    exact join (x := [_, _]) (by rw [MoulinUnaided.Wire.listed_val]; exact fields_append hc hf (by simp)) hv.1 ⟨by rw [MoulinUnaided.Wire.listed_val]; simp, hv.2⟩
  next e =>
    rw [e, secret_eq]
    step as ⟨i, hi⟩
    have := echo_spec w (ps := a.ps) 1#u8 (by simp) i (by omega)
    rwa [hi] at this
  next e =>
    rw [e, h.tossed, Ask.fields]
    cases a.tossed <;> simp only [Bool.false_eq_true, if_false, if_true, plumb] <;> refine spec_bind (step .Project) fun v hv => ?_
    · exact join (x := []) ⟨rfl, by simp, nofun, nofun⟩ hv.1 ⟨by simp, hv.2⟩
    · exact join (by rw [MoulinUnaided.Wire.listed_val]; exact hf) hv.1 ⟨by rw [MoulinUnaided.Wire.listed_val]; simp, hv.2⟩
  next e =>
    rw [e, h.tossed, Ask.fields, secret_eq]
    cases a.tossed <;> simp only [Bool.false_eq_true, if_false, if_true, plumb]
    · exact echo_spec w 2#u8 (by simp) 64#usize (by simp)
    · step as ⟨i, hi⟩
      have := echo_spec w (ps := a.ps) 2#u8 (by simp) i (by omega)
      rwa [hi] at this
  next e => rw [e]; exact spec_mono (step .Early) fun _ hv => hv.1
  next e => rw [e]; exact spec_mono (step .Multiply) fun _ hv => hv.1
  next e0 e1 e2 e3 e4 e5 e6 =>
    obtain ⟨k, ek⟩ : ∃ k, r.val = k + 7 := ⟨r.val - 7, by
      have : r.val ≠ 0 := e0; have : r.val ≠ 1 := e1; have : r.val ≠ 2 := e2; have : r.val ≠ 3 := e3
      have : r.val ≠ 4 := e4; have : r.val ≠ 5 := e5; have : r.val ≠ 6 := e6
      omega⟩
    unfold pool.MULTIPLY
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    refine spec_bind (Layout.openings_spec h.layout j) fun o ho => ?_
    have := h.fits.layout.openings_le k
    rw [show j.val = k by omega] at ho
    refine spec_bind (MoulinUnaided.Wire.values_one (ps := a.ps) (by omega)) fun f hf => (spec_ok _).2 ?_
    rw [MoulinUnaided.Wire.listed_val, ek, ho] at *
    exact hf
omit w h in
theorem moved_spec {x : U64} {v} (e : MoulinUnaided.Word x v) : pool.moved x ⦃ y => Canon y ∧ fp y = v ⦄ := by
  unfold pool.moved
  rw [MoulinUnaided.fp_value, bind_tc_ok]
  exact spec_mono (Glaze.new_spec x) fun y hy => ⟨hy.1, by rw [hy.2, e, ZMod.natCast_zmod_val]⟩
omit w h
theorem new_other (g : glaze_joined.keys.Group) (store form) (set : Slice Usize) (blocks groups tree) (n : ¬ Bare g.row.form) :
    pool.Request.new g store form set blocks groups tree = .ok (.Err .Task) := by
  have no : ¬ ((g.row.form.kind.val = 1 ∨ g.row.form.kind.val = 4) ∧ g.row.form.level = 192#u8) := fun c => n ⟨c.1, congrArg UScalar.val c.2⟩
  have first : (if decide (g.row.form.kind.val = 1 ∨ g.row.form.kind.val = 4) = true then (do
        let (r, b1) ← if g.row.form.level = 192#u8 then ok (g.row.core, decide (set.len = g.row.core.signers)) else ok (g.row.core, false)
        ok (r, g.row.form, b1)) else ok (g.row.core, g.row.form, false)) = ok (g.row.core, g.row.form, false) := by
    split_ifs <;> simp_all
  unfold pool.Request.new
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bare_eq, plumb, first]
  obtain ⟨b, eb⟩ : ∃ b, (if 2#usize ≤ g.row.core.t then if g.row.core.t ≤ set.len then ok (decide (set.len ≤ params.MOST_PARTIES)) else ok false
      else ok false : Result Bool) = ok b := by split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (members_spec set g.row.core.n (false && b))
  obtain rfl : x = false := by simpa using hx
  simp only [eb, ex, plumb, check_eq, branch_err, residual_err, Bool.false_eq_true, if_false]
theorem requests : RequestsClaim := fun w _ _ =>
  ⟨fun _ _ _ _ _ _ _ _ _ h => new_spec w h .., new_other, fun h => counts_spec w h, fun h => spec_mono (task_spec w h) fun _ ht => ⟨ht, write_spec w h ht⟩,
    fun r h => fields_spec w h r, moved_spec⟩
end Refine.GlazeLasting.Pool
