import Refine.GlazeLasting.Proof.Late.Read
/-! # The loops over the members of the set -/
noncomputable section
namespace Refine.GlazeLasting.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Fips204 (R)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two setOf)
open GlazeJoined (Words Fours Digest cut zeros packF unpackF setting Setting)
open GlazeJoined.Sign (rb slice_range slice_from slice_to vec_range vec_full array_to vec_at vec_mut vec_at' at_map HEAD_val LINK_val le_two two_at four_list four_val
  mapM_snoc mapM_none frames frames_succ frames_none piece branch_ok branch_err gd kd zd zn)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem SHORT_val : strings.SHORT.val = 48 := by simp [strings.SHORT]
theorem OPENING_eq : glaze_joined.tossed.OPENING = ok 80#usize := by
  unfold glaze_joined.tossed.OPENING
  have a : glaze_joined.tossed.SECRET.val = 32 := by simp [glaze_joined.tossed.SECRET]
  have b : glaze_joined.tossed.SHORT.val = 48 := by simp [glaze_joined.tossed.SHORT, glaze_joined.form.TOSSED_BLOCK, glaze_joined.form.NARROW_BLOCK]
  obtain ⟨r, er, hr⟩ := spec_imp_exists (Usize.add_spec (x := glaze_joined.tossed.SECRET) (y := glaze_joined.tossed.SHORT) (by scalar_tac))
  rw [er]; congr 1; scalar_tac
theorem node_length (H c h s) : (Tossed.node H c h s).length = 48 := Glaze.Argument.read_length ..
theorem half_length (H c h s) : (Tossed.half H c h s).length = 48 := Glaze.Argument.read_length ..
theorem ctx_spec (sid : Digest) (i b : Usize) : glaze_joined.toss.context sid i (UScalar.cast .U32 b) ⦃ r => bytes r.val = GlazeJoined.context (bytes sid.val) i.val b.val ⦄ :=
  spec_mono (GlazeJoined.context_spec sid i _) fun r hr => by rw [hr, GlazeJoined.context_cast]

variable [Ext]
/-- The commitments to all seeds of pads. -/
theorem cms_spec (r : pool.Run) (b : Usize) (seeds : Vec U8) (hs : seeds.val.length = 32 * r.request.set.val.length) (hn : r.request.set.val.length ≤ 32)
    (v : Vec Digest) (hv : v.val = []) :
    sign.steps.Pool.called_loop0 ⟨0#usize, r.request.set.len⟩ b seeds r.request.set r.request.layout r.request.plan r.request.tossed r.request.far r.request.key
      r.request.name r.request.store r.request.form r.load r.place r.channel r.coins r.tosses r.later r.pairs r.session r.program r.pieces r.round r.listed r.toss
      r.record r.request.set v ⦃ c => strs c.val = ((nats r.request.set.val).zip (cut 32 r.request.set.val.length (text seeds))).map
        fun (i, s) => GlazeJoined.padCommit cshake (GlazeJoined.context (bytes r.channel.sid.val) i b.val) s ⦄ := by
  have := usize_big
  unfold sign.steps.Pool.called_loop0
  refine index_loop _ (fun k v => strs v.val = (((nats r.request.set.val).zip (cut 32 r.request.set.val.length (text seeds))).map
    fun (i, s) => GlazeJoined.padCommit cshake (GlazeJoined.context (bytes r.channel.sid.val) i b.val) s).take k ∧ v.val.length = k) _ _ _ _ (by simp)
    (by simp [strs, hv]) ?_ ?_
  · rintro l it it' v hl nx ⟨h1, h2⟩
    have hl : l.val < r.request.set.val.length := by simpa using hl
    simp only [sign.steps.Pool.called_loop0.body, nx, bind_tc_ok, lift, pool.Run.sid]
    refine spec_bind (Usize.mul_spec (by scalar_tac)) fun a ea => spec_bind (Usize.add_spec (by scalar_tac)) fun a1 e1 => ?_
    have e1 : a1.val = l.val + 1 := by scalar_tac
    refine spec_bind (Usize.mul_spec (by scalar_tac)) fun a2 e2 => ?_
    have ea : a.val = 32 * l.val := ea
    have e2 : a2.val = 32 * (l.val + 1) := e1 ▸ e2
    refine spec_bind (vec_range _ a a2 (by omega)) fun s es => spec_bind (vec_at _ l hl) fun i ei => spec_bind (ctx_spec _ i b) fun ctx ec =>
      spec_bind (GlazeJoined.pad_commit_spec _ s (by simp [es]; omega)) fun d ed => spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' ev =>
      (spec_ok _).2 ⟨_, rfl, ?_, by simp [ev, h2]⟩
    rw [List.take_succ_eq_append_getElem (by simp [cut, hl]), ← h1, ev]
    simp [strs, ed, ec, es, ei, cut, ea, show a2.val - 32 * l.val = 32 by omega, nats, text, bytes_take, bytes_drop]
  · rintro it it' v nx ⟨h1, -⟩
    simp only [sign.steps.Pool.called_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [cut])]⟩

/-- The replies to Call toss. -/
theorem opened_spec [Tossed.Laws] (r : pool.Run) (b t : Usize) (x : Slice U8) (ht : t.val = r.request.set.val.length ∧ t.val ≤ 32) (hx : x.val.length = 80 * t.val)
    (E : ℕ → Bytes) (hE : ∀ l : Usize, l.val < t.val → pool.Run.entry_of r r.listed.list.deref l b ⦃ y => bytes y.val = E l.val ⦄) :
    sign.tossed.opened r b t x ⦃ s o => text s = (cut 80 t.val (bytes x.val)).flatMap (·.take 32) ∧ s.val.length = 32 * t.val ∧
      (o = true ↔ ∀ j < t.val, Tossed.node cshake (GlazeJoined.context (bytes r.channel.sid.val) (nats r.request.set.val)[j]! b.val)
        ((cut 80 t.val (bytes x.val))[j]!.drop 32) ((cut 80 t.val (bytes x.val))[j]!.take 32) = E j) ⦄ := by
  have := usize_big
  have hS := SHORT_val
  unfold sign.tossed.opened sign.tossed.opened_loop
  refine spec_bind (Usize.mul_spec (by scalar_tac)) fun _ e0 => ?_
  clear e0
  refine index_loop _ (fun k (s : Vec U8 × Bool) => text s.1 = ((cut 80 t.val (bytes x.val)).take k).flatMap (·.take 32) ∧ s.1.val.length = 32 * k ∧
    (s.2 = true ↔ ∀ j < k, Tossed.node cshake (GlazeJoined.context (bytes r.channel.sid.val) (nats r.request.set.val)[j]! b.val)
      ((cut 80 t.val (bytes x.val))[j]!.drop 32) ((cut 80 t.val (bytes x.val))[j]!.take 32) = E j)) _ _ _ _ (by simp) (by simp [text]) ?_ ?_
  · rintro l it it' ⟨v, o⟩ hl nx ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [sign.tossed.opened_loop.body, nx, bind_tc_ok, lift, pool.Run.sid, OPENING_eq]
    refine spec_bind (Usize.mul_spec (by scalar_tac)) fun a ea => spec_bind (Usize.add_spec (by scalar_tac)) fun a1 e1 => ?_
    have e1 : a1.val = l.val + 1 := by scalar_tac
    refine spec_bind (Usize.mul_spec (by scalar_tac)) fun a2 e2 => ?_
    have ea : a.val = 80 * l.val := ea
    have e2 : a2.val = 80 * (l.val + 1) := e1 ▸ e2
    refine spec_bind (slice_range _ a a2 (by omega)) fun s es => ?_
    have ls : s.val.length = 80 := by simp [es]; omega
    have cs : (cut 80 t.val (bytes x.val))[l.val]! = bytes s.val := by
      rw [GlazeJoined.Sign.cut_at _ _ _ hl, es, bytes_take, bytes_drop, ea, show a2.val - 80 * l.val = 80 by omega]
    refine spec_bind (vec_at _ l (by omega)) fun i ei => spec_bind (ctx_spec _ i b) fun ctx ec => spec_bind (slice_from s _ (by simp [ls])) fun s1 e3 =>
      spec_bind (slice_to s _ (by simp [ls])) fun s2 e4 => spec_bind (Tossed.Laws.node _ s1 s2 (by simp) (by simp [e3, ls]) (by simp [e4])) fun nd e5 =>
      spec_bind (array_to nd _ (by simp [hS])) fun s3 e6 => spec_bind (hE l hl) fun s5 e7 => ?_
    rw [slice_eq, bind_tc_ok]
    refine spec_bind (slice_to s _ (by simp [ls])) fun s6 e8 => spec_bind (extend_spec v s6 (by simp [e8, h2]; omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
    · rw [List.take_succ_eq_append_getElem (by simpa [cut] using hl), List.flatMap_append, ← h1, ← getElem!_pos (cut 80 t.val (bytes x.val)) _ (by simpa [cut] using hl), cs]
      simp [text, ev, e8, bytes_take]
    · simp [ev, h2, e8, ls]; omega
    · have k : bytes s3.val = Tossed.node cshake (GlazeJoined.context (bytes r.channel.sid.val) (nats r.request.set.val)[l.val]! b.val)
          ((bytes s.val).drop 32) ((bytes s.val).take 32) := by
        rw [e6, bytes_take, e5, hS, List.take_left' (node_length ..), to_slice_val, ec, e3, e4, bytes_drop, bytes_take, ei,
          Glaze.nats_get _ (by omega), getElem!_pos r.request.set.val _ (by omega)]; rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq, h3, Nat.forall_lt_succ_right, cs, ← k, ← e7, bytes_inj]
  · rintro it it' ⟨v, o⟩ nx ⟨h1, h2, h3⟩
    simp only [sign.tossed.opened_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [show text v = _ from h1, List.take_of_length_le (by simp [cut])], h2, h3⟩

/-- The positions of all members. -/
theorem positions_spec (sid : Digest) (b : Usize) (view : Digest) (x : Slice U8) (set : Slice Usize) (hn : set.val.length ≤ 32) (f : ℕ → Option (List ℕ))
    (G : List ℕ → Prop) (hf : ∀ j, relation.tossed.positions sid b view x j ⦃ r => r.map (nats ·.val) = f j.val ∧ ∀ P ∈ r, G (nats P.val) ⦄) :
    sign.tossed.positions sid b view x set ⦃ o => o.map (·.val.map (nats ·.val)) = (nats set.val).mapM f ∧
      ∀ v ∈ o, v.val.length = set.val.length ∧ ∀ P ∈ v.val, G (nats P.val) ⦄ := by
  have := usize_big
  unfold sign.tossed.positions sign.tossed.positions_loop
  refine span_loop stepsSize _ (fun k (v : Vec (Std.Array Usize 11#usize)) => ((nats set.val).take k).mapM f = some (v.val.map (nats ·.val)) ∧ v.val.length = k ∧
    ∀ P ∈ v.val, G (nats P.val)) _ _ _ _ (by simp) ?_ ?_
  · rintro i it it' v - hi nx ⟨h1, h2, h3⟩
    have hi : i.val < set.val.length := by simpa using hi
    simp only [sign.tossed.positions_loop.body, nx, bind_tc_ok]
    refine spec_bind (Slice.index_usize_spec set i (by simpa using hi)) fun j ej => spec_bind (hf j) fun o ⟨e1, e2⟩ => ?_
    have nx : ((nats set.val).take (i.val + 1)).mapM f = (o.map (nats ·.val)).map (v.val.map (nats ·.val) ++ [·]) := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi), mapM_snoc, h1, Option.bind_some, e1, ej]; simp [nats]
    cases o with
    | none =>
      simp only [branch_none, bind_tc_ok, from_residual_eq]
      exact (spec_ok _).2 (.inr ⟨_, rfl, (mapM_none _ _ _ nx).symm, nofun⟩)
    | some P =>
      simp only [branch_some, bind_tc_ok]
      refine spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' ev => (spec_ok _).2 (.inl ⟨_, rfl, by rw [nx, ev]; simp, by simp [ev, h2], fun y hy => ?_⟩)
      rw [ev] at hy
      rcases List.mem_append.1 hy with q | q
      · exact h3 y q
      · rw [List.mem_singleton.1 q]; exact e2 P rfl
  · rintro it it' v nx ⟨h1, h2, h3⟩
    simp only [sign.tossed.positions_loop.body, nx, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1.symm, fun _ e => by cases e; exact ⟨by simpa using h2, h3⟩⟩

end Refine.GlazeLasting.Late
