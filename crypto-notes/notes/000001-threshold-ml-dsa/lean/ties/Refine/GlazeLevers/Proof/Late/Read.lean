import Refine.GlazeLevers.Statement.LateLaws
import Refine.GlazeLevers.Proof.Late.Rules
/-! # What the late steps read from requests -/
noncomputable section
namespace Refine.GlazeLevers.Late
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Late
open Common (Bytes)
open Glaze (F Four Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs two)
open GlazeJoined (Words Fours Digest Key cut packF unpackF keyOf setting Setting)
open GlazeJoined.Sign (rb slice_range slice_from slice_to vec_range vec_full array_to vec_at vec_mut vec_at' at_map HEAD_val LINK_val le_two two_at four_list four_val
  mapM_snoc mapM_none branch_ok branch_err gd kd zd zn)
open glaze_proof.field (Fp)
open _root_.Refine.GlazeLevers.Sign
open GlazeLasting.Sign (View Asked Taken Run Premises orElse after keep readCall)
open glaze_lasting.error (Abort)
open _root_.Refine.GlazeLasting.Relation (Short)
open GlazeSamples.Score (input InputOk)
open Strings (front)
open MoulinUnaided.Wire (Holding)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

variable [Ext]
theorem read_links_spec (w64 : Words64) (b : Slice U8) (t : ℕ) (h : t ≤ 32 ∧ b.val.length = 22 * t) : sign.read_links b ⦃ o =>
    o.map (·.val.map fourOf) = ((cut 22 t (bytes b.val)).mapM fun x => (unpackF 4 x).map Glaze.four) ∧
    ∀ v ∈ o, v.val.length = t ∧ ∀ x ∈ v.val, Words x.val ⦄ := GlazeLasting.Late.read_links_spec w64 b t h
theorem back_spec (x : Fours) (hx : Words x.val) : sign.back x ⦃ r => Holding r.val (List.ofFn (fourOf x)) ⦄ := GlazeLasting.Late.back_spec x hx
theorem sum_links (links : Slice Fours) (n : Usize) (hn : n.val = 4 * links.val.length) (h : ∀ x ∈ links.val, Words x.val) :
    sign.steps.Pool.weighed_loop ⟨0#usize, n⟩ links (Array.repeat 4#usize glaze_proof.field.Fp.ZERO) ⦃ r =>
      Words r.val ∧ fourOf r = (links.val.map fourOf).sum ⦄ := GlazeLasting.Late.sum_links links n hn h
theorem link_spec (e : Vec Fp) (a : Usize) (ha : a.val < e.val.length) (he : Words e.val) (lam mu : Fours) (h : Words lam.val ∧ Words mu.val) :
    sign.steps.Pool.called_loop1 ⟨0#usize, 4#usize⟩ e a lam mu ⦃ r => Words r.val ∧ fourOf r = fun j => fourOf mu j + fourOf lam j * fp e.val[a.val] ⦄ :=
  GlazeLasting.Late.link_spec e a ha he lam mu h

def askedOf (c : sign.Asked) : Asked := ⟨c.k.val, c.group.val, text c.sum, strs c.path.val, text c.seeds, c.scores.val.map fp⟩
theorem read_call_spec (w64 : Words64) {g : glaze_joined.keys.Group} {A Φ} (h : Built g A Φ)
    (hdepth : glaze_lasting.strings.depth g.row.core.per_block ⦃ r => r.val = Glaze.depth g.row.core.per_block.val ⦄) (msg : Slice U8) (hm : msg.length < 2 ^ 32) :
    sign.read_call g msg ⦃ o => o.map askedOf = readCall (setting g A Φ) (bytes msg.val) ∧ ∀ c ∈ o, c.sum.val.length < 2 ^ 32 ∧
      c.seeds.val.length = 32 * g.row.core.signers.val ∧ c.scores.val.length = g.row.core.signers.val ∧ Words c.scores.val ⦄ := by
  have w := w64.max
  have hH := HEAD_val
  have hd := depth_le h
  have := h.sizes.signers
  have kl := h.shape.1
  unfold sign.read_call readCall
  simp only [gd, bind_tc_ok, lift, to_vec_eq]
  refine spec_bind hdepth fun d ed => spec_bind (Usize.add_spec (by scalar_tac)) fun a ea => spec_bind h.cells_bytes fun cb ecb => ?_
  have : cb.val ≤ 2816 := by rw [ecb, Setting.cb]; omega
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun a1 e1 => spec_bind (Usize.mul_spec (by scalar_tac)) fun a2 e2 =>
    spec_bind (Usize.add_spec (by scalar_tac)) fun a3 e3 => spec_bind (Usize.mul_spec (by scalar_tac)) fun a4 e4 =>
    spec_bind (Usize.add_spec (by scalar_tac)) fun a5 e5 => spec_bind (fp_bytes_spec _ (by omega)) fun a7 e7 =>
    spec_bind (Usize.add_spec (by scalar_tac)) fun a8 e8 => spec_bind (Usize.add_spec (by scalar_tac)) fun a9 e9 => ?_
  simp only [show (32#usize).val = 32 from rfl, show (2#usize).val = 2 from rfl, show (64#usize).val = 64 from rfl] at ea e2 e4 e9
  simp only [GlazeJoined.Sign.per_eq, GlazeJoined.Sign.signers_eq, ← ed, ← ecb, ← e4, ← e7]
  split
  · refine (spec_ok _).2 ⟨?_, nofun⟩
    rw [show guard _ = none from if_neg (by simp; scalar_tac)]; rfl
  have hl : msg.val.length = a9.val := by scalar_tac
  rw [show guard _ = some () from if_pos (by simp; omega)]
  refine spec_bind (Slice.index_usize_spec msg _ (by scalar_tac)) fun x ex => spec_bind (Usize.add_spec (by scalar_tac)) fun i ei =>
    spec_bind (Slice.index_usize_spec msg _ (by scalar_tac)) fun y ey => spec_bind (Slice.index_usize_spec msg _ (by scalar_tac)) fun x' ex' =>
    spec_bind (Usize.add_spec (by scalar_tac)) fun i' ei' => spec_bind (Slice.index_usize_spec msg _ (by scalar_tac)) fun y' ey' =>
    spec_bind (slice_range msg a a1 (by omega)) fun s1 q1 =>
    spec_bind (slice_range msg a1 a3 (by omega)) fun s2 q2 => spec_bind (GlazeJoined.arrays_spec s2) fun pa q3 =>
    spec_bind (slice_range msg a3 a5 (by omega)) fun s4 q4 => spec_bind (slice_range msg a5 a8 (by omega)) fun s5 q5 =>
    spec_bind (GlazeJoined.get_fps_spec w64 s5 (by simp [q5]; scalar_tac) _) fun o ⟨q6, q7⟩ => ?_
  have k5 : ((((bytes msg.val).drop 14).drop (cb.val + 64 * d.val)).drop a4.val).take a7.val = bytes s5.val := by
    rw [q5, bytes_take, bytes_drop, List.drop_drop, List.drop_drop]; congr 2 <;> omega
  rw [k5, ← q6]
  cases o with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 ⟨rfl, nofun⟩
  | some sc =>
    simp only [branch_some, bind_tc_ok]
    refine (spec_ok _).2 ⟨congrArg some ?_, ?_⟩
    · have l2 : s2.length / 64 = d.val := by simp [q2]; omega
      have i1 : i.val = 12 + 1 := by scalar_tac
      have i2 : i'.val = a8.val + 1 := by scalar_tac
      simp only [askedOf, le_two]
      simp only [ex, ey, ex', ey', hH, i1, i2, two_at msg.val 12 (by omega), two_at msg.val a8.val (by omega), q3, l2, text, vec_mk_val, q1, q2, q4,
        bytes_take, bytes_drop, List.drop_drop, Asked.mk.injEq, true_and, and_true]
      refine ⟨?_, by congr 2 <;> omega, ?_, by congr 2 <;> omega⟩
      · rw [List.take_of_length_le (by simp; omega)]; congr 2; omega
      refine List.map_congr_left fun j hj => ?_
      have := List.mem_range.1 hj
      rw [List.drop_take, List.take_take, min_eq_left (by omega), List.drop_drop, List.drop_drop]; congr 2; omega
    · rintro _ ⟨⟩
      exact ⟨by simp [q1]; omega, by simp [q4]; omega, (q7 _ rfl).2, (q7 _ rfl).1⟩

/-- The commitments to all seeds of pads. -/
theorem cms_spec (r : pool.Run) (b : Usize) (seeds : Vec U8) (hs : seeds.val.length = 32 * r.request.set.val.length) (hn : r.request.set.val.length ≤ 32)
    (v : Vec Digest) (hv : v.val = []) :
    sign.steps.Pool.called_loop0 ⟨0#usize, r.request.set.len⟩ b seeds r.request.set r.request.layout r.request.plan r.request.numbers r.request.far r.request.ahead r.request.key
      r.request.name r.request.store r.request.form r.load r.place r.channel r.coins r.tosses r.later r.pairs r.session r.chain r.programs r.tossed r.pieces r.round r.listed r.toss
      r.ready r.spare r.request.set v ⦃ c => strs c.val = ((nats r.request.set.val).zip (cut 32 r.request.set.val.length (text seeds))).map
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

end Refine.GlazeLevers.Late
