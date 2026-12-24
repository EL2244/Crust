import Refine.GlazeLasting.Statement.Late
import Rust.GlazeLastingSign.Funs
import Refine.GlazeLasting.Proof.Use.Group
import Refine.GlazeJoined.Proof.Sign.AnswerTop
import Refine.MoulinUnaided.Proof.CoreBytes
/-! # What the late steps read from requests -/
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
open Sign (Asked readCall)

theorem residual (T : Type) (e : error.Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame error.Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem check_eq (e : error.Abort) (b : Bool) : error.check e b = ok (if b then .Ok () else .Err e) := by
  unfold error.check; cases b <;> simp [ct.open]
theorem fp_bytes_spec (n : Usize) (h : n.val < 2 ^ 24) : glaze_proof.pack.fp_bytes n ⦃ r => r.val = (44 * n.val + 7) / 8 ⦄ := by
  have := usize_big
  have hB : (UScalar.cast .Usize glaze_proof.field.BITS).val = 44 := by simp [glaze_proof.field.BITS]
  unfold glaze_proof.pack.fp_bytes
  simp only [lift, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by rw [hB]; scalar_tac)) fun a ea => spec_mono (core.num.Usize.div_ceil_spec _ _ (by simp)) fun r er => ?_
  simp only [hB, show (8#usize).val = 8 from rfl] at ea er
  omega

variable [Ext]
theorem read_links_spec (w64 : Words64) (b : Slice U8) (t : ℕ) (h : t ≤ 32 ∧ b.val.length = 22 * t) : sign.read_links b ⦃ o =>
    o.map (·.val.map fourOf) = ((cut 22 t (bytes b.val)).mapM fun x => (unpackF 4 x).map Glaze.four) ∧
    ∀ v ∈ o, v.val.length = t ∧ ∀ x ∈ v.val, Words x.val ⦄ := by
  have := usize_big
  have hL := LINK_val
  unfold sign.read_links sign.read_links_loop
  refine spec_bind (Usize.div_spec _ (by omega)) fun n0 e0 => spec_bind (Usize.div_spec _ (by omega)) fun n e1 => ?_
  have en : n.val = t := by rw [e1, hL]; simp [h.2]
  clear e0 e1
  subst en
  generalize hf : (fun x => (unpackF 4 x).map Glaze.four) = f
  refine span_loop stepsSize _ (fun k (v : Vec Fours) => ((cut 22 n.val (bytes b.val)).take k).mapM f = some (v.val.map fourOf) ∧ v.val.length = k ∧
    ∀ x ∈ v.val, Words x.val) _ _ _ _ (by simp) ?_ ?_
  · rintro i it it' v - hi nx ⟨h1, h2, h3⟩
    simp only [sign.read_links_loop.body, nx, bind_tc_ok]
    refine spec_bind (Usize.mul_spec (by rw [hL]; scalar_tac)) fun a ea => spec_bind (Usize.add_spec (by scalar_tac)) fun j ej => ?_
    have ej : j.val = i.val + 1 := ej
    refine spec_bind (Usize.mul_spec (by rw [hL]; scalar_tac)) fun c ec => ?_
    rw [hL] at ea ec
    refine spec_bind (slice_range b a c (by omega)) fun s es => spec_bind (GlazeJoined.get_fps_spec w64 s (by simp [es]; omega) _) fun o ⟨e1, e2⟩ => ?_
    have nx : ((cut 22 n.val (bytes b.val)).take (i.val + 1)).mapM f = (o.map fun x => Glaze.four (x.val.map fp)).map (v.val.map fourOf ++ [·]) := by
      rw [List.take_succ_eq_append_getElem (by simpa [cut] using hi), mapM_snoc, h1, ← hf]
      simp only [cut, List.getElem_map, List.getElem_range, Option.bind_some]
      rw [show ((bytes b.val).drop (22 * i.val)).take 22 = bytes s.val by
        rw [es, bytes_take, bytes_drop, show c.val - a.val = 22 by omega, ea, Nat.mul_comm], ← show _ = unpackF 4 _ from e1]
      cases o <;> rfl
    cases o with
    | none =>
      simp only [branch_none, bind_tc_ok, from_residual_eq]
      exact (spec_ok _).2 (.inr ⟨_, rfl, (mapM_none _ _ _ nx).symm, nofun⟩)
    | some x =>
      obtain ⟨w, l⟩ := e2 x rfl
      have l : x.val.length = 4 := l
      simp only [branch_some, bind_tc_ok]
      refine spec_bind (vec_at x _ (by simp [l])) fun f0 g0 => spec_bind (vec_at x _ (by simp [l])) fun f1 g1 => spec_bind (vec_at x _ (by simp [l])) fun f2 g2 =>
        spec_bind (vec_at x _ (by simp [l])) fun f3 g3 => spec_bind (alloc.vec.Vec.push_spec v _ (by omega)) fun v' ev => ?_
      have ex : (Array.make 4#usize [f0, f1, f2, f3] : Fours).val = x.val := List.ext_getElem (by simp [l]) fun i h _ => by
        have : i < 4 := by simpa using h
        interval_cases i <;> simp [g0, g1, g2, g3]
      refine (spec_ok _).2 (.inl ⟨_, rfl, by rw [nx, ev, List.map_append, List.map_singleton, fourOf, ex]; rfl, by simp [ev, h2], fun y hy => ?_⟩)
      rw [ev] at hy
      rcases List.mem_append.1 hy with q | q
      · exact h3 y q
      · rw [List.mem_singleton.1 q, ex]; exact w
  · rintro it it' v nx ⟨h1, h2, h3⟩
    simp only [sign.read_links_loop.body, nx, bind_tc_ok]
    rw [List.take_of_length_le (by simp [cut])] at h1
    exact (spec_ok _).2 ⟨_, rfl, h1.symm, fun _ e => by cases e; exact ⟨by simpa using h2, h3⟩⟩

theorem spans_spec (w : Usize.max = 2 ^ 64 - 1) (msg : Slice U8) (hm : msg.length < 2 ^ 32) (n : Usize) (hn : n.val ≤ 2 ^ 10) :
    sign.spans msg n ⦃ o => o.map (·.val.map (piece (bytes msg.val))) = GlazeJoined.Pool.framed n.val (bytes msg.val) ∧
      ∀ v ∈ o, v.val.length = n.val ∧ ∀ s ∈ v.val, s.1.val ≤ s.2.val ∧ s.2.val ≤ msg.val.length ⦄ :=
  GlazeJoined.Sign.spans_spec w msg hm 0#usize n (by simp) hn

theorem four_at (a : Fours) (j : Fin 4) : fourOf a j = fp a.val[j.val]! := by simp [fourOf, Glaze.four]
theorem back_spec (x : Fours) (hx : Words x.val) : sign.back x ⦃ r => MoulinUnaided.Wire.Holding r.val (List.ofFn (fourOf x)) ⦄ := by
  unfold sign.back sign.back_loop
  refine spec_mono (fill_loop _ (fun j (v : U64) => v.val = (fp x.val[j]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 4 := hi
    simp only [sign.back_loop.body, e, bind_tc_ok]
    refine spec_bind (Array.index_usize_spec x i (by simpa using hi)) fun f ef => spec_bind (Glaze.to_u64_spec f (hx _ (ef ▸ List.getElem_mem _))) fun u eu =>
      spec_bind (Refine.Moulin.fp_reduce_spec u) fun v ⟨v1, v2⟩ => ?_
    step as ⟨y', ey⟩
    refine ⟨_, ?_, by rw [ey]⟩
    rw [getElem!_pos _ _ (by simpa using hi), ← ef]
    have := congrArg ZMod.val v2
    rw [eu, ZMod.natCast_zmod_val, Refine.Moulin.fpOf, ZMod.val_cast_of_lt v1] at this
    exact this
  · intro it it' y e; simp [sign.back_loop.body, e]
  · rintro r ⟨k, -⟩
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < 4 := by simpa using h1
    have := k i (Nat.zero_le _) hi
    rw [getElem!_pos _ _ (by simpa using hi)] at this
    simp only [nats, List.getElem_map, List.getElem_ofFn, this, four_at]

theorem words_set {s : Fours} (a : Words s.val) (j : Usize) {u} (c : Canon u) : Words (s.set j u).val := fun v hv => by
  rcases List.mem_or_eq_of_mem_set (by simpa using hv) with q | rfl
  exacts [a v q, c]
theorem zero_words : Words (Array.repeat 4#usize glaze_proof.field.Fp.ZERO).val := fun x hx => by
  rw [Array.repeat_val] at hx; rw [List.eq_of_mem_replicate hx]; exact Glaze.zero_canon
/-- The sum of all shares of the link. -/
theorem sum_links (links : Slice Fours) (n : Usize) (hn : n.val = 4 * links.val.length) (h : ∀ x ∈ links.val, Words x.val) :
    sign.steps.Pool.weighed_loop ⟨0#usize, n⟩ links (Array.repeat 4#usize glaze_proof.field.Fp.ZERO) ⦃ r =>
      Words r.val ∧ fourOf r = (links.val.map fourOf).sum ⦄ := by
  unfold sign.steps.Pool.weighed_loop
  refine index_loop _ (fun k (r : Fours) => Words r.val ∧ ∀ j : Fin 4, fourOf r j = ((links.val.take (k / 4)).map fourOf).sum j +
    if j.val < k % 4 then fourOf links.val[k / 4]! j else 0) _ _ _ _ (by simp) ⟨zero_words, fun j => by fin_cases j <;> simp [four_at, Glaze.zero_fp]⟩ ?_ ?_
  · rintro x it it' s hx nx ⟨a, b⟩
    have hx : x.val < n.val := hx
    have hl : x.val / 4 < links.val.length := by omega
    simp only [sign.steps.Pool.weighed_loop.body, nx, bind_tc_ok]
    refine spec_bind (Usize.rem_spec x (by simp)) fun j ej => ?_
    have ej : j.val = x.val % 4 := ej
    have hj : j.val < 4 := by omega
    refine spec_bind (Array.index_mut_usize_spec s j (by simpa using hj)) ?_
    rintro ⟨f, back⟩ ⟨ef, rfl⟩
    refine spec_bind (Usize.div_spec x (by simp)) fun l el => spec_bind (Usize.rem_spec x (by simp)) fun j' ej' => ?_
    have el : l.val = x.val / 4 := el
    obtain rfl : j = j' := UScalar.eq_of_val_eq (ej.trans (Eq.symm ej'))
    refine spec_bind (Slice.index_usize_spec links l (by simpa [el] using hl)) fun y ey => spec_bind (Array.index_usize_spec y j (by simpa using hj)) fun z ez =>
      spec_bind (Glaze.add_assign_spec f z (a _ (ef ▸ List.getElem_mem _)) (h y (ey ▸ List.getElem_mem _) _ (ez ▸ List.getElem_mem _))) fun u ⟨c, e⟩ =>
      (spec_ok _).2 ⟨_, rfl, words_set a j c, fun i => ?_⟩
    have ey' : links.val[x.val / 4]! = y := by rw [getElem!_pos links.val _ hl, ey]; simp only [el]
    have bi := b i
    have now : fourOf (s.set j u) i = ((links.val.take (x.val / 4)).map fourOf).sum i + if i.val < j.val + 1 then fourOf y i else 0 := by
      rw [four_at s, ey', ← ej] at bi
      by_cases q : j.val = i.val
      · rw [if_neg (by omega), add_zero] at bi
        rw [if_pos (by omega), ← bi, four_at, four_at y]
        simp [← q, hj, e, ef, ez]
      · rw [show (if i.val < j.val + 1 then fourOf y i else 0) = _ from if_congr (show _ ↔ i.val < j.val by omega) rfl rfl, ← bi, four_at]
        simp [List.getElem_set_ne q]
    rw [now]
    by_cases q : j.val = 3
    · rw [show (x.val + 1) / 4 = x.val / 4 + 1 by omega, show (x.val + 1) % 4 = 0 by omega, if_neg (Nat.not_lt_zero _), if_pos (by omega),
        List.take_succ_eq_append_getElem hl, List.map_append, List.sum_append, ← getElem!_pos links.val _ hl, ey']
      simp
    · rw [show (x.val + 1) / 4 = x.val / 4 by omega, show (x.val + 1) % 4 = j.val + 1 by omega, ey']
  · rintro it it' s nx ⟨a, b⟩
    simp only [sign.steps.Pool.weighed_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, a, funext fun j => ?_⟩
    rw [b j, hn, if_neg (by omega), add_zero, List.take_of_length_le (by omega)]
/-- The own share of the link. -/
theorem link_spec (e : Vec Fp) (a : Usize) (ha : a.val < e.val.length) (he : Words e.val) (lam mu : Fours) (h : Words lam.val ∧ Words mu.val) :
    sign.steps.Pool.called_loop1 ⟨0#usize, 4#usize⟩ e a lam mu ⦃ r => Words r.val ∧ fourOf r = fun j => fourOf mu j + fourOf lam j * fp e.val[a.val] ⦄ := by
  unfold sign.steps.Pool.called_loop1
  refine index_loop _ (fun k (s : Fours) => Words s.val ∧ ∀ j : Fin 4, fourOf s j = fourOf mu j + if j.val < k then fourOf lam j * fp e.val[a.val] else 0)
    _ _ _ _ (by simp) ⟨h.2, by simp⟩ ?_ ?_
  · rintro j it it' s hj nx ⟨c, b⟩
    have hj : j.val < 4 := hj
    simp only [sign.steps.Pool.called_loop1.body, nx, bind_tc_ok]
    refine spec_bind (Array.index_mut_usize_spec s j (by simpa using hj)) ?_
    rintro ⟨x, back⟩ ⟨ex, rfl⟩
    refine spec_bind (Array.index_usize_spec lam j (by simpa using hj)) fun z ez => spec_bind (vec_at e a ha) fun y ey =>
      spec_bind (Glaze.mul_spec z y (h.1 _ (ez ▸ List.getElem_mem _)) (he _ (ey ▸ List.getElem_mem _))) fun m ⟨cm, fm⟩ =>
      spec_bind (Glaze.add_assign_spec x m (c _ (ex ▸ List.getElem_mem _)) cm) fun u ⟨cu, eu⟩ => (spec_ok _).2 ⟨_, rfl, words_set c j cu, fun i => ?_⟩
    have := b i
    rw [four_at s] at this
    by_cases q : j.val = i.val
    · rw [if_neg (by omega), add_zero] at this
      rw [if_pos (by omega), ← this, ← ey, four_at, four_at lam]
      simp [← q, hj, eu, fm, ex, ez]
    · rw [show (if i.val < j.val + 1 then fourOf lam i * fp e.val[a.val] else 0) = _ from if_congr (show _ ↔ i.val < j.val by omega) rfl rfl, ← this, four_at]
      simp [List.getElem_set_ne q]
  · rintro it it' s nx ⟨a, b⟩
    simp only [sign.steps.Pool.called_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a, funext fun j => by rw [b j, if_pos (show j.val < (4#usize).val from j.isLt)]⟩

def askedOf (c : sign.Asked) : Asked := ⟨c.k.val, c.group.val, text c.sum, strs c.path.val, text c.seeds, c.scores.val.map fp⟩
theorem depth_le {g : glaze_joined.keys.Group} {A Φ} (h : Built g A Φ) : Glaze.depth g.row.core.per_block.val ≤ 9 :=
  (Nat.clog_le_iff_le_pow (by norm_num)).2 (h.sizes.per.2.trans (by norm_num))
theorem read_call_spec (w64 : Words64) {g : glaze_joined.keys.Group} {A Φ} (h : Built g A Φ)
    (hdepth : strings.depth g.row.core.per_block ⦃ r => r.val = Glaze.depth g.row.core.per_block.val ⦄) (msg : Slice U8) (hm : msg.length < 2 ^ 32) :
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

end Refine.GlazeLasting.Late
