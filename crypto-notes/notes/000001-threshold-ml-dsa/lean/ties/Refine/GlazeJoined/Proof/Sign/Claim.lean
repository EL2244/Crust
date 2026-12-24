import Refine.GlazeJoined.Proof.Sign.ScoreTop
/-! # The statement of a proof, and the request for Prove -/
noncomputable section
namespace Refine.GlazeJoined.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

theorem four_list (a : Fours) : List.ofFn (fourOf a) = a.val.map fp := by
  refine List.ext_getElem (by simp) fun i h _ => ?_
  have : i < 4 := by simpa using h
  rw [List.getElem_ofFn, fourOf, Glaze.four, getElem!_pos _ _ (by simpa using this)]
theorem four_val (a : Fours) : a.val = [a.val[0]!, a.val[1]!, a.val[2]!, a.val[3]!] := by
  refine List.ext_getElem (by simp) fun i h _ => ?_
  have : i < 4 := by simpa using h
  interval_cases i <;> simp
theorem record_length (r : rows.Row) : (record r).length < 2 ^ 10 := by
  have : ∀ l : List ℤ, (l.flatMap (Glaze.Centred.word 8)).length = l.length * 8 := fun l => flat_length _ _ _ (by simp [Glaze.Centred.word])
  unfold record
  dsimp only
  rw [this]
  simp only [columns, List.length_append, List.length_cons, List.length_nil, ints_length]
  split_ifs <;> simp
theorem le_two (x y : U8) : (UScalar.cast .Usize (core.num.U16.from_le_bytes (Array.make 2#usize [x, y]))).val = number (bytes [x, y]) := by
  rw [show (UScalar.cast .Usize (core.num.U16.from_le_bytes (Array.make 2#usize [x, y]))).val =
    (core.num.U16.from_le_bytes (Array.make 2#usize [x, y])).val by scalar_tac, u16_from_le]; simp
theorem two_at (l : List U8) (i : ℕ) (h : i + 1 < l.length) : [l[i], l[i + 1]] = (l.drop i).take 2 := by
  refine List.ext_getElem (by simp; omega) fun j h1 _ => ?_
  have : j < 2 := by simpa using h1
  interval_cases j <;> simp

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key} (E : Env g A Φ K)
include E
theorem statement_runs (r : pool.Ready) (P : Pool) (hP : P.ready = readyOf r) (b k : Usize) (hb : b.val < 2 ^ 16 ∧ k.val < (setting g A Φ).per)
    (c : sign.Claim) (hw : Canon c.score ∧ Words c.link.val ∧ Words c.tie.val) :
    Runs (sign.statement g r b k c) (P.statement cshake (setting g A Φ) c.party.val b.val k.val (bytes c.content.val) (bytes c.c_tilde.val)
      (fp c.score) (fourOf c.link) (fourOf c.tie)) fun st y => input st = y ∧ InputOk st (setting g A Φ).L ∧ st.numbers = g.follows.numbers ∧
        bytes st.context.val = P.ctx c.party.val b.val ∧ st.link = c.link := by
  have w := E.max
  obtain ⟨p1, p2⟩ := E.sizes.per
  have m1 : b.val * g.row.core.per_block.val ≤ 2 ^ 16 * 306 := Nat.mul_le_mul hb.1.le p2
  rw [per_eq] at hb
  unfold sign.statement Pool.statement Pool.ctx
  simp only [gd, bind_tc_ok, lift, (late_off E.made).2.2.2, hP, readyOf]
  refine rb (Usize.mul_spec (by scalar_tac)) fun a ea => rb (Usize.add_spec (by scalar_tac)) fun t et => rb (hash_bytes_spec E.made) fun n ⟨en, hn⟩ =>
    rb (array_to _ n (by simp; omega)) fun ct ec => ?_
  have rd (x : Fours) (i : Usize) (h : i.val < 4) := Mldsa.read_spec x i h
  refine rb (rd _ _ (by simp)) fun f0 e0 => rb (rd _ _ (by simp)) fun f1 e1 => rb (rd _ _ (by simp)) fun f2 e2 => rb (rd _ _ (by simp)) fun f3 e3 =>
    rb (rd _ _ (by simp)) fun f4 e4 => rb (rd _ _ (by simp)) fun f5 e5 => rb (rd _ _ (by simp)) fun f6 e6 => rb (rd _ _ (by simp)) fun f7 e7 => ?_
  have ev : (Array.make 9#usize [c.score, f0, f1, f2, f3, f4, f5, f6, f7]).to_slice.val = c.score :: c.link.val ++ c.tie.val := by
    rw [four_val c.link, four_val c.tie, e0, e1, e2, e3, e4, e5, e6, e7]; simp
  refine rb (put_fps_spec _ (fp c.score :: List.ofFn (fourOf c.link) ++ List.ofFn (fourOf c.tie)) ⟨?_, by rw [ev, four_list, four_list]; simp⟩ (by simp)) fun v ⟨e8, l8⟩ => ?_
  · rw [ev]; intro x hx
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h | h
    exacts [hw.1, hw.2.1 x h, hw.2.2 x h]
  refine rb (E.given.rows.2.1 _ E.made.row.1).2 fun rc e9 => rb (context_spec _ _ _) fun ctx ex => ?_
  have l9 : rc.val.length < 2 ^ 10 := by have := record_length g.row; rwa [← e9, bytes_length] at this
  refine rb (digest_spec (named "glaze-joined/statement" (by simp)) _ (by simp [ec] at l8 ⊢; omega)) fun d ed => ?_
  refine rb (challenge_spec E.made E.w64 ct (bytes c.c_tilde.val) ⟨by rw [ec, bytes_take, en], by simp [ec, ← en]; omega⟩) fun ch ⟨e10, _⟩ => ?_
  refine Glaze.Runs.bind (E.given.rotates E.w64 r.toss c.party b).2 fun rot _ _ ⟨e11, _⟩ => rb (shifts_spec _ _ _) fun sh ⟨e12, _⟩ =>
    Glaze.Runs.bind (lambda_runs E.w64 _) fun lam _ _ ⟨e13, w13⟩ => Glaze.Runs.bind (upsilon_runs E.w64 _ _) fun up _ _ ⟨e14, w14⟩ => ?_
  rw [u32_cast b (by omega)] at ex
  refine Glaze.Runs.ok ⟨?_, ⟨E.made.follows.numbers.2, w14, fun x hx => ?_⟩, rfl, ex, rfl⟩
  · simp only [input, ex, ed, e10, e11, e12, e13, e14, usize_cast_u64, et, ea, E.made.follows.numbers.1, parts, to_slice_val, Array.make, Array.from_val,
      List.map_cons, List.map_nil, deref_val, Glaze.two_bytes, ec, bytes_take, en, e9, show bytes v.val = _ from e8]
    rfl
  · simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | (h | h) | h
    exacts [hw.1, w13 x h, hw.2.2 x h, hw.2.1 x h]

theorem Env.depth : Glaze.depth g.row.core.per_block.val ≤ 9 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (E.sizes.per.2.trans (by norm_num))
def callOf (c : sign.Call) : ℕ × Bytes × List Bytes × Bytes × List F := (c.k.val, text c.sum, strs c.path.val, text c.seeds, c.scores.val.map fp)
theorem read_call_spec (msg : Slice U8) (hm : msg.length < 2 ^ 32) : sign.read_call g msg ⦃ o =>
    o.map callOf = Pool.readCall (setting g A Φ) (bytes msg.val) ∧ ∀ c ∈ o, c.sum.val.length < 2 ^ 32 ∧
      c.seeds.val.length = (setting g A Φ).secret * (setting g A Φ).signers ∧ c.scores.val.length = (setting g A Φ).signers ∧ Words c.scores.val ⦄ := by
  have w := E.max
  have hH := HEAD_val
  have hd := E.depth
  have hs := E.secret
  have := E.sizes.signers
  obtain ⟨kp, kl⟩ := E.kl
  unfold sign.read_call Pool.readCall glaze_proof.pack.fp_bytes
  simp only [gd, bind_tc_ok, lift, bind_assoc, to_vec_eq]
  refine spec_bind (depth_spec E.w64 _ (by have := E.sizes.per; omega)) fun d ed => spec_bind (Usize.add_spec (by scalar_tac)) fun a ea =>
    spec_bind (cells_bytes_spec E.made) fun cb ecb => ?_
  have : cb.val ≤ 2816 := by rw [ecb, Setting.cb, kp]; omega
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun a1 e1 => spec_bind (Usize.mul_spec (by scalar_tac)) fun a2 e2 =>
    spec_bind (Usize.add_spec (by scalar_tac)) fun a3 e3 => spec_bind (seed_bytes_spec E.made) fun n en => ?_
  have m1 : n.val * g.row.core.signers.val ≤ 64 * 25 := Nat.mul_le_mul (by omega) (by omega)
  have hB : (UScalar.cast .Usize glaze_proof.field.BITS).val = 44 := by simp [glaze_proof.field.BITS]
  refine spec_bind (Usize.mul_spec (by scalar_tac)) fun a4 e4 => spec_bind (Usize.add_spec (by scalar_tac)) fun a5 e5 =>
    spec_bind (Usize.mul_spec (by rw [hB]; scalar_tac)) fun a6 e6 => spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp)) fun a7 e7 => ?_
  simp only [hB, show (8#usize).val = 8 from rfl, show (2#usize).val = 2 from rfl, show (64#usize).val = 64 from rfl] at e6 e7 ea e2
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun a8 e8 => ?_
  simp only [per_eq, signers_eq, ← ed, ← ecb, ← en, ← e4]
  split
  · refine (spec_ok _).2 ⟨?_, nofun⟩
    rw [show guard _ = none from if_neg (by simp; scalar_tac)]; rfl
  have hl : msg.val.length = a8.val := by scalar_tac
  rw [show guard _ = some () from if_pos (by simp; omega)]
  refine spec_bind (Slice.index_usize_spec msg _ (by scalar_tac)) fun x ex => spec_bind (Usize.add_spec (by scalar_tac)) fun i ei =>
    spec_bind (Slice.index_usize_spec msg _ (by scalar_tac)) fun y ey => spec_bind (slice_range msg a a1 (by omega)) fun s1 q1 =>
    spec_bind (slice_range msg a1 a3 (by omega)) fun s2 q2 => spec_bind (arrays_spec s2) fun pa q3 =>
    spec_bind (slice_range msg a3 a5 (by omega)) fun s4 q4 => spec_bind (slice_from msg a5 (by omega)) fun s5 q5 =>
    spec_bind (get_fps_spec E.w64 s5 (by simp [q5]; scalar_tac) _) fun o ⟨q6, q7⟩ => ?_
  have k5 : ((((bytes msg.val).drop 14).drop (cb.val + 64 * d.val)).drop a4.val) = bytes s5.val := by
    rw [q5, bytes_drop, List.drop_drop, List.drop_drop]; congr 1; omega
  rw [k5, ← q6]
  cases o with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 ⟨rfl, nofun⟩
  | some sc =>
    simp only [branch_some, bind_tc_ok]
    refine (spec_ok _).2 ⟨congrArg some ?_, ?_⟩
    · have l2 : s2.length / 64 = d.val := by simp [q2]; omega
      have i1 : i.val = 12 + 1 := by scalar_tac
      simp only [callOf, le_two]
      simp only [ex, ey, hH, i1, two_at msg.val 12 (by omega), q3, l2, text, vec_mk_val, q1, q2, q4, bytes_take, bytes_drop, List.drop_drop,
        Prod.mk.injEq, true_and, and_true]
      refine ⟨by congr 2 <;> omega, ?_, by congr 2 <;> omega⟩
      refine List.map_congr_left fun j hj => ?_
      have := List.mem_range.1 hj
      rw [List.drop_take, List.take_take, min_eq_left (by omega), List.drop_drop, List.drop_drop]; congr 2; omega
    · rintro _ ⟨⟩
      exact ⟨by simp [q1]; omega, by simp [q4]; omega, (q7 _ rfl).2, (q7 _ rfl).1⟩

end Refine.GlazeJoined.Sign
