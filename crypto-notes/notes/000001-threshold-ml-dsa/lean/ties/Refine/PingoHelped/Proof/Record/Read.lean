import Refine.PingoHelped.Proof.Record.Public
import Refine.PingoHelped.Proof.Record.Rows
import Refine.PingoHelped.Proof.Pieces
import Refine.Pingo.Proof.Store.Table
import Refine.Pingo.Proof.Glue
/-! # The group of a record -/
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
open Refine.Pingo.Sto Refine.Pingo.Gl
open Fips204 (ml65)
set_option maxRecDepth 20000

theorem records : Records := by
  intro hw p x hp hv did b
  have sm := hv.small
  obtain ⟨-, -, hnamed, -⟩ := listed hw p x hp hv
  unfold key.Group.read rows.Plan.impl.row
  simp only [bind_tc_ok]
  step with Refine.Pingo.reader_new_spec b as ⟨r, _, h0⟩
  generalize hs : bytes b.val = s at h0
  refine read_then (Refine.Pingo.array_spec h0 64#usize) (fun c => ?_) fun a1 r1 c1 e1 h1 => ?_
  · simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, recorded, run_bind, run_take, if_neg (show ¬ 64 ≤ s.length from c), Option.bind_eq_bind, Option.bind_some, spec_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (Refine.Pingo.array_spec h1 64#usize) (fun c => ?_) fun a2 r2 c2 e2 h2 => ?_
  · simp only [show (64#usize).val = 64 from rfl] at c c1
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, recorded, run_bind, run_take, if_pos c1, if_neg c, Option.bind_eq_bind, Option.bind_some, spec_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (Refine.Pingo.take_spec h2 64#usize) (fun c => ?_) fun a3 r3 c3 e3 h3 => ?_
  · simp only [show (64#usize).val = 64 from rfl] at c c1 c2
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, recorded, run_bind, run_take, if_pos c1, if_pos c2, if_neg c, Option.bind_eq_bind, Option.bind_some, spec_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (Refine.Pingo.array_spec h3 64#usize) (fun c => ?_) fun a4 r4 c4 e4 h4 => ?_
  · simp only [show (64#usize).val = 64 from rfl] at c c1 c2 c3
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, recorded, run_bind, run_take, if_pos c1, if_pos c2, if_pos c3, if_neg c, Option.bind_eq_bind, Option.bind_some, spec_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (Refine.Pingo.array_spec h4 32#usize) (fun c => ?_) fun a5 r5 c5 e5 h5 => ?_
  · simp only [show (64#usize).val = 64 from rfl, show (32#usize).val = 32 from rfl] at c c1 c2 c3 c4
    simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, recorded, run_bind, run_take, if_pos c1, if_pos c2, if_pos c3, if_pos c4, if_neg c, Option.bind_eq_bind, Option.bind_some, spec_ok]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, image_eq]
  simp only [show (64#usize).val = 64 from rfl, show (32#usize).val = 32 from rfl] at c1 c2 c3 c4 c5 e1 e2 e3 e4 e5 h5
  simp only [recorded, image', run_bind, run_take, if_pos c1, if_pos c2, if_pos c3, if_pos c4, if_pos c5, Option.bind_eq_bind, Option.bind_some]
  step with (fraction_len_spec hp).1 as ⟨n, en⟩
  rw [← en]
  refine read_then (Refine.Pingo.take_spec h5 n) (fun c => ?_) fun a6 r6 c6 e6 h6 => ?_
  · simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, if_neg c, spec_ok, Option.bind_some]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, if_pos c6, run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  step with fraction_spec hw hp a6 as ⟨u, hu⟩
  rw [e6] at hu
  generalize g6 : getBits _ (List.take n.val _) = o at hu
  rcases o with _ | steps <;> rcases u with u | u
  · exact hu.elim
  · cases (show u = _ from hu); simp only [branch_err, residual_err, bind_tc_ok, Option.elim, spec_ok, Option.bind_some]
  swap; · exact hu.elim
  simp only [branch_ok, bind_tc_ok, Option.elim, run_bind, run_take, Option.bind_eq_bind, Option.bind_some]
  refine read_then (Refine.Pingo.take_spec h6 4416#usize) (fun c => ?_) fun a7 r7 c7 e7 h7 => ?_
  · simp only [uncurry_apply_pair, branch_err, residual_err, bind_tc_ok, if_neg (show ¬ 4416 ≤ _ from c), spec_ok, Option.bind_some]
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, if_pos (show 4416 ≤ _ from c7), run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  step with image_spec hw a7 as ⟨w, hw'⟩
  rw [e7] at hw'
  simp only [show (4416#usize).val = 4416 from rfl] at c7 e7 h7 hw'
  generalize g7 : getBits _ (List.take 4416 _) = o at hw'
  rcases o with _ | t
  · rcases w with w | w
    · exact hw'.elim
    · cases (show w = _ from hw'); simp only [branch_err, residual_err, bind_tc_ok, Option.elim, spec_ok, Option.bind_some]
  simp only [Option.elim, run_bind, run_need, Option.bind_eq_bind, Option.bind_some] at hw' ⊢
  by_cases cq : ∀ v ∈ t, v < Common.q
  swap
  · rw [if_neg cq] at hw' ⊢
    rcases w with w | w
    · exact hw'.elim
    · cases (show w = _ from hw'); simp only [branch_err, residual_err, bind_tc_ok, spec_ok, Option.bind_some]
  rw [if_pos cq] at hw' ⊢
  rcases w with w | w
  swap; · exact hw'.elim
  obtain ⟨w1, w2, -⟩ := hw'
  simp only [branch_ok, bind_tc_ok, run_pure', run_done, Option.bind_some]
  step with Refine.Pingo.done_spec h7 as ⟨o, ho⟩
  split at ho <;> rename_i ce <;> subst ho
  swap; · simp only [branch_err, residual_err, bind_tc_ok, spec_ok, if_neg ce]
  simp only [branch_ok, bind_tc_ok, if_pos ce, run_pure']
  generalize hx : Record.mk _ _ _ _ _ steps t = y
  simp only [array_ne, bind_tc_ok]
  have : decide (a1 ≠ did) = true ↔ List.take 64 s ≠ bytes did.val := by rw [← e1, decide_eq_true_eq, ne_eq, ne_eq, bytes_inj, Array.eq_iff]
  split
  · next cc => exact (spec_ok _).2 (by rw [if_neg (this.1 cc)])
  next cc =>
  simp only [if_pos (not_not.1 (mt this.2 cc))]
  obtain ⟨l6, -, p6⟩ := (Refine.Pingo.getBits_iff ..).1 g6
  obtain ⟨l7, -, p7⟩ := (Refine.Pingo.getBits_iff ..).1 g7
  rw [List.length_replicate] at l6
  step with public_spec a5 w.deref y (hx ▸ e5) (by rw [deref_val, ← hx]; exact w1) (fun c hc => by
    rw [← hx, getElem!_pos t c (by omega)]; exact cq _ (List.getElem_mem _)) as ⟨q, p1, p2, p3, p4, p5, p6', p7', p8, p9⟩
  step with derive_line hp.1 sm.line as ⟨e, d1, d2⟩
  have eng : key.engine p e = ok (if x.named then { e with row := { e.row with t := e.row.active } } else e) := by
    unfold key.engine rows.Plan.impl.row
    rw [hnamed, bind_tc_ok, d1]; split <;> simp
  have cl : rows.Plan.Insts.CoreCloneClone.clone p = ok p := by
    obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := p.lists.slice) fun _ _ => rfl)
    simp [rows.Plan.Insts.CoreCloneClone.clone, rows.Row.Insts.CoreCloneClone.clone, alloc.vec.CloneVec.clone, e, ← h, lift]
  simp only [eng, cl, bind_tc_ok]
  step with kid_spec b as ⟨kid, hk⟩
  have dv : ∀ l ∈ online ++ aheadLines ++ dealtLines, 0 < l.base.dev2 ∧ l.base.dev2 ≤ 50000 := by decide +kernel
  have dv := dv x.line (by simpa only [List.mem_append, or_assoc] using sm.line)
  have d2' : p.row.base.dev2.val = x.line.base.dev2 := hp.1.1.2.2.2.2.2.1
  obtain ⟨T, eT⟩ := Refine.Pingo.tabulates q p.row.base.dev2 _ p2 p6' p7' (by omega) (by omega)
  obtain ⟨sa, es⟩ := samplers_ok hw hp.1 sm.line
  obtain ⟨lw, el⟩ := laws_ok hp.1 sm.line
  simp only [eT, es, el, bind_tc_ok, spec_ok]
  have xb : recordText y = s := by
    rw [← hx, recordText]
    dsimp only
    rw [l6, ← p6, ← p7]
    have t7 := List.take_append_drop 4416 (List.drop n.val (List.drop 32 (List.drop 64 (List.drop 64 (List.drop 64 (List.drop 64 s))))))
    rw [ce, List.append_nil] at t7
    simp only [t7, List.append_assoc, List.take_append_drop]
  exact ⟨_, rfl, rfl, ⟨hp, hv⟩, ⟨d2, d1, rfl⟩, ⟨hx ▸ e2, hx ▸ e4, by rw [xb, ← hs]; exact hk⟩, ⟨es, el⟩, ⟨p1, p2, p8, p3, p4, p5, p9⟩,
    hx ▸ hu, d1 ▸ eT, hx ▸ e1⟩

theorem glues : Glues := fun hw g ρ x h ho => by
  have lr : x.rho.length = 32 := by rw [← h.key.2.2.1]; simp [bytes]
  obtain ⟨n1, v1⟩ := at_flat g.public.t1.val (nats ·.val) (Nat.cast : ℕ → ℤ) _ (fun a => by simp [nats]) h.key.2.2.2.2.2.2
  obtain ⟨n0, v0⟩ := at_flat g.public.t0.val (ints ·.val) id (fun c => (x.high c).2) (fun a => by simp [ints]) (by simpa using h.key.2.2.2.2.2.1)
  have nat (a : Mldsa.Poly) (i : ℕ) (hi : i < 256) : (nats a.val)[i]! = (a.val[i]! : U32).val := by
    rw [getElem!_pos _ i (by simp [nats, hi]), getElem!_pos a.val i (by simp [hi])]; simp [nats]
  have int (a : Std.Array I64 256#usize) (i : ℕ) (hi : i < 256) : (ints a.val)[i]! = (a.val[i]! : I64).val := by
    rw [getElem!_pos _ i (by simp [ints, hi]), getElem!_pos a.val i (by simp [hi])]; simp [ints]
  obtain ⟨t1, t2⟩ := Fips204.pk_trip (p := ml65) x.rho (.ofFn fun j => .ofFn fun i => (x.high (256 * j + i)).1) lr fun i j => by
    simpa [Record.high] using high_range _
  have sam : nonce.Samplers.with g.d.row 10#u32 = ok g.samplers := by
    obtain ⟨d, e, d1, -⟩ := spec_imp_exists (shaping_spec h.plan.1.1 ho)
    have := h.draws.1
    rwa [nonce.Samplers.of, e, bind_tc_ok, d1, ← h.row.2.1,
      show g.plan.row.cell = 10#u32 from UScalar.eq_of_val_eq (h.plan.1.1.2.2.2.2.1.trans (online_row ho).2.1)] at this
  refine ⟨⟨h.row.1, (online_row ho).1⟩, ⟨sam, h.key.1, h.key.2.1⟩, ⟨h.key.1, ?_, h.key.2.1, ⟨⟨n1.ge, fun j hj i hi => ?_⟩, ?_⟩,
    by have := h.fraction.1; omega, ⟨by have := h.fraction.2.1.1; omega, fun j hj => h.fraction.2.1.2 j (by omega)⟩, rfl⟩,
    fun _ => ⟨⟨_, h.key.2.1, rfl⟩, n0, fun i => ?_⟩⟩
  · have := congrArg List.length h.key.2.2.2.1
    rw [Record.pk, t1] at this
    simpa [bytes] using this
  · have := v1 j hj i hi
    rw [nat _ _ hi] at this
    have b := (high_range ((x.t[256 * j + i]! : ℕ) : Fq)).2
    have : ((((g.public.t1.val[j]!).val[i]!).val : ℕ) : ℤ) < 1024 := this ▸ b
    show _ < 8380417
    omega
  · rw [h.key.2.2.2.1, Record.pk, t2]
    refine Vector.ext fun j hj => Vector.ext fun i hi => ?_
    have := v1 j hj i hi
    rw [nat _ _ hi] at this
    simp only [Mldsa.vi, Mldsa.ri, Vector.getElem_ofFn]
    exact this
  · have hi := i.2
    have := v0 (i.val / 256) (by omega) (i.val % 256) (by omega)
    rw [id, int _ _ (by omega), show 256 * (i.val / 256) + i.val % 256 = i.val by omega] at this
    rewrite [this, Record.high, Fips204.power2Round_form, Common.low_form]; rfl

end Refine.PingoHelped
