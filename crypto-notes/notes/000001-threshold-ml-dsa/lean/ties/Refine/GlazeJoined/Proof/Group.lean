import Refine.GlazeJoined.Proof.Blocks
import Refine.GlazeJoined.Proof.Base.RowSizes
import Refine.Glaze.Proof.Steer.Admit
import Refine.Glaze.Proof.Sums.Open
import Refine.Glaze.Proof.Combine.Finish
/-! # What the steps read of a made group -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Mldsa (par)
open Glaze (setOf)

theorem Base.cells_get (l : List (Std.Array U16 256#usize)) (x : ℕ) (h : x / 256 < l.length) : (Glaze.cellsOf l)[x]! = ((l[x / 256]!).val[x % 256]!).val := by
  rw [Glaze.Rd.cellsOf_get l x h, getElem!_pos l _ h, getElem!_pos _ (x % 256) (by simp; omega)]
/-- A loop that writes the cell x at its turn x. -/
theorem Base.cells_loop (body : Span × alloc.vec.Vec (Std.Array U16 256#usize) → Result (ControlFlow (Span × alloc.vec.Vec (Std.Array U16 256#usize))
    (alloc.vec.Vec (Std.Array U16 256#usize)))) (n : Usize) (c : alloc.vec.Vec (Std.Array U16 256#usize)) (hn : n.val = c.val.length * 256) (f : ℕ → ℕ)
    (hs : ∀ (x : Usize) it it' (v : alloc.vec.Vec (Std.Array U16 256#usize)) (h : x.val / 256 < v.val.length), x.val < n.val → nextOf it = ok (some x, it') →
      (v.val[x.val / 256].val[x.val % 256]!).val = (Glaze.cellsOf c.val)[x.val]! → body (it, v) ⦃ r => ∃ (w : alloc.vec.Vec _) (a : Std.Array U16 256#usize) (y : U16),
        r = .cont (it', w) ∧ w.val = v.val.set (x.val / 256) a ∧ a.val = v.val[x.val / 256].val.set (x.val % 256) y ∧ y.val = f x.val ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = .done v ⦄) :
    loop body (⟨0#usize, n⟩, c) ⦃ r => r.val.length = c.val.length ∧ Glaze.cellsOf r.val = (List.range n.val).map f ⦄ := by
  refine index_loop _ (fun k v => v.val.length = c.val.length ∧ ∀ x < n.val, ((v.val[x / 256]!).val[x % 256]!).val =
    if x < k then f x else (Glaze.cellsOf c.val)[x]!) _ _ _ _ (by simp) ⟨rfl, fun x hx => by rw [if_neg (by simp), Base.cells_get _ _ (by omega)]⟩ ?_ ?_
  · intro x it it' v hx e ⟨h1, h2⟩
    have b : x.val / 256 < v.val.length := by omega
    refine spec_mono (hs x it it' v b hx e (by rw [← getElem!_pos v.val _ b, h2 _ hx, if_neg (by omega)])) ?_
    rintro _ ⟨w, a, y, rfl, e1, e2, e3⟩
    refine ⟨w, rfl, by rw [e1]; simpa using h1, fun z hz => ?_⟩
    rw [e1, Glaze.list_set_get _ _ _ _ b]
    split
    · rename_i k
      rw [e2, Glaze.list_set_get _ _ _ _ (by simp; omega)]
      split
      · obtain rfl : z = x.val := by omega
        rw [if_pos (by omega), e3]
      · have := h2 z hz
        rw [k, getElem!_pos v.val _ b] at this
        rw [this]; exact if_congr (by omega) rfl rfl
    · rw [h2 z hz]; exact if_congr (by omega) rfl rfl
  · intro it it' v e ⟨h1, h2⟩
    refine spec_mono (hd it it' v e) fun r hr => ⟨v, hr, h1, ?_⟩
    rw [hn, ← h1]
    refine Glaze.cellsOf_ext _ _ fun a ha i hi => ?_
    have lt : a * 256 + i < n.val := by omega
    have := h2 _ lt
    rwa [if_pos lt, show (a * 256 + i) / 256 = a by omega, show (a * 256 + i) % 256 = i by omega] at this

variable [Ext] {g : keys.Group} {A Φ} (h : Made g A Φ)
include h
theorem Made.params : (setting g A Φ).S.P = par (setOf g.row.core.format) := by rw [← h.key.2.1]; rfl
theorem Made.sizes : let P := (setting g A Φ).S.P; (P.k = 6 ∧ P.l = 5 ∧ P.lambda / 4 = 48 ∨ P.k = 8 ∧ P.l = 7 ∧ P.lambda / 4 = 64) ∧ (setting g A Φ).l = P.l := by
  rw [h.params]; refine ⟨?_, rfl⟩
  cases g.row.core.format <;> decide
theorem late_off : late.serves g = ok false ∧ late.root_bytes g = ok 0#usize ∧ late.path_bytes g = ok 0#usize ∧ ∀ b k, late.turn g b k = ok b := by
  have := h.row.2.1
  have e : late.serves g = ok false := by
    simp only [late.serves, keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, form.LATE]
    rw [decide_eq_false (by scalar_tac)]
  simp [late.root_bytes, late.path_bytes, late.turn, e]
theorem cells_bytes_spec : wire.cells_bytes g ⦃ r => r.val = (setting g A Φ).cb ⦄ := by
  have s := h.sizes.1; have b := (row_sizes h.row.1).bits.1; have := usize_big
  unfold wire.cells_bytes Setting.cb
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok]
  rw [h.params] at s ⊢
  step as ⟨k, hk⟩
  have : k.val ≤ 8 := by omega
  step as ⟨i, hi⟩; step as ⟨j, hj⟩
  have ej : j.val = 11 := by scalar_tac
  have : i.val * j.val ≤ Usize.max := by rw [ej]; omega
  step as ⟨r, hr⟩
  rw [hr, ej]; omega
theorem hash_bytes_spec : wire.hash_bytes g ⦃ r => r.val = (setting g A Φ).hb ∧ (r.val = 48 ∨ r.val = 64) ⦄ := by
  have s := h.sizes.1
  unfold wire.hash_bytes Setting.hb
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, Glaze.Comb.format_set, bind_tc_ok]
  rw [h.params] at s ⊢
  step with Mldsa.params_spec as ⟨p, hp⟩
  have := hp.hash
  omega
theorem seed_bytes_spec : wire.seed_bytes g ⦃ r => r.val = (setting g A Φ).secret ⦄ := by
  unfold wire.seed_bytes
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, (late_off h).2.1, bind_tc_ok]
  step with secret_spec h.row.2 as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [hr, hi]; rfl
theorem response_bytes_spec : wire.response_bytes g ⦃ r => r.val = (setting g A Φ).l * 640 ⦄ := by
  have s := h.sizes; have := usize_big
  unfold wire.response_bytes wire.RESPONSE_BITS
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok]
  rw [s.2]; rw [h.params] at s ⊢
  step as ⟨k, hk⟩
  have : k.val ≤ 8 := by omega
  step as ⟨i, hi⟩; step as ⟨j, hj⟩
  have ej : j.val = 20 := by scalar_tac
  have : i.val * j.val ≤ Usize.max := by rw [ej]; omega
  step as ⟨r, hr⟩
  rw [hr, ej]; omega
theorem in_window_spec (x : Slice Fp) (hx : Words x.val) : wire.in_window g x ⦃ r => r = true ↔ InWindow (setting g A Φ) (x.val.map fp) ⦄ := by
  obtain ⟨-, -, -, -, -, e1, e2, -⟩ := h.follows.score.1
  have b := (row_sizes h.row.1).level
  have w : 0 < window := by decide +kernel
  have loop : wire.in_window_loop ⟨0#usize, x.len⟩ x glaze_proof.field.Fp.ZERO ⦃ v => Canon v ∧ fp v = (x.val.map fp).sum ⦄ := by
    unfold wire.in_window_loop
    refine index_loop _ (fun k v => Canon v ∧ fp v = ((x.val.take k).map fp).sum) _ _ _ _ (by simp) ⟨Glaze.zero_canon, by simpa using Glaze.zero_fp⟩ ?_ ?_
    · intro i it it' v hi e ⟨c, hv⟩
      have hi : i.val < x.val.length := by simpa using hi
      simp only [wire.in_window_loop.body, e, bind_tc_ok]
      step as ⟨y, ey⟩
      have cy : Canon y := ey ▸ hx _ (List.getElem_mem hi)
      step as ⟨z, cz, ez⟩
      exact ⟨_, rfl, cz, by rw [ez, hv, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, ← ey]; simp⟩
    · intro it it' v e hv
      simp only [wire.in_window_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
  unfold wire.in_window InWindow
  step with loop as ⟨v, c, hv⟩
  step as ⟨u, hu⟩; step as ⟨y, hy⟩
  have p := (fp v).val_lt
  have ey : y.val = (fp v).val := by
    rw [hy, UScalar.hcast_val_eq, hu, Int.bmod_def]; simp only [IScalarTy.I64_numBits_eq, Moulin.P] at p ⊢; split_ifs <;> omega
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok]
  rw [← hv, ← ey]
  show _ ⦃ r => r = true ↔ level g.row ≤ _ ∧ _ < level g.row + _ ⦄
  split
  · step as ⟨t, ht⟩
    simp only [decide_eq_true_eq]; scalar_tac
  · simp only [spec_ok, Bool.false_eq_true, false_iff]; scalar_tac
theorem challenge_spec (_ : Words64) (ct : Slice U8) (x : Bytes) (hc : bytes ct.val = x.take (setting g A Φ).hb ∧ ct.length = (setting g A Φ).hb) :
    wire.challenge g ct ⦃ c => ip c = Glaze.Steering.challenge (setting g A Φ).S x ∧ Glaze.Small 1 (ip c) ⦄ := by
  unfold wire.challenge Glaze.Steering.challenge
  unfold Setting.hb at hc
  rw [h.params] at hc ⊢
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, Glaze.Comb.format_set, bind_tc_ok]
  step with Mldsa.challenge_exact _ ct hc.2.ge as ⟨c, c1, c2⟩
  rw [hc.1, List.take_take, Nat.min_self] at c2
  have small := Glaze.Steer.ball_small Fips204.real Mldsa.used _ (Glaze.Steer.tau_le g.row.core.format) (x.take ((par (setOf g.row.core.format)).lambda / 4))
  unfold wire.challenge_loop
  refine spec_mono (fill_loop _ (fun j (v : I64) => v.val = Common.modpm (c.val[j]!).val Common.q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 256 := hi
    simp only [wire.challenge_loop.body, e, bind_tc_ok, lift]
    step with Mldsa.read_spec c i hi as ⟨a, ea⟩
    step with Mldsa.centre_spec a (ea ▸ c1 _ hi) as ⟨m, em⟩
    step as ⟨y', ey⟩
    refine ⟨_, ?_, by rw [ey]⟩
    have : (IScalar.cast IScalarTy.I64 m).val = m.val := by scalar_tac
    rw [this, em, ea]
  · intro it it' y e; simp [wire.challenge_loop.body, e]
  · rintro r ⟨k, -⟩
    have : ip r = _ := Glaze.ip_ext fun j hj => by
      have v := congrArg (fun x : Fips204.Rq => x[j]) c2
      simp only [Mldsa.rq, Fips204.toRq, Vector.getElem_ofFn, Vector.getElem_map] at v
      rw [k j (Nat.zero_le _) hj, ← ZMod.val_cast_of_lt (c1 j hj), v]
      exact Glaze.Steer.centre_small _ (Glaze.small_iff.1 small j hj)
    exact ⟨this, this ▸ small⟩
omit h in
theorem mu_spec (_ : Made g A Φ) (M : Slice U8) (_ : M.length < 2 ^ 32) : glaze.fips.mu g.public M ⦃ r => bytes r.val = (setting g A Φ).mu (bytes M.val) ⦄ :=
  Glaze.mu_spec g.public M
theorem serves_spec (K : keys.Key) : K.serves g ⦃ r => r = true ↔ (keyOf g A K).Serves (setting g A Φ) ⦄ := by
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (scale_spec h.row.1 h.row.2)
  have n := h.follows.numbers.1
  have m0 : g.follows.numbers.m0.val = (numbers g.row).m0 := congrArg Numbers.m0 n
  have b : g.follows.numbers.b.val = (numbers g.row).b := congrArg Numbers.b n
  unfold keys.Key.serves Key.Serves
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref, bind_tc_ok, ed, array_eq,
    form.Form.Insts.CoreCmpPartialEqForm.eq, Pair.Insts.CoreCmpPartialEqPair.eq, core.cmp.impls.PartialEqI64.eq, keyOf, keyWith, setting, formOf, Prod.mk.injEq,
    ← m0, ← b, ← hd, bytes_inj, strs, nats_length, List.length_map, ← UScalar.eq_equiv, ← IScalar.eq_equiv]
  have e1 : K.set.len = g.row.core.signers ↔ K.set.val.length = g.row.core.signers.val := by rw [UScalar.eq_equiv]; simp
  have e2 : K.pairs.len = g.row.core.n ↔ K.pairs.val.length = g.row.core.n.val := by rw [UScalar.eq_equiv]; simp
  rw [← e1, ← e2, ← Aeneas.Std.Array.eq_iff]
  by_cases c1 : K.row = g.row.core.number <;> by_cases c2 : K.set.len = g.row.core.signers <;> by_cases c3 : K.pairs.len = g.row.core.n <;>
    by_cases c4 : K.group = g.digest <;> by_cases c5 : K.form.kind = g.row.form.kind <;> by_cases c6 : K.form.level = g.row.form.level <;>
    by_cases c7 : K.tested.bound.1 = g.follows.numbers.m0 <;> by_cases c8 : K.tested.bound.2 = g.follows.numbers.b <;> simp [c1, c2, c3, c4, c5, c6, c7, c8]
theorem open_sum_spec (w64 : Words64) (sid : Digest) (set : Slice Usize) (hs : set.length < 2 ^ 32) (b k : Usize) (sum seeds : Slice U8) (hl : sum.length < 2 ^ 40) :
    let Γ := setting g A Φ
    wire.open_sum g sid set b k sum seeds ⦃ r => r.map (Glaze.cellsOf ·.val) =
      openSum cshake Γ.cells Γ.secret (bytes sid.val) (nats set.val) b.val k.val (bytes sum.val) (bytes seeds.val) ⦄ := by
  intro Γ
  have big := w64.max; have s := h.sizes.1; have b11 := (row_sizes h.row.1).bits.1
  have sec : Γ.secret ≤ 64 := by show secretOf _ ≤ 64; unfold secretOf; split <;> omega
  unfold wire.open_sum openSum
  simp only [keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok]
  step as ⟨rows, hr⟩
  have ec : Γ.cells = rows.val * 256 := by rw [hr, ← h.params]; rfl
  have r8 : rows.val ≤ 8 := by rw [hr, ← h.params]; omega
  step with seed_bytes_spec h as ⟨size, hz⟩
  have hz : size.val = Γ.secret := hz
  step as ⟨n, hn⟩
  step with unpack_bits_spec w64 sum g.row.core.cell_bits (by omega) n ⟨by omega, by rw [hn, b11]; omega⟩ (by omega) as ⟨o, ho⟩
  rw [b11, hn, ← ec] at ho
  rw [← ho]
  cases o with
  | none => simp
  | some v =>
    obtain ⟨lv, bv⟩ := unpack_good ho.symm
    have lv' : v.val.length = rows.val * 256 := by rw [← ec, ← lv]; simp
    simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    have : size.val * set.len.val ≤ 64 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by scalar_tac)
    step as ⟨m, hm⟩
    have hm : m.val = Γ.secret * (nats set.val).length := by rw [hm, hz]; simp
    split
    · rename_i c
      rw [spec_ok, guard, if_neg (by rw [bytes_length, ← hm]; scalar_tac)]; rfl
    rename_i c
    have ls : seeds.val.length = Γ.secret * set.val.length := by rw [nats_length] at hm; scalar_tac
    rw [guard, if_pos (by rw [bytes_length, nats_length, ls])]
    step with alloc.vec.from_elem_spec (core.clone.CloneArray 256#usize core.clone.CloneU16) _ rows
      (by obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU16 (Array.repeat 256#usize 0#u16) fun x _ => rfl); exact e)
      as ⟨c0, e0, l0⟩
    replace l0 : c0.val.length = rows.val := l0
    clear e0
    step as ⟨n1, hn1⟩
    refine spec_bind (Pₘ := fun c => c.val.length = c0.val.length ∧ Glaze.cellsOf c.val = (List.range n1.val).map ((nats v.val)[·]!)) ?_ ?_
    · unfold wire.open_sum_loop0
      refine Base.cells_loop _ n1 c0 (by rw [hn1, l0]) _ ?_ fun it it' w e => by simp [wire.open_sum_loop0.body, e]
      intro x it it' w hw hx e _
      simp only [wire.open_sum_loop0.body, e, bind_tc_ok]
      have hx' : x.val < v.val.length := by omega
      step as ⟨y, ey⟩; step as ⟨i1, e1⟩
      have : i1.val < w.val.length := by omega
      step as ⟨a, back, ha, hback⟩; step as ⟨i2, e2⟩; step as ⟨z, ez⟩; step as ⟨a1, ea⟩
      have ey' : (nats v.val)[x.val]! = y.val := by rw [Glaze.nats_get _ (by omega), ey, getElem!_pos]
      have := bv _ (ey' ▸ getElem!_pos (nats v.val) x.val (by simp; omega) ▸ List.getElem_mem _)
      exact ⟨_, a1, z, rfl, by rw [hback, alloc.vec.Vec.set_val_eq, e1], by rw [ea, Array.set_val_eq, ha, e2]; simp only [e1], by rw [ey']; scalar_tac⟩
    rintro c1 ⟨l1, g1⟩
    let pads (l : ℕ) := (((nats set.val).zip (cut Γ.secret set.val.length (bytes seeds.val))).take l).map fun (i, s) =>
      cellPad cshake (context (bytes sid.val) i b.val) s k.val Γ.cells
    refine spec_bind (Pₘ := fun c => Glaze.cellsOf c.val = (List.range Γ.cells).map fun x =>
      (((((nats v.val)[x]! : ℕ) : ℤ) - (((pads set.val.length).map (·[x]!)).sum : ℕ)) % 2 ^ 11).toNat) ?_ fun c hc => ?_
    · unfold wire.open_sum_loop1
      refine index_loop _ (fun l c => c.val.length = rows.val ∧ Glaze.cellsOf c.val = (List.range Γ.cells).map fun x =>
        (((((nats v.val)[x]! : ℕ) : ℤ) - (((pads l).map (·[x]!)).sum : ℕ)) % 2 ^ 11).toNat) _ _ _ _ (by simp) ⟨by omega, ?_⟩ ?_ ?_
      · rw [g1, hn1, ← ec]
        refine List.map_congr_left fun x hx => ?_
        have := bv _ (getElem!_pos (nats v.val) x (by rw [lv]; exact List.mem_range.1 hx) ▸ List.getElem_mem _)
        simp only [pads, show (0#usize).val = 0 from rfl, List.take_zero, List.map_nil, List.sum_nil]; omega
      · intro l it it' c hl e ⟨k1, k2⟩
        have hl : l.val < set.val.length := by simpa using hl
        have p1 : Γ.secret * (l.val + 1) ≤ Γ.secret * set.val.length := Nat.mul_le_mul_left _ hl
        have p2 : Γ.secret * (l.val + 1) = Γ.secret * l.val + Γ.secret := by ring
        have := seeds.property
        have hz : size.val = Γ.secret := hz
        simp only [wire.open_sum_loop1.body, e, bind_tc_ok, lift]
        step as ⟨i, ei⟩
        step with context_spec sid i _ as ⟨ctx, ec'⟩
        have : size.val * l.val ≤ Usize.max := by rw [hz]; omega
        step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
        have : size.val * i3.val ≤ Usize.max := by rw [hz, e3]; omega
        step as ⟨i4, e4⟩
        rw [hz] at e2; rw [hz, e3] at e4
        step as ⟨t, t1, t2⟩
        step as ⟨i5, e5⟩
        step with cell_pad_spec w64 ctx.to_slice t ⟨by simp, by omega⟩ k i5 (by omega) _ b11 as ⟨pad, hp⟩
        step as ⟨i6, e6⟩
        have np : pads (l.val + 1) = pads l.val ++ [nats pad.val] := by
          simp only [pads]
          rw [List.take_succ_eq_append_getElem (by simp [cut]; omega), List.map_append, List.map_singleton, List.getElem_zip, hp, to_slice_val, ec',
            context_cast, e5, ← ec, t1, ei, List.slice, e2, e4, p2, Nat.add_sub_cancel_left, bytes_take, bytes_drop]
          simp [cut, nats]
        have lp : pad.val.length = rows.val * 256 := by simpa [cellPad, e5] using congrArg List.length hp
        refine spec_bind (Pₘ := fun w => w.val.length = c.val.length ∧ Glaze.cellsOf w.val = (List.range i6.val).map fun x =>
          (((((nats v.val)[x]! : ℕ) : ℤ) - (((pads (l.val + 1)).map (·[x]!)).sum : ℕ)) % 2 ^ 11).toNat) ?_ fun w hw =>
            (spec_ok _).2 ⟨_, rfl, by omega, by rw [hw.2, e6, ec]⟩
        unfold wire.open_sum_loop1_loop0
        refine Base.cells_loop _ i6 c (by rw [e6, k1]) _ ?_ fun it it' w e => by simp [wire.open_sum_loop1_loop0.body, e]
        intro x it it' w hw hx e old
        simp only [wire.open_sum_loop1_loop0.body, e, bind_tc_ok]
        step as ⟨j0, f0⟩
        have : j0.val < w.val.length := by omega
        have : x.val < pad.val.length := by omega
        step as ⟨a, ha⟩; step as ⟨j1, f1⟩; step as ⟨y, ey⟩; step as ⟨q, eq⟩; step as ⟨d, ed⟩; step as ⟨m1, em⟩
        have vm : m1.val = 2 ^ 11 := by rw [em, b11]; simp [U16.size, U16.numBits]
        step as ⟨m2, em2⟩; step as ⟨j7, f7⟩
        have : j7.val < w.val.length := by omega
        step as ⟨a1, back, ha1, hback⟩; step as ⟨j8, f8⟩; step as ⟨z, ez⟩; step as ⟨a2, ea⟩
        refine ⟨_, a2, z, rfl, by rw [hback, alloc.vec.Vec.set_val_eq, f7], by rw [ea, Array.set_val_eq, ha1, f8]; simp only [f7], ?_⟩
        have ey' : y.val = (Glaze.cellsOf c.val)[x.val]! := by rw [← old, ey, getElem!_pos _ _ (by simp; omega)]; simp only [ha, f0, f1]
        have eq' : (nats pad.val)[x.val]! = q.val := by rw [Glaze.nats_get _ (by omega), eq, getElem!_pos]
        rw [k2, Glaze.range_get _ (by omega)] at ey'
        have := q.hBounds
        rw [ez, Scalar.and_low (k := 11) (by omega), ed, core.num.U16.wrapping_sub_val_eq, Scalar.size_eq, np, List.map_append, List.sum_append,
          List.map_singleton, List.sum_singleton, eq', ey']
        simp only [UScalarTy.U16_numBits_eq] at this ⊢
        omega
      · intro it it' c e hc
        simp only [wire.open_sum_loop1.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa using hc.2⟩
    · rw [spec_ok, Option.map_some, hc]
      simp only [pads, nats_length]
      rw [List.take_of_length_le (by simp [cut])]; rfl

end Refine.GlazeJoined
