import Refine.Pingo.Proof.Draws.Nonce
import Refine.PingoHelped.Proof.Dealt.Own.DrawsCentres
import Refine.PingoHelped.Proof.Dealt.Own.Rows
/-! # The nonce, on the rows for dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Far
open Refine.Pingo hiding up128 set_get
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Nc
open Refine.Pingo.Nc Refine.Pingo.Dr Rn Sq
open Refine.Glaze.Nonce (rows_spec wipe_rows)

/-- The samplers without the inverse, as pingo holds them. The draw and the secret bytes are those of that crate. -/
def shared (s : glaze_helped.nonce.Samplers) : nonce.Samplers := ⟨s.variances, s.shape, s.rounder⟩
theorem secret_eq : glaze_helped.nonce.secret = nonce.secret := rfl
theorem draw_eq (s d) : glaze_helped.nonce.Samplers.draw s d = nonce.Samplers.draw (shared s) d := rfl

theorem with_spec {d r} (h : OnRow d r) (c0 : U32) (W : ℕ) (hc : c0.val = 10 ∧ W = 8184 ∨ c0.val = 11 ∧ W = 4092) :
    glaze_helped.nonce.Samplers.with d.row c0 ⦃ s => Ready (shared s) r ∧ s.inverse.val = 2 ^ 40 / W + 1 ⦄ := by
  have t : ∀ r ∈ Far.rows, Gauss.Fits (vars r false) (vars r true) 5 6 ∧ 0 < r.active ∧ r.active < 2 ^ 40 ∧ r.dev1 < 2 ^ 31 ∧
      r.dev2 < 2 ^ 31 := by decide +kernel
  obtain ⟨t1, t2, t3, t4, t5⟩ := t r h.2
  have m0 := Dr.variance_mem h false
  have m1 := Dr.variance_mem h true
  have d1 := h.1.dev1; have d2 := h.1.dev2
  have var : shape.variances d.row ⦃ v => ints v.val = [variance r false, variance r true] ⦄ := by
    unfold shape.variances
    simp only [lift, bind_tc_ok]
    have a : (UScalar.hcast .I64 d.row.active).val = r.active := by
      rw [UScalar.hcast_val_eq, h.1.active]; exact b64 (by omega) (by omega)
    have p1 : 0 ≤ d.row.dev1.val * d.row.dev1.val ∧ d.row.dev1.val * d.row.dev1.val < 2 ^ 62 := by rw [d1]; constructor <;> nlinarith
    have p2 : 0 ≤ d.row.dev2.val * d.row.dev2.val ∧ d.row.dev2.val * d.row.dev2.val < 2 ^ 62 := by rw [d2]; constructor <;> nlinarith
    have c : shape.CELL.val = 5592406 := by simp [shape.CELL]
    step as ⟨i, e⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have v1 : i1.val = variance r false := by
      rw [e1, e, a, d1, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; simp [variance, sq]
    have v3 : i3.val = variance r true + 5592406 := by
      rw [e3, e2, a, d2, Int.tdiv_eq_ediv_of_nonneg (by positivity)]; simp [variance, sq]
    step as ⟨i4, e4⟩
    simp [ints, v1, e4, v3, c]
  unfold glaze_helped.nonce.Samplers.with
  step with var as ⟨v, hv⟩
  have lv : v.val.length = 2 := v.property
  obtain ⟨a, b, e⟩ := List.length_eq_two.1 lv
  have ab : a.val = variance r false ∧ b.val = variance r true := by simpa [e, ints] using hv
  simp only [lift, bind_tc_ok, L_eq, K_eq]
  step as ⟨x, ex⟩
  step as ⟨y, ey⟩
  have vx : (IScalar.hcast .U64 x).val = (variance r false).toNat := by
    rw [IScalar.hcast_val_eq, ex]; simp only [e, List.getElem_cons_zero, ab.1]; congr 1; exact Int.emod_eq_of_lt (by omega) (by show _ < 2 ^ 64; omega)
  have vy : (IScalar.hcast .U64 y).val = (variance r true).toNat := by
    rw [IScalar.hcast_val_eq, ey]; simp only [e, List.getElem_cons_succ, List.getElem_cons_zero, ab.2]; congr 1
    exact Int.emod_eq_of_lt (by omega) (by show _ < 2 ^ 64; omega)
  step with Gauss.new_spec (IScalar.hcast .U64 x, 1#u64) (IScalar.hcast .U64 y, 1#u64) 5#usize 6#usize (by rw [vx, vy]; exact t1) as ⟨s, hs⟩
  have c : (IScalar.hcast .U64 params.Q).val = 8380417 := by simp [params.Q, IScalar.hcast_val_eq]
  step as ⟨a1, ea⟩
  have va : a1.val = 2 ^ 40 := by rw [ea]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  step as ⟨q1, eq1⟩
  have c11 : c0.val < 64 := by omega
  step as ⟨q2, eq2⟩
  have vq : q2.val = W := by rw [eq2, eq1, c]; rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> rfl
  have W0 : W = 8184 ∨ W = 4092 := by omega
  have nz : q2.val ≠ 0 := by omega
  step as ⟨q3, eq3⟩
  have b3 : q3.val ≤ 2 ^ 40 := by rw [eq3, va]; exact Nat.div_le_self _ _
  step as ⟨q4, eq4⟩
  have v4 : q4.val = 2 ^ 40 / W + 1 := by rw [eq4, eq3, va, vq]
  obtain ⟨w, hw⟩ := rounder_new
  rw [vx, vy] at hs
  rw [hw]
  simp only [bind_tc_ok, spec_ok]
  exact ⟨⟨hv, hs, hw⟩, v4⟩

theorem cells_spec (W : ℕ) (hW : W = 8184 ∨ W = 4092) (u : U64) (hu : u.val = 2 ^ 40 / W + 1) (w : Slice (Std.Array U32 256#usize)) (o : Slice (Std.Array U16 256#usize)) (lw : w.length = 6) (lo : o.length = 6)
    (hw : ∀ p < 1536, nat w.val p < 8380417) : glaze_helped.nonce.cells u w o ⦃ top r => r.length = 6 ∧ (top = true ↔ ∃ p < 1536, nat w.val p = 8380416) ∧
      ∀ p < 1536, nat r.val p = nat w.val p / W ⦄ := by
  have bu : u.val < 2 ^ 29 := by rcases hW with rfl | rfl <;> omega
  unfold glaze_helped.nonce.cells glaze_helped.nonce.cells_loop0
  simp only [K_eq, bind_tc_ok]
  let I (n : ℕ) (x : Slice (Std.Array U16 256#usize) × Bool) := x.1.length = 6 ∧ (x.2 = true ↔ ∃ p < n, nat w.val p = 8380416) ∧
    ∀ p < n, nat x.1.val p = nat w.val p / W
  refine index_loop _ (fun j x => I (256 * j) x) _ _ _ _ (by simp) ⟨lo, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨r, t⟩ hj e h
    have hj : j.val < 6 := hj
    simp only [glaze_helped.nonce.cells_loop0.body, e, bind_tc_ok]
    have inner : glaze_helped.nonce.cells_loop0_loop0 ⟨0#usize, 256#usize⟩ u w r t j ⦃ r' t' => I (256 * j.val + 256) (r', t') ⦄ := by
      unfold glaze_helped.nonce.cells_loop0_loop0
      refine index_loop _ (fun i x => I (256 * j.val + i) x) _ _ _ _ (by simp) h ?_ ?_
      · rintro i it it' ⟨r, t⟩ hi e ⟨k1, k2, k3⟩
        have hi : i.val < 256 := hi
        dsimp only at k1 k2 k3
        have Q : params.Q.val = 8380417 := by simp [params.Q]
        simp only [glaze_helped.nonce.cells_loop0_loop0.body, e, bind_tc_ok, lift]
        step with slice_get w j (by scalar_tac) as ⟨a, ea⟩
        step with get_spec a i hi as ⟨v, ev⟩
        have vv : v.val = nat w.val (256 * j.val + i.val) := by
          rw [nat, show (256 * j.val + i.val) / 256 = j.val by omega, show (256 * j.val + i.val) % 256 = i.val by omega, ← ea, ← ev]
        have bv := hw (256 * j.val + i.val) (by omega)
        step as ⟨q, eq⟩
        step with slice_get w j (by scalar_tac) as ⟨a', ea'⟩
        step with get_spec a' i hi as ⟨v', ev'⟩
        rw [ea', ← ea, ← ev] at ev'
        have bv' : v'.val < 8380417 := by rw [ev']; omega
        have cv : (UScalar.cast .U64 v').val = v'.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
        have bm : (UScalar.cast .U64 v').val * u.val < 2 ^ 52 := by
          rw [cv]; exact (Nat.mul_lt_mul'' (show _ < 2 ^ 23 by omega) bu).trans_le (by norm_num)
        step as ⟨m, em⟩
        step as ⟨n, en⟩
        have ec : (UScalar.cast .U16 n).val = v'.val / W := by
          rw [UScalar.cast_val_eq, en, em, cv, hu, Nat.shiftRight_eq_div_pow]
          rcases hW with rfl | rfl
          · show v'.val * 134348929 / 2 ^ 40 % 2 ^ 16 = _
            rw [show v'.val * 134348929 / 2 ^ 40 = v'.val / 8184 by omega]
            omega
          · show v'.val * 268697857 / 2 ^ 40 % 2 ^ 16 = _
            rw [show v'.val * 268697857 / 2 ^ 40 = v'.val / 4092 by omega]
            omega
        generalize UScalar.cast .U16 n = c at ec ⊢
        step as ⟨x, back, ex, eb⟩
        step with upd_spec x i c hi as ⟨x1, e1⟩
        refine ⟨_, rfl, by simpa [eb] using k1, ?_, fun p hp => ?_⟩
        · have hv : (UScalar.hcast .I64 v).val = v.val := by rw [UScalar.hcast_val_eq]; exact b64 (by omega) (by omega)
          simp only [Bool.or_eq_true, decide_eq_true_eq, k2, IScalar.eq_equiv, hv, eq, Q]
          constructor
          · rintro (⟨p, h1, h2⟩ | h)
            exacts [⟨p, by omega, h2⟩, ⟨256 * j.val + i.val, by omega, by omega⟩]
          · rintro ⟨p, h1, h2⟩
            by_cases c : p = 256 * j.val + i.val
            · exact .inr (by rw [c] at h2; omega)
            · exact .inl ⟨p, by omega, h2⟩
        · simp only [eb, e1, ex, Slice.set_val_eq, nat]
          by_cases c1 : p / 256 = j.val
          · rw [c1, getElem!_pos (List.set _ _ _) _ (by rw [List.length_set]; scalar_tac), List.getElem_set_self, set_get _ _ _ _ hi]
            split
            · rw [ec, ev', vv, show 256 * j.val + i.val = p by omega, nat, c1]
            · have := k3 p (by omega)
              rwa [nat, nat, c1, getElem!_pos r.val _ (by scalar_tac)] at this
          · rw [List.getElem!_eq_getElem?_getD (l := List.set _ _ _), List.getElem?_set_ne (Ne.symm c1), ← List.getElem!_eq_getElem?_getD]
            exact k3 p (by omega)
      · rintro it it' ⟨r, t⟩ e k
        simp only [glaze_helped.nonce.cells_loop0_loop0.body, e, bind_tc_ok]
        exact ⟨_, rfl, k⟩
    refine spec_bind inner ?_
    rintro ⟨r', t'⟩ m
    exact (spec_ok _).2 ⟨_, rfl, m⟩
  · rintro it it' ⟨r, t⟩ e h
    simp only [glaze_helped.nonce.cells_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩

/-- What a finished loop holds, and what one turn gives, for cells of the width W. -/
def Built (W : ℕ) (A : Common.Mat) (f : Flow) (b : Made) (y : Nonce × ℕ) : Prop :=
  Gives b.1 f y.2 ∧ b.2.1.length = 11 ∧ joined b.2.1.val = y.1 ∧ (∀ k, |y.1 k| < 2 ^ 45) ∧ b.2.2.length = 6 ∧
    b.2.2.val.flatMap (nats ·.val) = List.ofFn fun k => (Common.image A (JointTest.parts y.1) k).val / W
def Turned (W : ℕ) (A : Common.Mat) (f : Flow) (r : ControlFlow glaze.draw.Draw Made) (y : Nonce × ℕ) : Prop :=
  (Keeps' A y.1 → ∃ b, r = ControlFlow.done b ∧ Built W A f b y) ∧ (¬ Keeps' A y.1 → ∃ d', r = ControlFlow.cont d' ∧ Gives d' f y.2)

variable (hx : Laws) (hw : Words64) {d0 r s A} {p : glaze.fips.Public} {t : shape.Shape} {S} {W : ℕ} (hr : OnRow d0 r)
  (hG : (Ready (shared s) r ∧ s.inverse.val = 2 ^ 40 / W + 1 ∧ (W = 8184 ∨ W = 4092)) ∧ p.format = params.FORMAT ∧ Mldsa.IsMatrix p.a A)
  (hS : IsShape t r S) (g0 : Slice I128) (g) (hg : ints g0.val = (List.ofFn g).take 256) (bg : ∑ k : Fin 257, g k ^ 2 < 2 ^ 170) (f : Flow)
attribute [local irreducible] rounding centreBy baseOf firstKept
include hx hw hr hG hS hg bg in
theorem turn_runs {d j} (h : Gives d f j) (ends : ∀ n ∈ firstKept 64 (baseOf r) f j, (∀ i, |centreBy r S g n.1 i| < 2 ^ 110) →
    (rounding (read f n.2 64) (centreBy r S g n.1)).isSome) : Runs (glaze_helped.nonce.build_loop.body s p t g0 d) (attempt r S g f j)
      (Turned W (Fips204.toMat A) f) := by
  obtain ⟨hs, hi, hW⟩ := hG.1
  unfold glaze_helped.nonce.build_loop.body attempt
  rw [draw_eq, secret_eq]
  refine Runs.bind (draw_runs hx hs h) ?_
  rintro ⟨z, d1⟩ n hn H
  dsimp only at H
  have l1 := H.1; have e1 := H.2.1; have b1 := H.2.2.1; have b2 := H.2.2.2.1; have g1 := H.2.2.2.2
  clear H
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift, L_eq, K_eq, eleven, ct.open, alloc.vec.Vec.deref_mut,
    uncurry_apply_pair]
  have dz : (alloc.vec.Vec.deref z.val).val = z.val.val := by simp
  refine Runs.step (spec_mono (Dr.centres_spec hw hr hS _ hs.1 g0 g hg bg (alloc.vec.Vec.deref z.val) (by simpa using l1) (by rwa [dz, e1])
    (by rwa [dz, e1])) fun c H => ?_)
  have l2 := H.1; have e2 := H.2.1; have b3 := H.2.2
  clear H
  rw [dz, e1] at e2
  rw [e2] at b3
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (ends n hn fun i => (b3 i).trans (by norm_num))
  rw [hy]
  refine Runs.some (y := (y, n.2 + 64)) ?_
  step with rows_spec core.clone.CloneI64 (fun _ => rfl) _ 11#usize as ⟨o, lo⟩
  step with rows_spec core.clone.CloneU16 (fun _ => rfl) _ 6#usize as ⟨u, lu⟩
  step with secret_spec g1 as ⟨k, d2, e3, g2⟩
  have dc : (alloc.vec.Vec.deref c.val).val = c.val.val := by simp
  step with all_spec hx hw (show round.Rounder.new = ok s.rounder from hs.2.2) k.val (alloc.vec.Vec.deref c.val) o.slice (by simpa using l2) lo
    (fun i => by rw [dc, e2]; exact (b3 i).trans (by norm_num)) y (by rw [e3, dc, e2]; exact hy) as ⟨v, l4, e4, b4⟩
  rw [dc, e2] at b4
  have small (i) : |y i| < 2 ^ 45 := by have := abs_le.1 (b4 i); have := abs_lt.1 (b3 i); rw [abs_lt]; omega
  have dv : (alloc.vec.Vec.deref (⟨v⟩ : alloc.vec.Vec Ints)).val = v.val := by simp
  have fm : Glaze.setOf p.format = .MlDsa65 := by rw [hG.2.1]; simp [params.FORMAT, Glaze.setOf]
  step with Glaze.Nonce.image_spec hw p A (by rw [fm]; rfl) (by rw [fm]; rfl) hG.2.2 (alloc.vec.Vec.deref (⟨v⟩ : alloc.vec.Vec Ints))
    (by rw [dv]; exact l4) (by
      rw [dv]
      intro p' hp x hx'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ha
      obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.1 hx'
      have l5 : v.val.length = 11 := l4
      have := small ⟨256 * m + i, by omega⟩
      rw [← e4, joined] at this
      simp only [show (256 * m + i) / 256 = m by omega, show (256 * m + i) % 256 = i by omega, getElem!_pos v.val m hm] at this
      rw [Glaze.ip, Vector.getElem_ofFn]; exact this) as ⟨w, l5, e5⟩
  rw [dv, image_eq A _ l4, e4, flat_nat _ 6 l5, List.ofFn_inj] at e5
  have dw : (alloc.vec.Vec.deref w).val = w.val := by simp
  generalize hI : Common.image (Fips204.toMat A) (JointTest.parts y) = I at e5
  have at' (p : ℕ) (hp : p < 1536) : nat w.val p = (I ⟨p, hp⟩).val := congrFun e5 ⟨p, hp⟩
  step with cells_spec W hW s.inverse hi (alloc.vec.Vec.deref w) u.slice (by simpa using l5) lu (fun p hp => by rw [dw, at' p hp]; exact ZMod.val_lt _)
    as ⟨top, cs, l6, e6, e7⟩
  rw [dw] at e6 e7
  rw [wipe_rows _ 0#u32 rfl]
  simp only [bind_tc_ok]
  have good : Keeps' (Fips204.toMat A) y ↔ ¬ top = true := by
    unfold Keeps' JointTest.images
    dsimp only
    have := none_top (n := 6 * 256) (q := Common.q) I (nat w.val) at'
    rw [show Common.q - 1 = 8380416 by rw [Mldsa.q_val]] at this
    rw [Finset.mem_filter_univ, hI, e6]; exact this
  unfold Turned Built
  dsimp only
  rw [good, hI]
  split
  · next c => exact (spec_ok _).2 ⟨fun h => absurd c h, fun _ => ⟨_, rfl, g2⟩⟩
  · next c =>
    refine (spec_ok _).2 ⟨fun _ => ⟨_, rfl, g2, l4, e4, small, l6, ?_⟩, fun h => absurd c h⟩
    show cs.val.flatMap _ = _
    rw [flat_nat _ 6 l6, List.ofFn_inj]
    funext k
    rw [e7 k.val k.2, at' k.val k.2]

theorem nonces' : Dealt.Nonces := by
  intro hw l hl r
  have hx := laws hw
  let W := (Common.q - 1) / 2 ^ l.cell
  have hc (c : U32) (e : c.val = l.cell) : c.val = 10 ∧ W = 8184 ∨ c.val = 11 ∧ W = 4092 := by
    have := (by decide : ∀ l ∈ dealtLines, l.cell = 10 ∨ l.cell = 11) l hl
    simp only [W, Mldsa.q_val, e]
    rcases this with e | e <;> rw [e] <;> simp
  refine ⟨fun d c hr e => (spec_imp_exists (with_spec (on_shaping hl hr) c W (hc c e))).imp fun _ h => h.1,
    fun s p A t S d f i g0 g ⟨⟨d0, c, hr, e, es⟩, hG⟩ hS hd hg bg => ?_⟩
  have hr := on_shaping hl hr
  have hG : (Ready (shared s) r ∧ s.inverse.val = 2 ^ 40 / W + 1 ∧ (W = 8184 ∨ W = 4092)) ∧ _ := ⟨by
    have := with_spec hr c W (hc c e); rw [es] at this
    have := (spec_ok _).1 this
    exact ⟨this.1, this.2, by have := hc c e; omega⟩, hG⟩
  rw [nonceAt_eq]
  unfold glaze_helped.nonce.build glaze_helped.nonce.build_loop
  refine ⟨fun hp hn => ?_, fun y hy => ?_⟩
  · have := Runs.retry (glaze_helped.nonce.build_loop.body s p t g0) (attempt r S g f) (Keeps' (Fips204.toMat A)) (fun d j => Gives d f j)
      (Built W (Fips204.toMat A) f) d i hd fun d j h => turn_runs hx hw hr hG hS g0 g hg bg f h fun n _ b => hp _ _ List.length_ofFn b
    rw [hn] at this
    rw [show loop _ d = div from this]
    simp
  · refine spec_bind (retry_some (glaze_helped.nonce.build_loop.body s p t g0) (attempt r S g f) (Keeps' (Fips204.toMat A))
      (fun d j => Gives d f j) (Built W (Fips204.toMat A) f) d i hd (fun d j h x hx' => ?_) y hy) ?_
    · have := turn_runs hx hw hr hG hS g0 g hg bg f h fun n hn _ => 
        both_some _ (fun n : Nonce × ℕ => rounding (read f n.2 64) (centreBy r S g n.1)) (·.2 + 64) hx' n hn
      rwa [show attempt r S g f j = some x from hx'] at this
    · rintro ⟨d', v, c⟩ h
      exact (spec_ok _).2 h

end Nc

theorem nonces : Dealt.Nonces := Nc.nonces'

end Refine.PingoHelped.Far
