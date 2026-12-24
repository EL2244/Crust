import Refine.Pingo.Proof.Late.Veil
import Refine.Pingo.Proof.Draws.Nonce
/-! # The nonce on a veiled image -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
namespace Late
open Dr Rn Sq
open Nc hiding Made Built Turned turn_runs
open Refine.Glaze.Nonce (rows_spec wipe_rows)

theorem plus_spec (v : Slice Mldsa.Poly) (lv : v.length = 6) (rv : Mldsa.AllRed v.val 6) (w : alloc.vec.Vec Mldsa.Poly) (I : Common.Vec 6 Fq) (lw : w.length = 6)
    (h : ∀ p (hp : p < 1536), nat w.val p = (I ⟨p, hp⟩).val) : nonce.late.build_loop0_loop0 ⟨0#usize, 6#usize⟩ v w ⦃ r => r.length = 6 ∧
      ∀ p (hp : p < 1536), nat r.val p = ((I + six v.val) ⟨p, hp⟩).val ⦄ := by
  unfold nonce.late.build_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec Mldsa.Poly) => r.length = 6 ∧ ∀ p (hp : p < 1536),
    nat r.val p = (if p / 256 < k then (I + six v.val) ⟨p, hp⟩ else I ⟨p, hp⟩).val) _ _ _ _ (by simp) ⟨lw, by simpa using h⟩ ?_ ?_
  · rintro j it it' r hj e ⟨q1, q2⟩
    have hj : j.val < 6 := hj
    simp only [nonce.late.build_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Sto.vmut r j (by simpa [q1] using hj)) ?_
    rintro ⟨_, back⟩ ⟨rfl, hb⟩
    simp only [uncurry_apply_pair]
    step with Sto.sget v j (by simpa [lv] using hj) as ⟨b, eb⟩
    have old (i : ℕ) (hi : i < 256) : ((r.val[j.val]!).val[i]!).val = (I ⟨256 * j.val + i, by omega⟩).val := by
      have := q2 (256 * j.val + i) (by omega)
      rwa [nat, show (256 * j.val + i) / 256 = j.val by omega, show (256 * j.val + i) % 256 = i by omega, if_neg (lt_irrefl _)] at this
    step with Mldsa.add_assign_spec _ b (fun i hi => old i hi ▸ ZMod.val_lt _) (eb ▸ rv.2 _ hj) as ⟨s, s1, s2⟩
    refine ⟨_, rfl, by simp [hb, q1], fun p hp => ?_⟩
    rw [nat, hb, Sto.bang_set _ _ _ _ (by simpa [q1] using hj)]
    split
    · next c =>
      have := congrArg (·[p % 256]'(Nat.mod_lt _ (by decide))) s2
      simp only [Vector.getElem_zipWith, Kg.rq_at] at this
      rw [old _ (Nat.mod_lt _ (by decide)), ZMod.natCast_zmod_val, eb,
        show (⟨256 * j.val + p % 256, _⟩ : Fin (6 * 256)) = ⟨p, hp⟩ from Fin.ext (by dsimp only; omega), ← c] at this
      rw [if_pos (by omega), Pi.add_apply, six, ← ZMod.val_cast_of_lt (s1 _ (Nat.mod_lt p (by decide))), this]
    · rw [← nat, q2 p hp]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨q1, q2⟩
    simp only [nonce.late.build_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q1, fun p hp => by rw [q2 p hp, if_pos (by show _ < 6; omega)]⟩

variable (hx : Laws) (hw : Words64) {G : key.Group} {r A} {t : key.Turn} {S} (hr : OnRow G.d r) (hG : IsGroup G A)
  (hS : IsShape t.shape r S) (g0 : Slice I128) (g) (hg : ints g0.val = (List.ofFn g).take 256) (bg : ∑ k : Fin 257, g k ^ 2 < 2 ^ 170) (f : Flow)
  (v : Slice Mldsa.Poly) (lv : v.length = 6) (rv : Mldsa.AllRed v.val 6)
attribute [local irreducible] rounding centreBy baseOf firstKept
abbrev Made := alloc.vec.Vec Ints × alloc.vec.Vec (Std.Array U16 256#usize) × glaze.draw.Draw
def Keeps (A : Common.Mat) (v : Common.Vec 6 Fq) (y : Nonce) : Prop := ∀ c, (Common.image A (JointTest.parts y) + v) c ≠ -1
def Built (A : Common.Mat) (v : Common.Vec 6 Fq) (f : Flow) (x : Made) (y : Nonce × ℕ) : Prop :=
  Gives x.2.2 f y.2 ∧ x.1.length = 11 ∧ joined x.1.val = y.1 ∧ (∀ k, |y.1 k| < 2 ^ 45) ∧ x.2.1.length = 6 ∧
    x.2.1.val.flatMap (nats ·.val) = List.ofFn fun k => (JointTest.cells (Common.image A (JointTest.parts y.1) + v) k).val
def Turned (A : Common.Mat) (v : Common.Vec 6 Fq) (f : Flow) (c : ControlFlow glaze.draw.Draw Made) (y : Nonce × ℕ) : Prop :=
  (Keeps A v y.1 → ∃ x, c = .done x ∧ Built A v f x y) ∧ (¬ Keeps A v y.1 → ∃ d, c = .cont d ∧ Gives d f y.2)

include hx hw hr hG hS hg bg lv rv in
theorem turn_runs {d j} (h : Gives d f j) (ends : ∀ n ∈ firstKept 64 (baseOf r) f j, (∀ i, |centreBy r S g n.1 i| < 2 ^ 110) →
    (rounding (read f n.2 64) (centreBy r S g n.1)).isSome) : Runs (nonce.late.build_loop0.body G.public t g0 v G.samplers d) (attempt r S g f j)
      (Turned (Fips204.toMat A) (six v.val) f) := by
  have hs : Ready G.samplers r := by have := Nc.new_spec hr; rw [hG.1] at this; simpa only [spec_ok] using this
  unfold nonce.late.build_loop0.body attempt
  refine Runs.bind (draw_runs hx hs h) ?_
  rintro ⟨z, d1⟩ n hn H
  dsimp only at H
  have l1 := H.1; have e1 := H.2.1; have b1 := H.2.2.1; have b2 := H.2.2.2.1; have g1 := H.2.2.2.2
  clear H
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, lift, L_eq, K_eq, eleven, ct.open, alloc.vec.Vec.deref_mut,
    uncurry_apply_pair]
  have dz : (alloc.vec.Vec.deref z.val).val = z.val.val := by simp
  refine Runs.step (spec_mono (centres_spec hw hr hS _ hs.1 g0 g hg bg (alloc.vec.Vec.deref z.val) (by simpa using l1) (by rwa [dz, e1])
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
  step with all_spec hx hw hs.2.2 k.val (alloc.vec.Vec.deref c.val) o.slice (by simpa using l2) lo
    (fun i => by rw [dc, e2]; exact (b3 i).trans (by norm_num)) y (by rw [e3, dc, e2]; exact hy) as ⟨z', l4, e4, b4⟩
  rw [dc, e2] at b4
  have small (i) : |y i| < 2 ^ 45 := by have := abs_le.1 (b4 i); have := abs_lt.1 (b3 i); rw [abs_lt]; omega
  have dv : (alloc.vec.Vec.deref (⟨z'⟩ : alloc.vec.Vec Ints)).val = z'.val := by simp
  have fm : Glaze.setOf G.public.format = .MlDsa65 := by rw [hG.2.1]; simp [params.FORMAT, Glaze.setOf]
  step with Glaze.Nonce.image_spec hw G.public A (by rw [fm]; rfl) (by rw [fm]; rfl) hG.2.2 (alloc.vec.Vec.deref (⟨z'⟩ : alloc.vec.Vec Ints))
    (by rw [dv]; exact l4) (by
      rw [dv]
      intro p hp x hx'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 ha
      obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.1 hx'
      have l5 : z'.val.length = 11 := l4
      have := small ⟨256 * m + i, by omega⟩
      rw [← e4, joined] at this
      simp only [show (256 * m + i) / 256 = m by omega, show (256 * m + i) % 256 = i by omega, getElem!_pos z'.val m hm] at this
      rw [Glaze.ip, Vector.getElem_ofFn]; exact this) as ⟨w0, l0, e5⟩
  rw [dv, image_eq A _ l4, e4, flat_nat _ 6 l0, List.ofFn_inj] at e5
  step with plus_spec v lv rv w0 _ l0 (fun p hp => congrFun e5 ⟨p, hp⟩) as ⟨w, l5, e5⟩
  have dw : (alloc.vec.Vec.deref w).val = w.val := by simp
  generalize hI : Common.image (Fips204.toMat A) (JointTest.parts y) + six v.val = I at e5
  have at' (p : ℕ) (hp : p < 1536) : nat w.val p = (I ⟨p, hp⟩).val := e5 p hp
  step with cells_spec (alloc.vec.Vec.deref w) u.slice (by simpa using l5) lu (fun p hp => by rw [dw, at' p hp]; exact ZMod.val_lt _)
    as ⟨top, cs, l6, e6, e7⟩
  rw [dw] at e6 e7
  rw [wipe_rows _ 0#u32 rfl]
  simp only [bind_tc_ok]
  have good : Keeps (Fips204.toMat A) (six v.val) y ↔ ¬ top = true := by
    unfold Keeps
    have := none_top (n := 6 * 256) (q := Common.q) I (nat w.val) at'
    rw [show Common.q - 1 = 8380416 by rw [Mldsa.q_val]] at this
    rw [hI, e6]; exact this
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
    have : (I k).val < 8380417 := ZMod.val_lt _
    rw [e7 k.val k.2, at' k.val k.2, JointTest.cells, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have q : (I k).val ≠ 8380416 := fun e => c (e6.2 ⟨k.val, k.2, (at' k.val k.2).trans e⟩)
    omega

theorem veils : Veils := by
  refine ⟨cancels, fun r S A g => ?_, fun hw => ⟨fun Γ key K a actives x hk ha _ lx => veil_runs (laws hw) hk a actives x ha lx, ?_⟩⟩
  · funext f
    unfold nonceAt Pingo.nonceAt JointTest.images
    simp only [add_zero, Finset.mem_filter_univ]
  intro G r hr A t S d f i g0 g v hG hS hd hg bg lv rv
  have hx := laws hw
  rw [show nonceAt r S (Fips204.toMat A) g (six v.val) f = retry (attempt r S g f) (Keeps (Fips204.toMat A) (six v.val)) from rfl]
  unfold nonce.late.build nonce.late.build_loop0
  refine ⟨fun hp hn => ?_, fun y hy => ?_⟩
  · have := Runs.retry (nonce.late.build_loop0.body G.public t g0 v G.samplers) (attempt r S g f) (Keeps (Fips204.toMat A) (six v.val)) (fun d j => Gives d f j)
      (Built (Fips204.toMat A) (six v.val) f) d i hd fun d j h => turn_runs hx hw hr hG hS g0 g hg bg f v lv rv h fun n _ b => hp _ _ List.length_ofFn b
    rw [hn] at this
    rw [show loop _ d = div from this]
    simp
  · refine spec_bind (retry_some (nonce.late.build_loop0.body G.public t g0 v G.samplers) (attempt r S g f) (Keeps (Fips204.toMat A) (six v.val))
      (fun d j => Gives d f j) (Built (Fips204.toMat A) (six v.val) f) d i hd (fun d j h x hx' => ?_) y hy) ?_
    · have := turn_runs hx hw hr hG hS g0 g hg bg f v lv rv h fun n hn _ => 
        both_some _ (fun n : Nonce × ℕ => rounding (read f n.2 64) (centreBy r S g n.1)) (·.2 + 64) hx' n hn
      rwa [show attempt r S g f j = some x from hx'] at this
    · rintro ⟨y', c, d'⟩ h
      exact (spec_ok _).2 h

end Late
end Refine.Pingo
