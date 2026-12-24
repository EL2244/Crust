import Refine.Pingo.Proof.Bodies
import Refine.Pingo.Proof.Draws.Nonce.Cells
/-! # The nonce -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Nc
open Dr Rn Sq
open Refine.Glaze (tried tried_shift)
open Refine.Glaze.Nonce (rows_spec wipe_rows)

/-- A loop gives the value of retry if each try that ends is computed. -/
theorem retry_some {α γ σ : Type} (body : σ → Result (ControlFlow σ γ)) (t : ℕ → Option (α × ℕ)) (keep : α → Prop) (At : σ → ℕ → Prop)
    (post : γ → α × ℕ → Prop) (s : σ) (i : ℕ) (h0 : At s i) (hs : ∀ s j, At s j → ∀ x ∈ t j, body s ⦃ r =>
      (keep x.1 → ∃ y, r = .done y ∧ post y x) ∧ (¬ keep x.1 → ∃ s', r = .cont s' ∧ At s' x.2) ⦄) (y) (e : y ∈ retry t keep i) :
    loop body s ⦃ r => post r y ⦄ := by
  have key : ∀ n s i, At s i → tried t n i >>= t = some y → keep y.1 →
      (∀ m < n, ¬ ∃ x ∈ tried t m i >>= t, keep x.1) → loop body s ⦃ r => post r y ⦄ := by
    intro n
    induction n with
    | zero =>
      intro s i h1 h2 k _
      rw [Glaze.loop_turn]
      refine spec_bind (hs s i h1 y (by simpa [tried] using h2)) fun r hr => ?_
      obtain ⟨z, rfl, hz⟩ := hr.1 k
      simpa using hz
    | succ n ih =>
      intro s i h1 h2 k lo
      cases e' : t i with
      | none => simp [tried_shift, e'] at h2
      | some x =>
        have sh (n : ℕ) : tried t (n + 1) i = tried t n x.2 := by rw [tried_shift, e']; rfl
        have k' : ¬ keep x.1 := fun k' => lo 0 (by omega) ⟨x, by simp [tried, e'], k'⟩
        rw [Glaze.loop_turn]
        refine spec_bind (hs s i h1 x e') fun r hr => ?_
        obtain ⟨s', rfl, h⟩ := hr.2 k'
        exact ih s' x.2 h (by rwa [sh] at h2) k fun m hm => by rw [← sh]; exact lo (m + 1) (by omega)
  have k := (Glaze.retry_mem e).1
  unfold Glaze.retry at e
  split at e
  · next h => exact key _ s i h0 e k fun m hm => Nat.find_min h hm
  · cases e

variable (hx : Laws) (hw : Words64) {G : key.Group} {r A} {t : key.Turn} {S} (hr : OnRow G.d r) (hG : IsGroup G A)
  (hS : IsShape t.shape r S) (g0 : Slice I128) (g) (hg : ints g0.val = (List.ofFn g).take 256) (bg : ∑ k : Fin 257, g k ^ 2 < 2 ^ 170) (f : Flow)
attribute [local irreducible] rounding centreBy baseOf firstKept
def attempt (r : Coin.Row) (S : Shaped) (g : Fin 257 → ℤ) (f : Flow) (i : ℕ) : Option (Nonce × ℕ) := do
  let n ← firstKept 64 (baseOf r) f i
  pure (← rounding (read f n.2 64) (centreBy r S g n.1), n.2 + 64)
theorem both_some {α β : Type} (a : Option α) (R : α → Option β) (k : α → ℕ) {x} (h : x ∈ (do let n ← a; pure (← R n, k n) : Option (β × ℕ))) :
    ∀ n ∈ a, (R n).isSome := by
  rintro n rfl
  cases e : R n with
  | none => simp [e] at h
  | some _ => rfl
theorem none_top {n q : ℕ} [NeZero q] (I : Fin n → ZMod q) (w : ℕ → ℕ) (h : ∀ p hp, w p = (I ⟨p, hp⟩).val) :
    (∀ i, I i ≠ -1) ↔ ¬ ∃ p < n, w p = q - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  have hm := ZMod.val_neg_one k
  exact ⟨fun c ⟨p, hp, e⟩ => c ⟨p, hp⟩ (ZMod.val_injective _ ((h p hp).symm.trans (e.trans hm.symm))),
    fun c i e => c ⟨i.val, i.2, (h i.val i.2).trans (e ▸ hm)⟩⟩
abbrev Made := glaze.draw.Draw × alloc.vec.Vec Ints × alloc.vec.Vec (Std.Array U16 256#usize)
def Keeps' (A : Common.Mat) (y : Nonce) : Prop := (JointTest.images A).image y ∈ (JointTest.images A).good
def Built (A : Common.Mat) (f : Flow) (x : Made) (y : Nonce × ℕ) : Prop :=
  Gives x.1 f y.2 ∧ x.2.1.length = 11 ∧ joined x.2.1.val = y.1 ∧ (∀ k, |y.1 k| < 2 ^ 45) ∧ x.2.2.length = 6 ∧
    x.2.2.val.flatMap (nats ·.val) = List.ofFn fun k => (JointTest.cells (Common.image A (JointTest.parts y.1)) k).val
theorem nonceAt_eq (r S A g f) : nonceAt r S A g f = retry (attempt r S g f) (Keeps' A) := rfl
/-- What a turn of build gives. -/
def Turned (A : Common.Mat) (f : Flow) (c : ControlFlow glaze.draw.Draw Made) (y : Nonce × ℕ) : Prop :=
  (Keeps' A y.1 → ∃ x, c = .done x ∧ Built A f x y) ∧ (¬ Keeps' A y.1 → ∃ d, c = .cont d ∧ Gives d f y.2)

include hx hw hr hG hS hg bg in
theorem turn_runs {d j} (h : Gives d f j) (ends : ∀ n ∈ firstKept 64 (baseOf r) f j, (∀ i, |centreBy r S g n.1 i| < 2 ^ 110) →
    (rounding (read f n.2 64) (centreBy r S g n.1)).isSome) : Runs (nonce.build_loop.body G.public t g0 G.samplers d) (attempt r S g f j)
      (Turned (Fips204.toMat A) f) := by
  have hs : Ready G.samplers r := by have := new_spec hr; rw [hG.1] at this; simpa only [spec_ok] using this
  unfold nonce.build_loop.body attempt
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
    (fun i => by rw [dc, e2]; exact (b3 i).trans (by norm_num)) y (by rw [e3, dc, e2]; exact hy) as ⟨v, l4, e4, b4⟩
  rw [dc, e2] at b4
  have small (i) : |y i| < 2 ^ 45 := by have := abs_le.1 (b4 i); have := abs_lt.1 (b3 i); rw [abs_lt]; omega
  have dv : (alloc.vec.Vec.deref (⟨v⟩ : alloc.vec.Vec Ints)).val = v.val := by simp
  have fm : Glaze.setOf G.public.format = .MlDsa65 := by rw [hG.2.1]; simp [params.FORMAT, Glaze.setOf]
  step with Glaze.Nonce.image_spec hw G.public A (by rw [fm]; rfl) (by rw [fm]; rfl) hG.2.2 (alloc.vec.Vec.deref (⟨v⟩ : alloc.vec.Vec Ints))
    (by rw [dv]; exact l4) (by
      rw [dv]
      intro p hp x hx'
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
  step with cells_spec (alloc.vec.Vec.deref w) u.slice (by simpa using l5) lu (fun p hp => by rw [dw, at' p hp]; exact ZMod.val_lt _)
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
    have : (I k).val < 8380417 := ZMod.val_lt _
    rw [e7 k.val k.2, at' k.val k.2, JointTest.cells, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have q : (I k).val ≠ 8380416 := fun e => c (e6.2 ⟨k.val, k.2, (at' k.val k.2).trans e⟩)
    omega
end Nc

open Nc in
theorem nonces : Nonces := by
  intro hw G r hr
  have hx := laws hw
  refine ⟨(spec_imp_exists (new_spec hr)).imp fun _ h => h.1, fun A t S d f i g0 g hG hS hd hg bg => ?_⟩
  rw [nonceAt_eq]
  unfold nonce.build nonce.build_loop
  refine ⟨fun hp hn => ?_, fun y hy => ?_⟩
  · have := Runs.retry (nonce.build_loop.body G.public t g0 G.samplers) (attempt r S g f) (Keeps' (Fips204.toMat A)) (fun d j => Gives d f j)
      (Built (Fips204.toMat A) f) d i hd fun d j h => turn_runs hx hw hr hG hS g0 g hg bg f h fun n _ b => hp _ _ List.length_ofFn b
    rw [hn] at this
    rw [show loop _ d = div from this]
    simp
  · refine spec_bind (retry_some (nonce.build_loop.body G.public t g0 G.samplers) (attempt r S g f) (Keeps' (Fips204.toMat A))
      (fun d j => Gives d f j) (Built (Fips204.toMat A) f) d i hd (fun d j h x hx' => ?_) y hy) ?_
    · have := turn_runs hx hw hr hG hS g0 g hg bg f h fun n hn _ => 
        both_some _ (fun n : Nonce × ℕ => rounding (read f n.2 64) (centreBy r S g n.1)) (·.2 + 64) hx' n hn
      rwa [show attempt r S g f j = some x from hx'] at this
    · rintro ⟨d', v, c⟩ h
      exact (spec_ok _).2 h

end Refine.Pingo
