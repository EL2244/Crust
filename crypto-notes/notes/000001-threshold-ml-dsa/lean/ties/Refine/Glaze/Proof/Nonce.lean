import Refine.Glaze.Proof.Nonce.Build
import Refine.Glaze.Proof.Nonce.Near
/-! # The nonce -/
noncomputable section
namespace Refine.Glaze.Nonce
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec)

open Mldsa (IsMatrix)
variable {l k : ℕ} {t : Rest}

theorem attempt_mem {A : Vector (Vector Rq l) k} {cell : ℕ} {g f i y} (h : KeyIn l k t)
    (e : attempt t A cell g f i = some y) : ∃ n j, Drawn l k t n ∧ roundAll f (centres l k t g n) j = some (y.1.y, y.2) ∧ i ≤ j ∧
      y.1.cells = (image A y.1.y).map (· / cell) := by
  obtain ⟨⟨n, j⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨z, j'⟩, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  exact ⟨n, j, (draw_drawn h e1).1, e2, (draw_drawn h e1).2, rfl⟩
theorem rounded_small (h : KeyIn l k t) {g n f j y} (hn : Drawn l k t n) (hg : Glaze.sq (lifted g).toList ≤ (2 ^ 107) ^ 2)
    (e : roundAll f (centres l k t g n) j = some y) : y.1.length = l + k ∧ ∀ v ∈ y.1, Small 45 v := by
  obtain ⟨a, b, -⟩ := roundAll_mem e
  have lc : (centres l k t g n).length = l + k := by simp [centres]
  rw [lc] at a b
  refine ⟨a, fun v hv => small_iff.2 fun i hi => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have h1 := abs_le.1 (b j (a ▸ hj) i hi)
  have h2 := abs_le.1 (centres_le h hn hg (a ▸ hj) i hi)
  have h3 := abs_le.1 (roundedUp_near ((centres l k t g n)[j]!)[i]! 64 (by norm_num))
  rw [← getElem!_pos y.1 j hj, ← getElem!_pos _ i hi, abs_lt]
  omega
theorem retry_on {α : Type} {T : ℕ → Option (α × ℕ)} {keep : α → Prop} (hT : ∀ j x, T j = some x → j < x.2) {i x}
    (h : retry T keep i = some x) : i < x.2 := by
  have on (n : ℕ) : ∀ j, tried T n i = some j → i ≤ j := by
    induction n with
    | zero => intro j e; cases e; exact le_rfl
    | succ n ih =>
      intro j e
      obtain ⟨y, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨j', e1, e2⟩ := Option.bind_eq_some_iff.1 e'
      exact (ih _ e1).trans (hT _ _ e2).le
  unfold retry at h
  split at h
  · obtain ⟨j, e1, e2⟩ := Option.bind_eq_some_iff.1 h
    exact (on _ _ e1).trans_lt (hT _ _ e2)
  · cases h

theorem yields : Yields := by
  intro l k t A cell bits x f i h hc hx y e
  have hg := lifted_le hx
  have lc (n) : (centres l k t (x.g.take 256) n).length = l + k := by simp [centres]
  obtain ⟨keep, j, e'⟩ := retry_mem e
  obtain ⟨n, j', hn, er, -, cells⟩ := attempt_mem h e'
  have small := rounded_small h hn hg er
  have im := image_lt A y.1.y
  refine ⟨retry_on (fun j x e => ?_) e, small.1, small.2, ⟨n, hn, fun j hj c => ?_⟩, keep, cells, by rw [cells, List.length_map, im.1],
    fun v hv => ?_⟩
  · obtain ⟨n, j', -, er, le, -⟩ := attempt_mem h e
    have := (roundAll_mem er).2.2
    have := h.sizes
    rw [lc] at *
    dsimp only at *
    omega
  · rw [get_fin, get_fin]
    exact (roundAll_mem er).2.1 j (by rw [lc]; exact hj) c c.isLt
  · rw [cells] at hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have := im.2 w hw
    have : w ≠ q - 1 := fun e => keep (e ▸ hw)
    exact Nat.div_lt_of_lt_mul (by omega)

theorem build_runs (hw : Words64) {s} (hs : Ready s l k t) (p : fips.Public) (A : Vector (Vector Rq l) k)
    (hl : (par (setOf p.format)).l = l) (hk : (par (setOf p.format)).k = k) (hA : IsMatrix p.a A) (hc : 128 ≤ s.cell.val)
    (T : key.Tested) (hT : restOf T = t) (hL : T.l.val = l) (h : KeyIn l k t) {f i} (d) (hd : Gives d f i) (g0 : Slice I128)
    (h0 : g0.length = 256) (hg : Glaze.sq (lifted (ints g0.val)).toList ≤ (2 ^ 107) ^ 2) :
    Runs (nonce.build d s p T g0) (build t A s.cell.val.toNat (ints g0.val) f i) fun r y => nonceOf r.1 = y.1 ∧ Gives r.2 f y.2 := by
  subst hT
  have big := hw.max
  have size := h.sizes
  have sl := hs.l
  have sk := hs.k
  have key : Runs (nonce.build_loop0 d s p T g0) (build (restOf T) A s.cell.val.toNat (ints g0.val) f i) fun r y =>
      nonceOf ⟨r.1, r.2.1⟩ = y.1 ∧ Gives r.2.2 f y.2 := by
    unfold nonce.build_loop0 build
    refine Runs.retry _ _ _ (fun d j => Gives d f j) _ d i hd fun d j hd => ?_
    unfold nonce.build_loop0.body attempt
    refine Runs.bind (draw_runs hw hs d hd) ?_
    rintro ⟨n0, d1⟩ ⟨n, j1⟩ en ⟨e1, g1⟩
    have hn := (draw_drawn h en).1
    dsimp only at e1 g1 hn
    subst e1
    have d0 : (alloc.vec.Vec.deref n0).val = n0.val := by simp
    refine Runs.step ?_
    step with centres_spec hw T g0 (alloc.vec.Vec.deref n0) hL h (d0 ▸ hn) h0 hg as ⟨cs, ec⟩
    rw [d0] at ec
    have lc : cs.val.length = l + k := by simpa [centres] using congrArg List.length ec
    refine Runs.step ?_; step as ⟨m, em⟩
    refine Runs.step ?_; step as ⟨m', em'⟩
    rw [← ec]
    refine Runs.bind (round_all hw d1 g1 s.rounder hs.rounder cs m' _ rfl (by omega) (by omega) fun j hj e he => by
      rw [ec]; exact (centres_le h hn hg (by omega) e he).trans_lt (by norm_num)) ?_
    rintro ⟨d2, y1⟩ ⟨y, j2⟩ ey ⟨e2, g2⟩
    rw [ec] at ey
    have small := rounded_small h hn hg ey
    dsimp only at e2 g2 small
    subst e2
    refine Runs.some ?_
    simp only [uncurry_apply_pair]
    rw [wipe_rows _ 0#i64 rfl, wipe_rows _ 0#i128 rfl]
    simp only [bind_tc_ok]
    have d2' : (alloc.vec.Vec.deref y1).val = y1.val := by simp
    step with image_spec hw p A hl hk hA (alloc.vec.Vec.deref y1) (by simpa using small.1) (d2' ▸ small.2) as ⟨w, lw, ew⟩
    rw [d2'] at ew
    step with cells_spec hw s.k s.cell w (alloc.vec.Vec.with_capacity _ s.k) rfl (by omega) (by have := hA.2.2.1; omega) hc (by rw [ew]; exact (image_lt _ _).2)
      as ⟨top, cells, t1, t2⟩
    rw [wipe_rows _ 0#u32 rfl]
    rw [ew] at t1 t2
    simp only [ct.open, bind_tc_ok]
    cases top
    · exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, by rw [nonceOf, t2], g2⟩, fun c => absurd (fun m => by simpa using t1.2 m) c⟩
    · exact (spec_ok _).2 ⟨fun c => absurd (t1.1 rfl) c, fun _ => ⟨_, rfl, g2⟩⟩
  unfold nonce.build
  generalize build _ _ _ _ _ _ = o at key ⊢
  cases o with
  | none => rw [show nonce.build_loop0 d s p T g0 = div from key]; exact bind_tc_div _
  | some y =>
    refine spec_bind key ?_
    rintro ⟨a, b, c⟩ h
    exact (spec_ok _).2 h

theorem new_spec (g : session.Group) (hg : (setting g).Ok g) (hf : g.derived.format = g.row.format) (T : key.Tested)
    (hv : pairs T.variances.val = (setting g).variances) (h0 : (T.wide.1.val, T.wide.2.val) = (setting g).wide) (h : KeyIn (setting g).l (setting g).k (restOf T)) :
    nonce.Samplers.new g.derived ⦃ s => Ready s (setting g).l (setting g).k (restOf T) ∧ s.cell = g.derived.cell ⦄ := by
  unfold nonce.Samplers.new nonce.Samplers.with_variances
  step with Start.variances_spec g hg as ⟨a, ea⟩
  have same : (g.derived.var0.1.val, g.derived.var0.2.val) = (g.derived.var2.1.val, g.derived.var2.2.val) ↔
      (restOf T).v₀ = (restOf T).v₂ := by
    have p := h.positive
    have a2 := h.fits.2.1.1
    have a0 := h.allowed.1
    obtain ⟨z, w, e2⟩ := List.length_eq_two.1 (show T.variances.val.length = 2 by simp)
    simp only [setting, pairs, e2, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hv h0
    simp only [restOf, fraction, e2, List.getElem!_cons_succ, List.getElem!_cons_zero, Prod.mk.injEq] at p a2 a0 ⊢
    omega
  rw [← hv] at ea
  obtain ⟨x, y, e1⟩ := List.length_eq_two.1 (show a.val.length = 2 by simp)
  obtain ⟨z, w, e2⟩ := List.length_eq_two.1 (show T.variances.val.length = 2 by simp)
  have a1 := h.fits.1; have a2 := h.fits.2.1
  have v1 : (restOf T).v₁ = (x.1.val.toNat, x.2.val.toNat) ∧ (restOf T).v₂ = (y.1.val.toNat, y.2.val.toNat) := by
    simp only [pairs, e1, e2, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at ea
    simp [restOf, fraction, e2, ea]
  rw [v1.1] at a1; rw [v1.2] at a2
  unfold Gauss.Allowed at a1 a2
  dsimp only at a1 a2
  have cast (v : I64) (hv : 0 < v.val.toNat) : (IScalar.hcast .U64 v).val = v.val.toNat := by
    have : v.val < 2 ^ 63 := by scalar_tac
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by simp; omega)]
  have r0 : a.index_usize 0#usize = ok x := by simp [Array.index_usize, e1]
  have r1 : a.index_usize 1#usize = ok y := by simp [Array.index_usize, e1]
  step as ⟨L, eL⟩
  step as ⟨K, eK⟩
  rw [hf] at eL eK
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  dsimp only at a1 a2 v1
  simp only [r0, r1, lift, bind_tc_ok, uncurry_apply_pair]
  have fits := h.fits
  rw [v1.1, v1.2, ← cast x1 (by omega), ← cast x2 (by omega), ← cast y1 (by omega), ← cast y2 (by omega)] at fits
  step with Gauss.new_spec (IScalar.hcast .U64 x1, IScalar.hcast .U64 x2) (IScalar.hcast .U64 y1, IScalar.hcast .U64 y2) L K
    (by rw [eL, eK]; exact fits) as ⟨sh, es⟩
  step with rounder_new_spec as ⟨r, er⟩
  rw [eL, eK, cast x1 (by omega), cast x2 (by omega), cast y1 (by omega), cast y2 (by omega), ← v1.1, ← v1.2] at es
  simp only [Start.pair_ne, bind_tc_ok, same]
  by_cases c : (restOf T).v₀ = (restOf T).v₂
  · rw [if_neg (by simp [c])]
    exact (spec_ok _).2 ⟨⟨es, er, by rw [if_pos c], eL, eK⟩, rfl⟩
  rw [if_pos (by simp [c])]
  obtain ⟨fp, k1⟩ := h.wide.resolve_left c
  step with Start.three_spec g hg as ⟨u, eu⟩
  step with read_spec u 1#usize (by simp) as ⟨u1, u2, e3⟩
  have e4 : (u1.val, u2.val) = (T.wide.1.val, T.wide.2.val) := by
    obtain ⟨x, y, z, e⟩ := List.length_eq_three.1 (show u.val.length = 3 by simp)
    rw [e] at eu e3
    rw [h0, ← (List.cons.inj (List.cons.inj eu).2).1, show y = (u1, u2) from e3.symm]
  have v0 : (restOf T).v₀ = (u1.val.toNat, u2.val.toNat) := by simp only [restOf, fraction, ← (Prod.mk.inj e4).1, ← (Prod.mk.inj e4).2]
  have a0 := fp.1
  rw [v0] at a0
  unfold Gauss.Allowed at a0
  dsimp only at a0
  rw [v0, ← cast u1 (by omega), ← cast u2 (by omega)] at fp
  step with Gauss.planes_new_spec (IScalar.hcast .U64 u1, IScalar.hcast .U64 u2) 1#usize fp as ⟨pl, ep⟩
  refine ⟨es, er, ?_, eL, eK⟩
  rw [if_neg c, v0, ← cast u1 (by omega), ← cast u2 (by omega)]
  exact ⟨k1, pl, rfl, ep⟩
theorem makes : Makes := fun g t hg hf hv h0 h => let ⟨s, e, _⟩ := spec_imp_exists (new_spec g hg hf t hv h0 h); ⟨s, e⟩

theorem builds : Builds := by
  intro _ g A K O hw hg G fits h d f i x g0 hd hx e0
  have made := new_spec g hg G.format.1 K.tested fits.2.1 fits.2.2.2.2.2.2.2.2.2.2.2.2.2 h
  rw [G.samplers, spec_ok] at made
  obtain ⟨r, c⟩ := made
  have cell : 128 ≤ g.samplers.cell.val := by
    have h1 := G.cell
    have : (2 : ℤ) ^ (setting g).bits ≤ 2 ^ 15 := pow_le_pow_right₀ (by norm_num) hg.bits.2
    have : (0 : ℤ) < 2 ^ (setting g).bits := by positivity
    have q' : ((q : ℕ) : ℤ) = 8380417 := rfl
    rw [c]; by_contra; nlinarith
  have l0 : g0.length = 256 := by
    have := congrArg List.length e0
    rw [List.length_take, hx.1] at this
    simpa [ints] using this
  rw [← e0, ← c]
  exact build_runs hw r g.public A (by rw [G.format.2]; rfl) (by rw [G.format.2]; rfl) G.matrix cell K.tested rfl fits.2.2.2.1 h d hd
    g0 l0 (e0 ▸ lifted_le hx)

end Refine.Glaze.Nonce
