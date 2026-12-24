import Refine.MoulinUnaided.Proof.Engine.Shared
/-! # src/engine/lattice.rs: the upload and the key step -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.lattice engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine
variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} (hH : Serves H) (hP : InPlace P D)
set_option maxRecDepth 4000
theorem ints_append {ty} {l l' : List (IScalar ty)} {n k x y} (h : Ints l n x) (h' : Ints l' k y) :
    Ints (l ++ l') (n + k) fun i => if i < n then x i else y (i - n) := by
  refine ⟨by simp [h.1, h'.1], fun i hi => ?_⟩
  rw [getElem!_pos _ i (by simp [h.1, h'.1, hi]), List.getElem_append]
  dsimp only
  split
  · rename_i c; rw [← getElem!_pos l i c, h.2 i (h.1 ▸ c), if_pos (h.1 ▸ c)]
  · rename_i c; rw [← getElem!_pos l' _ (by rw [h.1] at c ⊢; rw [h'.1]; omega), if_neg (h.1 ▸ c), h.1, h'.2 _ (by rw [h.1] at c; omega)]
/-- The coefficients of what Cm commits to. -/
theorem committed_coefs (ym : Fin 3 → Fin 256 → ℤ) (u ln : ℕ → ℤ) {i : ℕ} (hi : i < 5376) :
    coefs 128 (nth (Fin.append (six ym) fun c : Fin 36 => elem 128 u c + (ln c - co (elem 128 u c) 0 : ℤ))) i =
      if i < 768 then rows ym i else if i % 128 = 0 then ln (i / 128 - 6) else u (i - 768) := by
  unfold coefs
  show co (nth _ (i / 128)) (128 * (i % 128)) = _
  split
  · have e : nth (Fin.append (six ym) fun c : Fin 36 => elem 128 u c + (ln c - co (elem 128 u c) 0 : ℤ)) (i / 128) =
        six ym ⟨i / 128, by omega⟩ := by
      rw [nth, dif_pos (by omega)]; exact Fin.append_left _ _ ⟨i / 128, by omega⟩
    rw [e, six, co_poly, if_pos ⟨dvd_mul_right _ _, by omega⟩, rows]; congr 2 <;> simp <;> omega
  · have e : nth (Fin.append (six ym) fun c : Fin 36 => elem 128 u c + (ln c - co (elem 128 u c) 0 : ℤ)) (i / 128) =
        elem 128 u (i / 128 - 6) + (ln (i / 128 - 6) - co (elem 128 u (i / 128 - 6)) 0 : ℤ) := by
      rw [nth, dif_pos (by omega)]
      exact (congrArg _ (Fin.ext (by simp; omega))).trans (Fin.append_right _ _ ⟨i / 128 - 6, by omega⟩)
    rw [e, co_add, co_intCast]
    split
    · rename_i c; rw [if_pos (by omega), show i % 128 = 0 by omega]; ring
    · rw [if_neg (by omega), add_zero, elem, co_poly, if_pos ⟨dvd_mul_right _ _, by omega⟩]; congr 1; omega
theorem committed_holds {r} {ym : Fin 3 → Fin 256 → ℤ} {u z : ℕ → ℤ} (h : Residues r .Q1 5376 fun i => if i < 768 then rows ym i else
    if i % 128 = 0 then (if i / 128 - 6 < 12 then 0 else z (i / 128 - 6 - 12)) else u (i - 768)) : Holds r .Q1 128 42 (nth (Fin.append (six ym)
      fun c : Fin 36 => elem 128 u c + ((if c.val < 12 then 0 else z (c - 12)) - co (elem 128 u c) 0 : ℤ))) := by
  refine ⟨Residues.eq h fun i hi => (committed_coefs ym u (fun c => if c < 12 then 0 else z (c - 12)) hi).symm, fun k hk => ?_⟩
  rw [nth, dif_pos hk]
  refine Fin.addCases (m := 6) (n := 36) (fun g => ?_) (fun g => ?_) ⟨k, hk⟩
  · rw [Fin.append_left]; exact In_poly (by decide) _
  · rw [Fin.append_right]; exact (in_elem (by simp [Stride]) _ _).add (by decide) (In_intCast (by decide) _)
include hH in
theorem committed_spec (d : engine.sample.Draws) {ym : Slice I128} {lm : Slice _} {y z} (hy : Ints ym.val 768 y)
    (small : ∀ i < 768, |y i| < 2 ^ 126) (hz : Bigs lm.val 24 z) : committed d ym lm ⦃ r => Residues r .Q1 5376 fun i =>
      if i < 768 then y i else if i % 128 = 0 then (if i / 128 - 6 < 12 then 0 else z (i / 128 - 6 - 12))
      else inTurn .Q1 4608 (stream H (bytes d.val) "gm" 0) (i - 768) ⦄ := by
  have bv := base_val; have big := usize_big
  have e768 : 6#usize * ring.BASE = ok 768#usize := eq_ok (by step*)
  unfold committed committed_loop0
  simp only [low_base.1, low_base.2, counts.2.2.1, bind_tc_ok]
  refine spec_bind (residues_zero _ _ (by decide)) fun o ho => ?_
  step as ⟨n, hn⟩
  have hn : n.val = 4608 := by omega
  refine spec_bind (residues_spec hH (names "gm" (by simp)) 0#usize n (by decide) (by omega) .Q1) fun gm hg => ?_
  rw [hn] at hg
  replace hg : Residues gm .Q1 4608 (inTurn .Q1 4608 (stream H (bytes d.val) "gm" 0)) := hg
  generalize inTurn .Q1 4608 (stream H (bytes d.val) "gm" 0) = u at hg ⊢
  refine spec_mono (rows_loop (fun g F => ∀ i < 5376, F i = (if i < 768 then y i else if i % 128 = 0 then
      (if i / 128 - 6 < 12 then 0 else z (i / 128 - 6 - 12)) else u (i - 768)) % prime g) _ (residues_iff.1 ho) rfl rfl ?_ ?_)
    fun r ⟨F, hF, all⟩ => hF.residues fun g hg i hi => by simpa [first] using all g hg i hi
  swap
  · intro it it' s e; simp only [committed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  intro g it it' s F hg' e hs _
  have g4 : g.val < 4 := hg'.2
  have f0 : g.val - first .Q1 = g.val := rfl
  simp only [committed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, counts.2.2.2.1, e768, counts.2.2.1]
  refine spec_bind (row_mut_spec hs g hg') fun ⟨row, back⟩ ⟨r1, r2⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun w : Slice U64 => w.val.length = 5376 ∧ ∀ i < 768, ((w.val[i]!).val : ℤ) = y i % prime g) ?_ fun w ⟨w1, w2⟩ => ?_
  · unfold committed_loop0_loop0
    refine index_loop _ (fun k (w : Slice U64) => w.val.length = 5376 ∧ ∀ i < k, ((w.val[i]!).val : ℤ) = y i % prime g) _ _ _ _
      (by decide) ⟨r1.1, by simp⟩ ?_ ?_
    · rintro i it it' w hi e ⟨a, b⟩
      have hi : i.val < 768 := hi
      simp only [committed_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine prime_at g4 fun p hp => ?_
      have := hy.1
      step as ⟨x, hx⟩
      have ex : x.val = y i := by rw [hx, ← hy.2 i hi, getElem!_pos _ _ (by omega)]
      refine spec_bind (of_wide_spec hp x (ex ▸ small i hi)) fun v hv => ?_
      step as ⟨w', hw'⟩
      refine ⟨_, rfl, by simp [hw', a], fun j hj => ?_⟩
      by_cases c : j = i.val
      · subst c; simp [hw', a, show i.val < 5376 by omega, hv, ex]
      · rw [← b j (by omega)]; simp [hw', List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
    · intro it it' w e h
      simp only [committed_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, h⟩
  step as ⟨t, tb, t1, t2, t3⟩
  refine spec_bind (row_spec (residues_iff.1 hg) g hg') fun q hq => ?_
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ t q (by have := hq.1; scalar_tac)) fun q' eq' => ?_
  have base (i) (hi : i < 5376) : (((tb q').val[i]!).val : ℤ) = (if i < 768 then y i else u (i - 768)) % prime g := by
    have := hq.1
    rw [t3, eq']; split
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ ‹_›]; exact w2 i ‹_›
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩]; simpa [first] using hq.2 (i - 768) (by omega)
  refine spec_bind (Pₘ := fun w : Slice U64 => Ring.Words w.val 5376 fun i => (if i < 768 then y i else if i % 128 = 0 then
      (if i / 128 - 6 < 12 then 0 else z (i / 128 - 6 - 12)) else u (i - 768)) % prime g) ?_
    fun w hw => (spec_ok _).2 ⟨_, _, rfl, r2 w _ hw, fun _ _ => rfl⟩
  unfold committed_loop0_loop1
  refine index_loop _ (fun k (w : Slice U64) => Ring.Words w.val 5376 fun i => (if i < 768 then y i else if i % 128 = 0 ∧ i / 128 - 6 < k then
      (if i / 128 - 6 < 12 then 0 else z (i / 128 - 6 - 12)) else u (i - 768)) % prime g) _ _ _ _ (by decide)
    ⟨by rw [t3, List.length_setSlice!, w1], fun i hi => by simpa using base i hi⟩ ?_ ?_
  · rintro c it it' w hc e ⟨a, b⟩
    have hc : c.val < 36 := hc
    simp only [committed_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, counts.2.1, counts.2.2.2.1]
    refine spec_bind (Pₘ := fun v : U64 => (v.val : ℤ) = (if c.val < 12 then 0 else z (c - 12)) % prime g) ?_ fun v hv => ?_
    · split
      · rw [if_pos (by scalar_tac)]; simp
      · refine prime_at g4 fun p hp => ?_
        have := hz.1
        step as ⟨k, hk⟩; step as ⟨x, hx⟩
        refine spec_mono (of_big_spec hp x) fun v hv => ?_
        rw [hv, if_neg (by scalar_tac), hx, ← getElem!_pos lm.val _ (by omega), hz.2 _ (by omega), hk]
    step as ⟨k, hk⟩; step as ⟨at', ha⟩; step as ⟨w', hw'⟩
    have ha : at'.val = 128 * (6 + c.val) := by rw [ha, bv, hk]
    refine ⟨_, rfl, by simp [hw', a], fun j hj => ?_⟩
    dsimp only
    by_cases e : j = at'.val
    · subst e
      rw [if_neg (by omega), if_pos (by omega), show at'.val / 128 - 6 = c.val by omega, ← hv]; simp [hw', a, hj]
    · have := b j hj
      simp only [hw', Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)] at this ⊢
      rw [this]; congr 1; split_ifs <;> first | rfl | omega
  · intro it it' w e h
    simp only [committed_loop0_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h.1, fun i hi => (h.2 i hi).trans ?_⟩
    have : (36#usize : Usize).val = 36 := rfl
    dsimp only; congr 1; split_ifs <;> first | rfl | omega
theorem bmod_val (x : ℤ) {m : ℕ} (h : m % 2 = 1) : Int.bmod x m = (x : ZMod m).valMinAbs := by
  haveI : NeZero m := ⟨by omega⟩
  rw [ZMod.valMinAbs_def_pos, Int.bmod_def, ← ZMod.val_intCast]; split <;> split <;> omega
theorem crs_a {c} (hc : CrsIs P D c) {k : Fin 176} (hk : k ∈ D.cts) (i : Usize) (e : i.val = k) :
    crs.Crs.impl.a c i ⦃ r => Holds r .Q1 1 1 fun _ => D.s.a k ⦄ := by
  obtain ⟨r, hr, h⟩ := hc.a k hk
  obtain ⟨lt, e'⟩ := List.getElem?_eq_some_iff.1 hr
  unfold crs.Crs.impl.a
  step as ⟨x, hx⟩
  exact Holds.one (by simpa [hx, e, e'] using h)
include hH in
theorem encrypt_spec {c} (hc : CrsIs P D c) (d : engine.sample.Draws) {f sk} (hf : FactorOf f 1 1 fun _ => sk) {k : Fin 176}
    (hk : k ∈ D.cts) (i : Usize) (e : i.val = k) : encrypt c d f i ⦃ r =>
      let nz := elem 1 (chain H (bytes d.val) 16 9062201101803 "nz" k) 0
      Short r.1.val 1 1 (fun _ => nz - cen π0 (pos Q (D.s.a k * sk + nz))) (2 ^ 52) ∧
        bytes r.2.val = single .Rest 1 (Moulin.Engine.upload (D.s.a k * sk + nz)) ⦄ := by
  have nv := n_val; have tp := tops.1
  unfold encrypt encrypt_loop
  refine spec_bind (crs_a hc hk i e) fun a ha => spec_bind (times_one ha hf) fun s hs => spec_bind chains.1 fun ch hch =>
    spec_bind (narrow_spec hH (names "nz" (by simp)) i ring.N (by have := k.2; clear * - e this; omega) (by rw [nv]; decide) hch (by clear * - tp; generalize top 16 9062201101803 = a at *; omega)) fun ph hp =>
    prime_at (g := 0#usize) (by decide) fun p hpr => ?_
  rw [nv, e] at hp
  have le := chain_le H (bytes d.val) 16 9062201101803 "nz" k
  have cz (j) (hj : j < 16384) : co (elem 1 (chain H (bytes d.val) 16 9062201101803 "nz" k) 0) j = chain H (bytes d.val) 16 9062201101803 "nz" k j := by
    conv_rhs => rw [← coefs_elem (d := 1) (.inl rfl) (chain H (bytes d.val) 16 9062201101803 "nz" k) j]
    simp [coefs, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  generalize elem 1 (chain H (bytes d.val) 16 9062201101803 "nz" k) 0 = nz at *
  generalize chain H (bytes d.val) 16 9062201101803 "nz" k = x at *
  generalize D.s.a k * sk = y at *
  clear hch; generalize top 16 9062201101803 = tb at *
  have p0 : prime (0#usize : Usize).val = π0 := rfl
  rw [p0] at hpr
  have dv : (π0 : ℤ) ∣ (Q : ℕ) := by decide
  have cn (j) : co (cen π0 (pos Q (y + nz))) j = Int.bmod (co y j + co nz j) π0 := by
    rw [co_cen, co_pos_eq, co_add, bmod_val _ (by decide)]; congr 1
    exact (ZMod.intCast_eq_intCast_iff _ _ _).2 (Int.emod_emod_of_dvd _ dv)
  have half (v : ℤ) : |Int.bmod v π0| < 2 ^ 49 := by have := bmod_half v (m := π0) (by decide); have : (π0 : ℤ) < 2 ^ 50 := by decide
                                                     omega
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec I64 => Short r.val 1 1 (fun _ => nz - cen π0 (pos Q (y + nz))) (2 ^ 52)) ?_ fun r hr => ?_
  · refine set_loop (fun s : alloc.vec.Vec I64 => s.val) (fun j w => w.val = co (nz - cen π0 (pos Q (y + nz))) j) (fun _ => True) _ _ ph
      (nv.trans hp.1.symm) trivial ?_ ?_
    · intro j it it' t hj e _ len old
      rw [nv] at hj len
      simp only [encrypt_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref,
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
      step as ⟨u, hu⟩; step as ⟨v, hv⟩
      rw [← getElem!_pos t.val _ (by omega), old] at hu hv
      refine spec_bind (prime_of hpr v) fun v1 h1 => spec_bind (row_spec (residues_iff.1 (holds_one.1 hs)) 0#usize (by decide)) fun row hrow => ?_
      have := hrow.1
      step as ⟨v2, h2⟩
      have h2 : (v2.val : ℤ) = co y j % π0 := by rw [h2, ← getElem!_pos row.val _ (by omega)]; exact hrow.2 j hj
      have pos : (0 : ℤ) < π0 := by decide
      have := Int.emod_lt_of_pos v.val pos; have := Int.emod_lt_of_pos (co y j) pos
      refine spec_bind (prime_add hpr v1 v2 (by omega) (by omega)) fun v3 h3 => ?_
      have := Int.emod_lt_of_pos (v1.val + v2.val : ℤ) pos
      refine spec_bind (prime_centre hpr v3 (by omega)) fun v4 h4 => ?_
      step as ⟨w, hw⟩
      refine put_spec' t j (by omega) fun _ back _ hb => (spec_ok _).2 ⟨_, w, rfl, hb w, ?_⟩
      have e4 : v4.val = Int.bmod (co y j + co nz j) π0 := by
        rw [h4, h3, h1, h2, hv, hp.2 j hj, cz j hj, Int.emod_bmod, ← Int.emod_bmod, ← Int.add_emod, Int.emod_bmod, add_comm]
      have := le j; have := half (co y j + co nz j)
      rw [hw, core.num.I64.wrapping_sub_val_eq, hu, hp.2 j hj, e4, co_sub, cn, cz j hj]
      rw [cz j hj] at this; rw [abs_le] at *; rw [abs_lt] at this; apply Int.bmod_eq_of_le <;> omega
    · intro it it' t e _ len all
      rw [nv] at len all
      simp only [encrypt_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, ⟨len, fun j hj => by rw [all j hj, coefs_one _ hj]⟩, fun _ _ => in_any _,
        fun _ _ => Moulin.Engine.size_le_iff.2 fun j => ?_⟩
      by_cases hj : j < 16384
      · have := le j; have := half (co y j + co nz j)
        rw [co_sub, cn, cz j hj] at *; rw [abs_le] at *; rw [abs_lt] at this; omega
      · rw [co_eq_zero _ (by omega)]; simp
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (holds_integers (.inl rfl) hs (l := r.deref) (by simpa using hr)) fun s1 h1 =>
    spec_bind (holds_slice (m' := .Rest) (.inl rfl) h1 ⟨by decide, by decide⟩ _ _ (s := 0) (t := 1) rfl nv le_rfl (by decide)) fun s2 h2 =>
    spec_bind (residues_scale h2.res _) fun s3 h3 => spec_bind (residues_write h3 (by decide)) fun b hb => (spec_ok _).2 ⟨hr, ?_⟩
  rw [hb, single, res]
  refine residueBytes_congr fun j hj => ?_
  have hj : j < 16384 := hj
  have ov : big OVER_FIRST * π0 ≡ 1 [ZMOD value .Rest] := by unfold OVER_FIRST; rw [big_three]; decide +kernel
  have n1 : coefs 1 (nth fun _ : Fin 1 => Moulin.Engine.upload (y + nz)) j = co (Moulin.Engine.upload (y + nz)) j := by
    simp [coefs, nth, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
  rw [coefs_one _ hj, n1, Moulin.Engine.upload, co_pos_eq, co_onCo, if_pos hj, ← value_eq.2.2.2, co_sub, co_add, co_sub, cn, co_pos_eq, co_add]
  refine .trans ?_ (Int.mod_modEq _ _).symm
  generalize co y j = a; generalize co nz j = b
  have dvd : (π0 : ℤ) ∣ (a + b) % (Q : ℕ) - Int.bmod (a + b) π0 :=
    ((bmod_modEq _ _).trans ((Int.mod_modEq _ _).of_dvd dv).symm).dvd
  obtain ⟨t, ht⟩ := dvd
  have : a + (b - Int.bmod (a + b) π0) ≡ π0 * t [ZMOD value .Rest] := by
    rw [← ht, ← add_sub_assoc]; exact (((Int.mod_modEq _ _).of_dvd (by decide +kernel)).symm.sub_right _)
  rw [ht, Int.mul_ediv_cancel_left _ (by decide)]
  refine (this.mul_right _).trans ?_
  rw [mul_right_comm, mul_comm (π0 : ℤ)]; simpa using ov.mul_right t
theorem res_eq {m d n} (hd : Stride d) {x y : ℕ → O} {z : Fin n → O} (h : ∀ k : Fin n, Cong (value m) (x k - y k) (z k)) :
    residueBytes m (16384 / d * n) (coefs d x - coefs d y) = res m d n z := by
  refine residueBytes_congr fun i hi => ?_
  have lt : i / (16384 / d) < n := Nat.div_lt_of_lt_mul hi
  have := (cong_iff _ _ _).1 (h ⟨_, lt⟩) (d * (i % (16384 / d)))
  simpa only [Pi.sub_apply, coefs, nth, lt, dif_pos, co_sub] using this
theorem sent_holds {r r' m d n x y} {z : Fin n → O} (hd : Stride d) (h : Holds r m d n y) (h' : Holds r' m d n x)
    (hn : 8 ∣ 16384 / d * n ∧ 16384 / d * n < 2 ^ 24) (e : ∀ k : Fin n, Cong (value m) (x k - y k) (z k)) :
    engine.lattice.sent r r' ⦃ b => bytes b.val = res m d n z ⦄ :=
  spec_mono (sent_spec h.res h'.res hn) fun _ hb => hb.trans (res_eq hd e)
/-- An error is sent with its map. -/
theorem sent_error {r m d n y b} {l : alloc.vec.Vec I64} {x} {z : Fin n → O} (hd : Stride d) (h : Holds r m d n y) (h' : Short l.val d n x b)
    (hn : 8 ∣ 16384 / d * n ∧ 16384 / d * n < 2 ^ 24) (e : ∀ k : Fin n, Cong (value m) (x k - y k) (z k)) {β} {g : _ → Result β} {post}
    (k : ∀ b : alloc.vec.Vec U8, bytes b.val = res m d n z → g b ⦃ post ⦄) :
    (do let r1 ← ring.residues.Residues.of m l.deref; let v ← engine.lattice.sent r r1; g v) ⦃ post ⦄ :=
  spec_bind (holds_of m (l := l.deref) (by simpa using h') (by omega)) fun _ h1 => spec_bind (sent_holds hd h h1 hn e) k
theorem push_bytes (v : alloc.vec.Vec (alloc.vec.Vec U8)) (b) {l y} (hv : owned v.val = l) (hb : bytes b.val = y) (few : l.length < 1000) :
    alloc.vec.Vec.push v b ⦃ r => owned r.val = l ++ [y] ⦄ :=
  spec_mono (push_val v b (by simp [← hv, owned] at few; omega)) fun r e => by simp [e, ← hv, ← hb, owned]
theorem ua_at {f S B} (h : FieldsAre D S f B) (hP : InPlace P D) (hj : P.j ∈ S) {β} {g : _ → Result β} {post}
    (k : ∀ r, Holds r .Q3 16 6 (nth fun e => B (.line (.ua P.j e))) → g r ⦃ post ⦄) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) f.ua P.s.place >>= g) ⦃ post ⦄ := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hP.place
  have len := h.ua.length_eq
  have := List.forall₂_iff_get.1 h.ua |>.2 P.s.place.val (by omega) lt
  simp only [List.get_eq_getElem, e, hj, if_true] at this
  step as ⟨r, hr⟩
  exact k r (hr ▸ this)
theorem interval_le (dk s k i) : |Engine.interval H dk (9 * 2 ^ 152) s k i| ≤ 9 * 2 ^ 152 := by
  have := kept_lt (b := Nat.size (2 * (9 * 2 ^ 152))) (m := 2 * (9 * 2 ^ 152)) (f := H.g (purpose "draw") [dk, ascii s, Wire.le 2 (4 * k)])
    (z := (9 * 2 ^ 152 : ℕ)) (by norm_num) i
  unfold Engine.interval stream; rw [abs_le]; omega
/-- The parts of the upload's draws. -/
theorem drawn_parts (H dk) (j : Party G) {x} (hx : x = drawnOf H dk j 0) :
    (secretsOf j fun v => Engine.small H dk v 0).1 = x.w ∧ (secretsOf j fun v => Engine.small H dk v 0).2 = x.e ∧
    elem 1 (Engine.small H dk "e0" 0) 0 = x.e0 0 ∧ elem 1 (Engine.small H dk "e1" 0) 0 = x.e1 0 ∧
    (∀ k : Fin 176, elem 1 (chain H dk 16 9062201101803 "nz" k) 0 = x.nz k) ∧
    (x.cu = fun (l : Fin 3) (k : Fin 8) => Engine.interval H dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + k)) ∧
    (∀ r : Fin 256, x.ym 0 r = chain H dk 21 182778553957199204 "ym" 0 r ∧ x.ym 1 r = chain H dk 5 5778 "ym" 1 r ∧
      x.ym 2 r = chain H dk 6 0 "ym" 2 r) ∧
    let ln (c : ℕ) : ℤ := if c < 12 then 0 else nth (nth (fun l : Fin 3 => moved
      ((fun k : Fin 8 => Engine.interval H dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + k)) + fun k : Fin 8 => chain H dk 51 0 "lane" 0 (8 * l + k)) 0)
      ((c - 12) / 8)) ((c - 12) % 8)
    x.gm = fun c : Fin 36 => elem 128 (inTurn .Q1 4608 (stream H dk "gm" 0)) c +
      (ln c - co (elem 128 (inTurn .Q1 4608 (stream H dk "gm" 0)) c) 0 : ℤ) := by
  have pick (a b c : String → ℕ → ℕ → ℤ) (r : ℕ) : ![a, b, c] 0 "ym" (0 : Fin 3) r = a "ym" 0 r ∧
      ![a, b, c] 1 "ym" (1 : Fin 3) r = b "ym" 1 r ∧ ![a, b, c] 2 "ym" (2 : Fin 3) r = c "ym" 2 r := ⟨rfl, rfl, rfl⟩
  subst hx
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_, fun _ => ?_, ?_⟩ <;> simp only [drawnOf]
  exact pick _ _ _ _
theorem cong_sent {N : ℕ} {x y z : O} (e : x - -y = z) : Cong N (x - -y) (pos N z) := e ▸ (cong_pos N _).symm
theorem first_ct (x : FirstDraws G) {k} (h : k ∈ D.cts) : D.first x 0 (.ct k) = Moulin.Engine.upload (D.s.a k * x.w .sk + x.nz k) := by
  rw [Scene.first.eq_def]; dsimp only; rw [if_pos h, Pi.zero_apply, add_zero]
theorem holding_snoc {m : ℕ} (f : Fin m → Cell → Fp) {k : ℕ} (hk : k < m) {s z : List U64} (h : Holding s (slotted k f))
    (hz : Below Moulin.P z (f ⟨k, hk⟩)) : Holding (s ++ z) (slotted (k + 1) f) := by
  unfold Holding slotted Below at *
  rw [List.range_succ, List.flatMap_append, List.map_append, ← h, List.flatMap_singleton, List.map_ofFn, nth, dif_pos hk, nats,
    List.map_append]
  exact congrArg₂ _ rfl hz
theorem slots_cell (l : Slice I64) {x b} (h : Short l.val 1 1 (fun _ => x) b) : ring.slot.slots l ⦃ r => Below Moulin.P r.val (cell x) ⦄ := by
  have : Ints l.val 16384 (co x) := ⟨h.ints.1, fun i hi => (h.ints.2 i hi).trans (coefs_one _ hi)⟩
  refine spec_mono (slots_spec l this) fun r hr => ?_
  rwa [show cell x = _ from funext fun c => cell.eq_1 x c]
include hH in
theorem encrypt_all {c} (hc : CrsIs P D c) (d : engine.sample.Draws) {x : FirstDraws G}
    (xnz : ∀ k : Fin 176, elem 1 (chain H (bytes d.val) 16 9062201101803 "nz" k) 0 = x.nz k) {sk} (hsk : FactorOf sk 1 1 fun _ => x.w .sk)
    (n : Usize) (hn : n.val = D.L.cts) (few : D.L.cts ≤ 176) (a : alloc.vec.Vec (alloc.vec.Vec U8)) {y} (h0 : owned a.val = [y])
    (p : alloc.vec.Vec I64) (hp : p.val = []) (s : alloc.vec.Vec U64) (hs : s.val = []) :
    upload_loop1 ⟨0#usize, n⟩ c d a p sk s ⦃ r =>
      owned r.1.val = y :: (List.range D.L.cts).map (fun k => single .Rest 1 (nth (fun k => D.first x 0 (.ct k)) k)) ∧
      PhasesAre r.2.1.val D (D.phase x) ∧ Holding r.2.2.val (slotted D.L.cts fun k => cell (D.phase x k)) ⦄ := by
  have big := usize_big
  unfold upload_loop1
  refine index_loop _ (fun n (r : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec I64 × alloc.vec.Vec U64) =>
    owned r.1.val = y :: (List.range n).map (fun k => single .Rest 1 (nth (fun k => D.first x 0 (.ct k)) k)) ∧
    Short r.2.1.val 1 n (nth (D.phase x)) (2 ^ 52) ∧ r.2.2.val.length = 16384 * n ∧
    Holding r.2.2.val (slotted n fun k => cell (D.phase x k))) _ _ _ _ (by simp)
    ⟨h0, ⟨⟨by simp [hp], by simp⟩, by simp, by simp⟩, by simp [hs], by rw [Holding, hs]; rfl⟩ ?_ ?_
  · rintro k it it' ⟨a, p, s⟩ lt e ⟨h1, h2, h3, h4⟩
    have k176 : k.val < 176 := by omega
    have mem : (⟨k, k176⟩ : Fin 176) ∈ D.cts := by simp [Scene.cts]; omega
    simp only [upload_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref] at h1 h2 h3 h4 ⊢
    refine spec_bind (encrypt_spec hH hc d hsk mem k rfl) fun ⟨u, y'⟩ ⟨e1, e2⟩ => ?_
    simp only [xnz ⟨k, k176⟩] at e1 e2
    have e1 : Short u.val 1 1 (fun _ => D.phase x ⟨k, k176⟩) (2 ^ 52) := e1
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (push_bytes _ _ h1 e2 (by simp; omega)) fun a' ha' =>
      spec_bind (slots_cell u.deref (by rw [deref_val]; exact e1)) fun z hz => ?_
    have lz : z.val.length = 16384 := by
      simpa only [nats, List.length_map, List.length_ofFn] using congrArg List.length hz
    refine spec_bind (secret_extend _ (fun _ => rfl) s z.deref (by simp [h3, lz]; omega)) fun s' hs' =>
      spec_bind (secret_extend _ (fun _ => rfl) p u.deref (by simp [h2.ints.1, e1.ints.1]; omega)) fun p' hp' =>
      (spec_ok _).2 ⟨_, rfl, ?_, ⟨?_, fun _ _ => in_any _, fun j hj => ?_⟩, by simp [hs', h3, lz]; ring, ?_⟩
    · have : nth (fun k => D.first x 0 (.ct k)) k.val = Moulin.Engine.upload (D.s.a ⟨k, k176⟩ * x.w .sk + x.nz ⟨k, k176⟩) :=
        (dif_pos k176).trans (first_ct x mem)
      rw [ha', List.range_succ, List.map_append, List.map_singleton, this]; rfl
    · have := ints_append h2.ints e1.ints
      refine ⟨by rw [hp', deref_val, this.1]; ring, fun j hj => ?_⟩
      rw [hp', deref_val, this.2 j (by omega)]; dsimp only; split
      · rfl
      · rw [coefs_one _ (by omega), coefs, show j / (16384 / 1) = k.val by omega]; simp only [nth, k176, dif_pos]; congr 1; omega
    · by_cases c : j < k.val
      · exact h2.small j c
      · rw [show j = k.val by omega]; simpa [nth, k176] using e1.small 0 one_pos
    · rw [hs', deref_val]; exact holding_snoc _ k176 h4 hz
  · rintro it it' ⟨a, p, s⟩ e ⟨h1, h2, -, h4⟩
    simp only [upload_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [hn] at h1 h2 h4; exact (spec_ok _).2 ⟨_, rfl, h1, h2, h4⟩
attribute [local irreducible] elem chain Engine.small Engine.interval inTurn moved top
include hH hP
theorem upload_step : ∀ c d f, CrsIs P D c → KeyOf d f → upload c P.s d ⦃ r => let o := Held.upload H P.j f D
    Is H P D 1 r.1 o.1 ∧ owned r.2.1.val = o.2.1 ∧ Holding r.2.2.val o.2.2 ⦄ := by
  intro c d f hc hk
  have nv := n_val; have big := usize_big; have caps := hP.laid.caps
  obtain ⟨v1, v2, v3, v4⟩ := value_eq
  unfold KeyOf at hk
  unfold Held.upload; rw [← hk]
  unfold Lattice.Insts.Moulin_mpcEngineEngine.upload
  refine spec_bind (draw_values hH hP d false) fun ⟨own, errors⟩ ⟨o1, o2, o3, o4⟩ => spec_bind hP.laid.sizes.1 fun n hn => ?_
  simp only [Std.uncurry_apply_pair, Bool.false_eq_true, if_false] at o1 o2 o3 o4 ⊢
  have one (s) (hs : s ∈ _) : engine.sample.small d (Rust.toStr s) 0#usize ring.N ⦃ r =>
      Short r.val 1 1 (fun _ => elem 1 (Engine.small H (bytes d.val) s 0) 0) 48 ⦄ :=
    spec_mono (small_spec hH (names s hs) 0#usize ring.N (by decide) (by rw [nv]; decide) (by rw [nv]; decide)) fun r hr =>
      (short_of (d := 1) (n := 1) (.inl rfl) (by rw [nv] at hr; exact hr) fun i => small_le ..).eq (.inl rfl) fun k hk => congrArg _ (Nat.lt_one_iff.1 hk)
  refine spec_bind (one "e0" (by simp)) fun e0 he0 => spec_bind (one "e1" (by simp)) fun e1 he1 => ?_
  generalize hx : drawnOf H (bytes d.val) P.j 0 = x
  replace hx := hx.symm
  obtain ⟨xw, xe, x0, x1, xnz, xcu, xym, xgm⟩ := drawn_parts H _ P.j hx
  clear hx
  rw [xw] at o2 o3; rw [xe] at o4; rw [x0] at he0; rw [x1] at he1
  have ymb (i r) : |x.ym i r| < 2 ^ 66 := by
    obtain ⟨-, -, -, -, -, -, t1, t2, t3, -⟩ := tops
    have a := chain_le H (bytes d.val) 21 182778553957199204 "ym" 0 r; have b := chain_le H (bytes d.val) 5 5778 "ym" 1 r
    have c := chain_le H (bytes d.val) 6 0 "ym" 2 r
    generalize top 21 _ = u at *; generalize top 5 _ = v at *; generalize top 6 _ = w at *
    rw [← (xym r).1] at a; rw [← (xym r).2.1] at b; rw [← (xym r).2.2] at c
    fin_cases i
    exacts [a.trans_lt (by omega), b.trans_lt (by omega), c.trans_lt (by omega)]
  unfold moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
  step as ⟨y0, hy0⟩
  refine spec_bind (Pₘ := fun y : alloc.vec.Vec I128 => Ints y.val 768 (rows x.ym)) ?_ fun ym hym => ?_
  · unfold upload_loop0
    refine index_loop _ (fun k (y : alloc.vec.Vec I128) => Ints y.val (256 * k) (rows x.ym)) _ _ _ _ (by decide) ⟨by simp [hy0], by simp⟩ ?_ ?_
    · intro i it it' y hi e hy
      have hi : i.val < 3 := hi
      simp only [upload_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
      refine spec_bind chains.2.2.2.2.2.2 fun a ⟨a0, a1, a2⟩ => ?_
      step as ⟨ch, hch⟩
      have rv : engine.params.ROWS.val = 256 := by simp [engine.params.ROWS]
      refine spec_bind (Pₘ := fun s : alloc.vec.Vec I128 => Ints s.val 256 (nth (x.ym ⟨i, hi⟩))) ?_ fun s hs => ?_
      · obtain ⟨-, -, -, -, -, -, t1, t2, t3, -⟩ := tops
        have W {w last} (hc : ChainIs ch w last) (fit) := wide_chain hH (d := d) (names "ym" (by simp)) i engine.params.ROWS (hi.trans (by norm_num)) (by rw [rv]; norm_num) hc fit
        have : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by scalar_tac
        rcases this with rfl | rfl | rfl
        · exact spec_mono (W (hch ▸ a0) (t1.trans (by norm_num))) fun s hs => ⟨rv ▸ hs.1, fun j hj => by rw [hs.2 j (by omega)]; rw [nth, dif_pos hj]; exact (xym ⟨j, hj⟩).1.symm⟩
        · exact spec_mono (W (hch ▸ a1) (t2.trans (by norm_num))) fun s hs => ⟨rv ▸ hs.1, fun j hj => by rw [hs.2 j (by omega)]; rw [nth, dif_pos hj]; exact (xym ⟨j, hj⟩).2.1.symm⟩
        · exact spec_mono (W (hch ▸ a2) (t3.trans (by norm_num))) fun s hs => ⟨rv ▸ hs.1, fun j hj => by rw [hs.2 j (by omega)]; rw [nth, dif_pos hj]; exact (xym ⟨j, hj⟩).2.2.symm⟩
      refine spec_bind (secret_extend _ (fun _ => rfl) y s.deref (by simp [hy.1, hs.1]; omega)) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
      have := ints_append hy hs
      refine ⟨by simp [hz, hy.1, hs.1]; ring, fun j hj => ?_⟩
      rw [hz, deref_val, this.2 j (by omega)]; dsimp only; split
      · rfl
      · rw [rows, show j / 256 = i.val by omega, show j % 256 = j - 256 * i.val by omega]; simp [nth, hi]
    · intro it it' y e hy
      simp only [upload_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]; exact (spec_ok _).2 ⟨_, rfl, hy⟩
  refine spec_bind (masks_spec hH d) fun ⟨iv, lm⟩ ⟨hiv, hlm⟩ => ?_
  simp only [Std.uncurry_apply_pair, secret_deref, secret_new, bind_tc_ok, Std.lift] at hiv hlm ⊢
  obtain ⟨z, hz, ez⟩ : ∃ z, Bigs lm.deref.val 24 z ∧ z = _ := ⟨_, deref_val lm ▸ hlm, rfl⟩
  refine spec_bind (committed_spec hH d (ym := ym.deref) (lm := lm.deref) (by simpa using hym) (fun i _ => ?_) hz) fun cm hcm => ?_
  · have := ymb; unfold rows nth; split <;> [split; simp] <;> [exact (this _ _).trans (by norm_num); simp]
  have hcm : Holds cm .Q1 128 42 (nth (Fin.append (six x.ym) x.gm)) := by
    have := committed_holds hcm
    rw [ez] at this; rw [xgm]; exact this
  refine spec_bind (negated_spec hP hc o2 o3) fun ng hng => ua_at hng hP (by simp) fun ua hua => ?_
  step as ⟨s2, h2⟩
  refine sent_error (z := fun i => D.first x 0 (.line (.ua P.j i))) (by simp [Stride]) hua (h2 ▸ o4.e2) (by decide)
    (fun k => by simp only [nth, k.2, dif_pos, v3]; exact cong_sent (by simp only [mapOf, Pi.neg_apply, Pi.zero_apply]; ring)) fun b0 hb0 => ?_
  step as ⟨i, hi⟩
  refine spec_bind (factor_one o3.sk _ o3.nominal) fun sk hsk => ?_
  step as ⟨i1, hi1⟩
  refine spec_bind (encrypt_all hH hc d xnz hsk n hn caps.1 _ (y := bytes b0.val) (by simp [owned, alloc.slice.Slice.into_vec]) _ (by simp) _ (by simp))
    fun ⟨data, ph, sh⟩ ⟨g1, g2, g3⟩ => ?_
  simp only [Std.uncurry_apply_pair] at g1 g2 g3 ⊢
  refine sent_error (z := fun _ => D.first x 0 (.ka 0)) (.inl rfl) hng.ka he0 (by decide)
    (fun k => by simp only [v2]; exact cong_sent (by simp only [mapOf, Pi.neg_apply, Pi.zero_apply]; ring)) fun b1 hb1 =>
    spec_bind (push_bytes _ _ g1 hb1 (by simp; omega)) fun d1 g1 => ?_
  refine sent_error (z := fun _ => D.first x 0 (.kb 0)) (.inl rfl) hng.kb he1 (by decide)
    (fun k => by simp only [v2]; exact cong_sent (by simp only [mapOf, Pi.neg_apply, Pi.zero_apply]; ring)) fun b2 hb2 =>
    spec_bind (push_bytes _ _ g1 hb2 (by simp; omega)) fun d2 g1 => ?_
  step as ⟨s7, h7⟩
  refine sent_error (z := fun g => D.first x 0 (.line (.ub g))) (by simp [Stride]) hng.ub (h7 ▸ o4.e3) (by decide)
    (fun k => by simp only [nth, k.2, dif_pos, v3]; exact cong_sent (by simp only [mapOf, Pi.neg_apply, Pi.zero_apply]; ring)) fun b3 hb3 =>
    spec_bind (push_bytes _ _ g1 hb3 (by simp; omega)) fun d3 g1 => ?_
  step as ⟨s9, h9⟩
  refine sent_error (z := fun _ => D.first x 0 (.line .ca)) (.inl rfl) hng.ca (h9 ▸ o4.e4) (by decide)
    (fun k => by simp only [v3]; exact cong_sent (by simp only [mapOf, Pi.neg_apply, Pi.zero_apply]; ring)) fun b4 hb4 =>
    spec_bind (push_bytes _ _ g1 hb4 (by simp; omega)) fun d4 g1 => ?_
  step as ⟨s11, h11⟩
  refine sent_error (z := fun g => D.first x 0 (.line (.cb g))) (by simp [Stride]) hng.cb (h11 ▸ o4.e5) (by decide)
    (fun k => by simp only [nth, k.2, dif_pos, v3]; exact cong_sent (by simp only [mapOf, Pi.neg_apply, Pi.zero_apply]; ring)) fun b5 hb5 =>
    spec_bind (push_bytes _ _ g1 hb5 (by simp; omega)) fun d5 g1 => ?_
  refine spec_bind (sent_holds (z := fun g => D.first x 0 (.cm g)) (by simp [Stride]) hng.cm hcm (by decide)
    fun k => by simp only [nth, k.2, dif_pos, v1]; exact cong_sent (by simp only [mapOf, Pi.neg_apply, Pi.zero_apply]; ring)) fun b6 hb6 =>
    spec_bind (push_bytes _ _ g1 hb6 (by simp; omega)) fun d6 g1 => ?_
  unfold engine.relations.Values.Insts.CoreDefaultDefault.default moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
    engine.relations.Fields.empty
  simp only [moulin_mpc.alloc.vec.Vec.Insts.CoreDefaultDefault, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine spec_bind (Pₘ := fun _ => True) (spec_bind residues_empty fun _ _ => by simp [residues_clone]) fun _ _ =>
    spec_bind residues_empty fun _ _ => (spec_ok _).2 ⟨⟨⟨rfl, ⟨rfl, rfl, rfl⟩, o1, o2, o3, o4, he0, he1, hcm, xcu ▸ hiv, fun l k => ?_⟩,
      rfl, rfl, g2, hym, ymb⟩, by simp [g1, hb0, Engine.sent, lines, single], g3⟩
  rw [xcu]; exact interval_le ..
end Refine.MoulinUnaided.Engine
