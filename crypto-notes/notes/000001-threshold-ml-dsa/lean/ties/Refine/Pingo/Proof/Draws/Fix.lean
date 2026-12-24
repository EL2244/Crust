import Refine.Pingo.Proof.Steering.Sort
import Refine.Pingo.Proof.Draws.Points
/-! # The direction and its rounding -/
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
namespace Fx
open Rust.Scalar Wd Dr latent.direction ControlFlow
open Refine.Pingo.Fd (low lt64 c64 c128)

/-- A rejection loop whose last turn goes on with a call that may not end. -/
theorem kept_then {σ γ α δ : Type} (body : σ → Result (ControlFlow σ γ)) (w : ℕ) (keep : Bytes → Option α) (f : Flow) (g : α × ℕ → Option δ)
    (At : σ → ℕ → Prop) (post : γ → δ → Prop) (s : σ) (i : ℕ) (h0 : At s i)
    (hk : ∀ s j v, At s j → keep (read f j w) = some v → Runs (body s) (g (v, j + w)) fun r y => ∃ z, r = done z ∧ post z y)
    (hn : ∀ s j, At s j → keep (read f j w) = none → body s ⦃ r => ∃ s', r = cont s' ∧ At s' (j + w) ⦄) :
    Runs (loop body s) (firstKept w keep f i >>= g) post := by
  unfold Glaze.firstKept
  split
  · rename_i h
    have key : ∀ t j s v, At s j → keep (read f (j + w * t) w) = some v → (∀ u < t, ¬ (keep (read f (j + w * u) w)).isSome) →
        Runs (loop body s) (g (v, j + w * (t + 1))) post := by
      intro t
      induction t with
      | zero =>
        intro j s v a e _
        rw [Glaze.loop_turn, Nat.zero_add, Nat.mul_one, ← Option.map_id_apply (x := g _)]
        exact Runs.map (hk s j v a (by simpa using e)) fun r y _ ⟨z, e, p⟩ => by subst e; exact (spec_ok _).2 p
      | succ t ih =>
        intro j s v a e m
        obtain ⟨_, e', s', rfl, p⟩ := spec_imp_exists (hn s j a (by simpa using m 0 (by omega)))
        rw [Glaze.loop_turn, e', bind_tc_ok]
        have := ih (j + w) s' v p (by rw [← e]; congr 2; ring) fun u hu => by
          have := m (u + 1) (by omega)
          rwa [show j + w * (u + 1) = j + w + w * u by ring] at this
        rwa [show j + w + w * (t + 1) = j + w * (t + 1 + 1) by ring] at this
    exact key _ i s _ h0 (Option.some_get _).symm fun u hu => Nat.find_min h hu
  · rename_i h
    refine Glaze.loop_div body (fun s => ∃ t, At s (i + w * t)) ?_ s ⟨0, by simpa using h0⟩
    rintro s ⟨t, a⟩
    refine spec_mono (hn s _ a ?_) fun _ ⟨s', e, p⟩ => ⟨s', e, t + 1, by rwa [mul_add, mul_one, ← add_assoc]⟩
    by_contra c
    exact h ⟨t, Option.isSome_iff_ne_none.2 c⟩
/-- The words of the model for values v and points p. -/
def wordsOf (v : Fin 128 → ℤ) (p : Fin 129 → ℤ × ℤ) : Squares.Words :=
  ⟨Fin.cons 0 (Fin.snoc (α := fun _ => ℤ) (v ∘ Tuple.sort v) (2 ^ 192)), fun j => (p j).1, fun j => (p j).2, 0, 0, 0, 0, 0, 0, 0⟩
theorem words_s (v p) (j : Fin 128) : (wordsOf v p).s j.castSucc.succ = v (Tuple.sort v j) := by
  simp only [wordsOf, Fin.cons_succ, Fin.snoc_castSucc, Function.comp]
theorem top_iff (v : Fin 128 → ℤ) : 2 ^ 191 ≤ v (Tuple.sort v 127) ↔ ∃ j, 2 ^ 191 ≤ v j :=
  ⟨fun h => ⟨_, h⟩, fun ⟨j, h⟩ => h.trans (by
    have := Tuple.monotone_sort v (Fin.le_last ((Tuple.sort v).symm j))
    rwa [Function.comp, Equiv.apply_symm_apply] at this)⟩
theorem words_kept {v : Fin 128 → ℤ} {p} (v0 : ∀ j, 0 ≤ v j ∧ v j < 2 ^ 192) (big : ∃ j, 2 ^ 191 ≤ v j) (hp : ∀ j, InRing (p j)) :
    (wordsOf v p).Kept := by
  have last : (wordsOf v p).s 129 = 2 ^ 192 := by
    rw [show (129 : Fin 130) = (Fin.last 128).succ from rfl]; simp only [wordsOf, Fin.cons_succ, Fin.snoc_last]
  refine ⟨⟨Fin.monotone_iff_le_succ.2 fun j => ?_, rfl, last, ?_⟩, hp, by simp [wordsOf], by simp [wordsOf], by simp [wordsOf]⟩
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact ((v0 _).1 : 0 ≤ v (Tuple.sort v 0)).trans_eq (words_s v p 0).symm
    · rw [Fin.castSucc_succ, words_s]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · exact (v0 _).2.le.trans_eq last.symm
      · rw [Fin.succ_castSucc, words_s]; exact Tuple.monotone_sort v j.castSucc_lt_succ.le
  · have := (top_iff v).2 big
    rw [last, show (128 : Fin 130) = (127 : Fin 128).castSucc.succ from rfl, words_s]; omega
variable [Ext] {f : Flow} {i : ℕ} {d : glaze.draw.Draw}

/-- One turn up to its verdict. -/
theorem turn_spec (hs : Sorts) (h : Gives d f i) (s : Ss) : ∃ d', ∃ s' : Ss, Gives d' f (i + 3072) ∧
    (∀ j : Fin 128, (low (s'.val.val[j.val]!).val 3 : ℤ) = longs (read f i 3072) (Tuple.sort (longs (read f i 3072)) j)) ∧
    draw_loop0.body d s = if ∃ j, 2 ^ 191 ≤ longs (read f i 3072) j then do
      let n ← PAIRS
      let (d2, p) ← draw_loop0_loop1 ⟨0#usize, n⟩ d' ⟨Array.repeat 129#usize (Array.repeat 2#usize 0#i128)⟩
      let v ← of_coins s'.val p.val
      ok (done (v, d2)) else ok (cont (d', s')) := by
  obtain ⟨n, en, vn⟩ := spec_imp_exists pairs_spec
  obtain ⟨m, em, vm, -⟩ := spec_imp_exists (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
  obtain ⟨k, ek, vk, -⟩ := spec_imp_exists (Usize.sub_spec (x := n) (y := 2#usize) (by scalar_tac))
  obtain ⟨⟨d', s1⟩, e1, g1, g2⟩ := spec_imp_exists (longs_loop h s m (by scalar_tac))
  obtain ⟨a, ea, p1, p2⟩ := spec_imp_exists (hs s1.val)
  have lw (x : Long) : Nat.ofDigits (2 ^ 64) (nats x.val) = low x.val 3 := by rw [Fd.digits_eq]; simp
  simp only [lw] at p1 p2
  have e := sorted_eq (longs (read f i 3072)) _ _ (List.ext_getElem (by simp only [List.length_map, List.length_ofFn]; simp) fun j h1 h2 => by
    have hj : j < 128 := by simpa only [List.length_ofFn] using h2
    rw [List.getElem_map, List.getElem_map, bang, g2 j hj, List.getElem_ofFn, longs, read_cut _ _ _ _ _ (by omega)]) p1 p2
  have va (j : Fin 128) : (low (a.val[j.val]!).val 3 : ℤ) = longs (read f i 3072) (Tuple.sort (longs (read f i 3072)) j) := by
    have := congrArg (·[j.val]?) e
    simp only [List.getElem?_map, List.getElem?_ofFn, j.2, _root_.dite_true, List.getElem?_eq_getElem (show j.val < a.val.length by simp), Option.map_some,
      Option.some.injEq] at this
    rw [← bang _ _ (by simp)]; exact this
  obtain ⟨x, ex, vx⟩ := spec_imp_exists (Array.index_usize_spec a k (by scalar_tac))
  obtain ⟨y, ey, vy⟩ := spec_imp_exists (Array.index_usize_spec x 2#usize (by scalar_tac))
  obtain ⟨z, ez, vz, -⟩ := spec_imp_exists (U64.ShiftRight_IScalar_spec y 63#i32 (by decide) (by decide))
  have c : z = 1#u64 ↔ ∃ j, 2 ^ 191 ≤ longs (read f i 3072) j := by
    have := lt64 y; have := lt64 (x.val[0]!); have := lt64 (x.val[1]!)
    rw [← top_iff, ← va 127, show a.val[(127 : Fin 128).val]! = x by rw [vx, bang]; congr 1; scalar_tac, low_three, ← bang _ 2 (by simp),
      UScalar.eq_equiv, vz, Nat.shiftRight_eq_div_pow]
    erw [← vy]
    show y.val / 2 ^ 63 = 1 ↔ _
    omega
  refine ⟨d', ⟨a⟩, g1, va, ?_⟩
  simp only [draw_loop0.body, en, em, ek, e1, ea, ex, ey, ez, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.new, ct.open, decide_eq_true_iff, c,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
theorem direction_runs (hs : Sorts) (hw : Words64) (h : Gives d f i) : Runs (latent.direction.draw d) (directionAt f i) fun r y =>
    IntsAre r.1.val y.1 ∧ Gives r.2 f y.2 ∧ ∃ w : Squares.Words, w.Kept ∧ y.1 = w.hat := by
  obtain ⟨n, en, hn⟩ := spec_imp_exists pairs_spec
  unfold latent.direction.draw draw_loop0 directionAt
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  rw [show draws (firstKept 28 keepPoint f) 129 = draws (firstKept 28 keepPoint f) n.val by rw [hn]]
  refine kept_then _ _ _ f _ (fun (s : _ × Ss) j => Gives s.1 f j) _ _ i h ?_ ?_
  · rintro ⟨d, s⟩ j v h e
    obtain ⟨d', s', g, va, eb⟩ := turn_spec (d := d) (f := f) (i := j) hs h s
    have c : ∃ t, 2 ^ 191 ≤ longs (read f j 3072) t := by_contra fun c => by rw [if_neg c] at e; exact Option.some_ne_none _ e.symm
    rw [if_pos c] at e eb
    rw [← Option.some.inj e]
    dsimp only
    rw [eb, en, bind_tc_ok]
    refine Runs.bind (points_runs g _ n hn) ?_
    rintro ⟨d2, p⟩ ⟨l, k⟩ - ⟨g2, hp⟩
    have kept := words_kept (v := longs (read f j 3072)) (p := fun j => l[j.val]!) (fun t => ⟨Int.natCast_nonneg _, by
      have := number_lt (((read f j 3072).drop (24 * t)).take 24)
      have : 256 ^ (((read f j 3072).drop (24 * t)).take 24).length ≤ 256 ^ 24 := Nat.pow_le_pow_right (by norm_num) (List.length_take_le ..)
      unfold longs; omega⟩) c fun t => (hp t t.2).2
    refine Runs.some ?_
    step with of_coins_spec (s := s'.val) (p := p.val) ⟨kept, fun t => (va t).trans (words_s ..).symm,
      fun t => Prod.ext_iff.1 (hp t t.2).1⟩ hw as ⟨u, hu⟩
    exact ⟨_, rfl, hu, g2, _, kept, rfl⟩
  · rintro ⟨d, s⟩ j h e
    obtain ⟨d', s', g, -, eb⟩ := turn_spec (d := d) (f := f) (i := j) hs h s
    rw [if_neg fun c => by rw [if_pos c] at e; exact Option.some_ne_none _ e] at eb
    dsimp only
    rw [eb]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
omit [pingo.Ext] in
theorem word_spec (h : Gives d f i) : latent.word d ⦃ x d' => x.val = number (read f i 4) ∧ x.val < 2 ^ 32 ∧ Gives d' f (i + 4) ⦄ := by
  unfold latent.word
  step as ⟨s, back, hs, hb⟩
  step with Glaze.fill_spec d s h as ⟨d', y, y1, y2, y3⟩
  have ls : s.length = 4 := by simp [Slice.length, hs]
  rw [ls] at y1 y2 y3
  simp only [lift, bind_tc_ok]
  have := (core.num.U32.from_le_bytes (back y)).hBounds
  refine (spec_ok _).2 ⟨?_, by simpa using this, y3⟩
  rw [← y2, ← back_val (Array.repeat 4#usize 0#u8) y y1, ← hb, ← u32_from_le]; simp
omit [pingo.Ext] in
theorem round_spec (x : I128) (c : U64) (hx : |x.val| ≤ 2 ^ 80) (hc : c.val < 2 ^ 32) :
    latent.round x c ⦃ r => r.val = (x.val / 2 ^ 35 + c.val) / 2 ^ 32 ⦄ := by
  obtain ⟨x0, x1⟩ := abs_le.1 hx
  have : glaze.latent.BITS.val = 80 := by simp [glaze.latent.BITS, glaze.normal.NORMAL_FRAC]
  have : params.DIRECTION_BITS.val = 13 := by simp [params.DIRECTION_BITS]
  unfold latent.round
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨y, hy⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  rw [show b.val = 35 by omega, shr_eq] at hy
  rw [hr, shr_eq, core.num.I64.wrapping_add_val_eq, s64, IScalar.cast_val_eq, hy,
    bmod_of (k := 63) (a := c.val) (z := c.val) rfl (by omega) (by omega),
    show Int.bmod (x.val / 2 ^ 35) (2 ^ min IScalarTy.I64.numBits IScalarTy.I128.numBits) = x.val / 2 ^ 35 from
      bmod_of (k := 63) rfl (by omega) (by omega), bmod_of (k := 63) rfl (by omega) (by omega)]
end Fx

open Fx Rust.Scalar in
theorem fixes : Fixes := by
  intro _ hw d f i h
  have hs := sorts
  have dim : params.DIM.val = 257 := by simp [params.DIM]
  unfold latent.fix fixAt
  refine Runs.map (direction_runs hs hw h) ?_
  rintro ⟨v, d1⟩ ⟨hat, j⟩ - ⟨hv, g, w, kept, rfl⟩
  obtain ⟨n1, n2⟩ := Squares.Words.hat_mem kept
  let c (t : Fin 257) : Fin (2 ^ 32) := .ofNat _ (number (read f (j + 4 * t) 4))
  have lv : v.val.length = 257 := by have := congrArg List.length hv; rwa [ints, List.length_map, List.length_ofFn] at this
  have gv (t : Fin 257) : (v.val[t.val]'(by have := t.2; omega)).val = w.hat t := by
    have := congrArg (·[t.val]?) hv
    simpa only [ints, List.getElem?_map, List.getElem?_ofFn, t.2, _root_.dite_true, List.getElem?_eq_getElem (show t.val < v.val.length by have := t.2; omega),
      Option.map_some, Option.some.injEq] using this
  have l : latent.fix_loop ⟨0#usize, params.DIM⟩ d1 v (Array.repeat 257#usize 0#i64) ⦃ d2 a =>
      Gives d2 f (j + 1028) ∧ ∀ t : Fin 257, (a.val[t.val]!).val = Squares.rounded w.hat c t ⦄ := by
    unfold latent.fix_loop
    refine index_loop _ (fun k (s : _ × Std.Array I64 257#usize) => Gives s.1 f (j + 4 * k) ∧
      ∀ t : Fin 257, t.val < k → (s.2.val[t.val]!).val = Squares.rounded w.hat c t) _ _ _ _ (by simp) ⟨g, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
    · rintro k it it' ⟨d, a⟩ hk e ⟨h, ha⟩
      rw [dim] at hk
      simp only [latent.fix_loop.body, e, bind_tc_ok]
      step as ⟨x, ex⟩
      have vx : x.val = w.hat ⟨k.val, hk⟩ := ex ▸ gv ⟨k.val, hk⟩
      step with Fx.word_spec h as ⟨u, d', eu, bu, h'⟩
      step with round_spec x u (vx ▸ n2 _) bu as ⟨r, er⟩
      step as ⟨a', ea⟩
      refine ⟨_, rfl, h', fun t ht => ?_⟩
      dsimp only
      rw [ea, Array.set_val_eq, get_set _ _ _ _ (by simpa using hk)]
      split_ifs with e
      · obtain rfl : t = ⟨k.val, hk⟩ := Fin.ext e
        rw [er, vx, Squares.rounded, Fin.val_ofNat, ← eu, Nat.mod_eq_of_lt bu]
      · exact ha t (by omega)
    · rintro it it' ⟨d, a⟩ e ⟨h, ha⟩
      simp only [latent.fix_loop.body, e, bind_tc_ok]
      rw [dim] at h ha
      exact (spec_ok _).2 ⟨_, rfl, h, fun t => ha t t.2⟩
  dsimp only
  step with l as ⟨d2, a, g2, ha⟩
  step with Fx.word_spec g2 as ⟨u, d3, eu, bu, g3⟩
  refine ⟨⟨hv, ?_, eu⟩, g3, ?_, fun t => ?_, eu ▸ bu⟩
  · refine List.ext_getElem (by rw [ints, List.length_map, List.length_ofFn]; simp) fun t h1 h2 => ?_
    rw [List.getElem_ofFn]
    refine .trans ?_ (ha _)
    rw [← bang _ _ (by simpa [ints] using h1)]; simp [ints]
  · have := pow_le_pow_left₀ (norm_nonneg _) (sub_le_iff_le_add'.1 (abs_le.1 n1).2) 2
    rw [Squares.norm_real_sq] at this
    exact_mod_cast this
  · have := (c t).2
    have := abs_le.1 (n2 t)
    rw [Squares.rounded, abs_le]
    show _ ≤ (w.hat t / _ + (c t).val) / _ ∧ (w.hat t / _ + (c t).val) / _ ≤ _
    omega

end Refine.Pingo
