import Refine.Pingo.Proof.Fold.Down
import Refine.Glaze.Proof.Rotation.Loops
/-! # The checker's point -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Folding
open Common.Threshold.Witness

section
variable (h : Dig) (v μ : ℕ → F × F) (z : F)
/-- The digests, the coins and the values Z from level to level. -/
def digests : ℕ → Dig
  | 0 => h
  | l + 1 => (lvl l (digests l) (v l)).1
def coinAt (l : ℕ) : F := (lvl l (digests h v l) (v l)).2
def zAt (s : ℕ → F) : ℕ → F
  | 0 => z
  | l + 1 => (s l - 1) * (s l - 2) * ((v l).1 + (μ l).1) / 2 - s l * (s l - 2) * (zAt s l - ((v l).1 + (μ l).1)) +
      s l * (s l - 1) * ((v l).2 + (μ l).2) / 2
/-- The weights of the places after k levels from the last one. -/
def weightAt (s : ℕ → F) : ℕ → ℕ → F
  | 0, _ => 1
  | k + 1, i => if i < 2 ^ k then weightAt s k i - weightAt s k i * s (8 - k) else weightAt s k (i - 2 ^ k) * s (8 - k)

theorem fixed_levels : ∀ r l : ℕ, Common.fixed (folds 0) (Folding.levels (S := shape 0) r l (digests h v l) fun i => v (l + i)) =
    PMF.pure (fun i : Fin (r + 1) => digests h v (l + i), fun i : Fin r => coinAt h v (l + i))
  | 0, l => by
    refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => i.elim0))
    simp
  | r + 1, l => by
    have t : Fin.tail (fun i : Fin (r + 1) => v (l + i)) = fun i : Fin r => v (l + 1 + i) :=
      funext fun i => by simp only [Fin.tail, Fin.val_succ]; congr 1; omega
    have ih := fixed_levels r (l + 1)
    rw [← t] at ih
    refine (fixed_bind (folds 0) (Folding.levels (S := shape 0) r (l + 1) (digests h v (l + 1)) (Fin.tail fun i : Fin (r + 1) => v (l + i)))
      fun u => pure ((Fin.cons (digests h v l) u.1 : Fin (r + 2) → Dig), (Fin.cons (coinAt h v l) u.2 : Fin (r + 1) → F))).trans ?_
    rw [ih, PMF.pure_bind]
    refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · refine Fin.cases rfl (fun i => ?_) i
      simp only [Fin.cons_succ, Fin.val_succ]; congr 1; omega
    · refine Fin.cases rfl (fun i => ?_) i
      simp only [Fin.cons_succ, Fin.val_succ]; congr 1; omega

theorem point_eq (s : ℕ → F) (x γ : F) : ∀ (n l : ℕ) (X Y : ℕ → F), l + n = 9 →
    point n (fun i => v (l + i)) (fun i => s (l + i)) x γ (fun i => μ (l + i)) ⟨X, Y, zAt v μ z s l⟩ =
      γ * (∑ i ∈ Finset.range (2 ^ n), weightAt s n i * X i - x) + x * ∑ i ∈ Finset.range (2 ^ n), weightAt s n i * Y i - zAt v μ z s 9
  | 0, l, X, Y, e => by obtain rfl : l = 9 := e; simp [point, close, weightAt]
  | n + 1, l, X, Y, e => by
    have t : ∀ {α : Type} (u : ℕ → α), Fin.tail (fun i : Fin (n + 1) => u (l + i)) = fun i : Fin n => u (l + 1 + i) :=
      fun u => funext fun i => by simp only [Fin.tail, Fin.val_succ]; congr 1; omega
    have split : ∀ W : ℕ → F, ∑ i ∈ Finset.range (2 ^ n), weightAt s n i * halve (2 ^ n) (s l) W i =
        ∑ i ∈ Finset.range (2 ^ (n + 1)), weightAt s (n + 1) i * W i := by
      intro W
      rw [pow_succ, Nat.mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [weightAt, weightAt, if_pos (Finset.mem_range.1 hi), if_neg (by omega), Nat.add_sub_cancel_left, show 8 - n = l by omega, halve]
      ring
    rw [point, t, t, t, ← split, ← split, ← point_eq s x γ n (l + 1) _ _ (by omega)]
    rfl
end

theorem half_is {a} (h : Is a ((2 ^ 254 - 9 : ℕ) : F)) : Is a 2⁻¹ := by
  refine h.congr (eq_inv_of_mul_eq_one_left ?_)
  have : ((2 ^ 254 - 9 : ℕ) : F) * 2 = ((prime + 1 : ℕ) : F) := by
    rw [show prime + 1 = (2 ^ 254 - 9) * 2 by norm_num [prime], Nat.cast_mul]; rfl
  rw [this, Nat.cast_add, ZMod.natCast_self]; simp

theorem coins_spec (hx : Laws) (h : Digest) (sent : Std.Array Fe 19#usize) (fold : Slice Fe) {v μ : ℕ → F} {half zz z}
    (hv : Upto sent.val 19 v) (hμ : Upto fold.val 19 μ) (hh : Is half 2⁻¹) (hz : Is zz z) (c0) :
    let V l := (v (2 * l), v (2 * l + 1))
    relation.check_loop0 ⟨0#usize, relation.LEVELS⟩ h sent fold half c0 zz ⦃ h' c z' => dig h' = digests (dig h) V 9 ∧
      Upto c.val 9 (coinAt (dig h) V) ∧ Is z' (zAt V (fun l => (μ (2 * l), μ (2 * l + 1))) z (coinAt (dig h) V) 9) ⦄ := by
  intro V
  unfold relation.check_loop0
  have nine : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  refine index_loop _ (fun k (s : Digest × _ × _) => dig s.1 = digests (dig h) V k ∧ Upto s.2.1.val k (coinAt (dig h) V) ∧
    Is s.2.2 (zAt V (fun l => (μ (2 * l), μ (2 * l + 1))) z (coinAt (dig h) V) k)) _ _ _ _ (by simp) ⟨rfl, ⟨by simp, by simp⟩, hz⟩ ?_ ?_
  · rintro i it it' ⟨g, c, y⟩ hi e ⟨hg, hc, hy⟩
    dsimp only at hg hc hy
    rw [nine] at hi
    simp only [relation.check_loop0.body, e, bind_tc_ok]
    step as ⟨k, ek⟩
    step with hv.array k (by omega) as ⟨f, hf⟩
    step as ⟨k1, e1⟩
    step as ⟨k2, e2⟩
    step with hv.array k2 (by omega) as ⟨f1, hf1⟩
    step with level_spec hx i (by omega) g hf hf1 as ⟨t, g1, ht, hg1⟩
    rw [ek, e2, e1, hg] at ht hg1
    step as ⟨k3, e3⟩
    step with hv.array k3 (by omega) as ⟨f2, hf2⟩
    step as ⟨k4, e4⟩
    step with hμ.slice k4 (by omega) as ⟨f3, hf3⟩
    step with add_is hf2 hf3 as ⟨a0, h0⟩
    step as ⟨k5, e5⟩
    step as ⟨k6, e6⟩
    step with hv.array k6 (by omega) as ⟨f4, hf4⟩
    step as ⟨k7, e7⟩
    step as ⟨k8, e8⟩
    step with hμ.slice k8 (by omega) as ⟨f5, hf5⟩
    step with add_is hf4 hf5 as ⟨a2, h2⟩
    step with sub_is ht one_is as ⟨t1, ht1⟩
    step as ⟨f6, hf6⟩
    step with sub_is ht hf6 as ⟨t2, ht2⟩
    step with mul_is ht1 ht2 as ⟨f7, hf7⟩
    step with mul_is hf7 hh as ⟨f8, hf8⟩
    step with mul_is hf8 h0 as ⟨f9, hf9⟩
    step with mul_is ht ht2 as ⟨f10, hf10⟩
    step with sub_is hy h0 as ⟨f11, hf11⟩
    step with mul_is hf10 hf11 as ⟨f12, hf12⟩
    step with sub_is hf9 hf12 as ⟨f13, hf13⟩
    step with mul_is ht ht1 as ⟨f14, hf14⟩
    step with mul_is hf14 hh as ⟨f15, hf15⟩
    step with mul_is hf15 h2 as ⟨f16, hf16⟩
    step with add_is hf13 hf16 as ⟨z1, hz1⟩
    step as ⟨c1, hc1⟩
    refine ⟨_, rfl, hg1, ⟨by simp; omega, fun j hj => ?_⟩, hz1.congr ?_⟩
    · by_cases e : j = i.val
      · subst e; rw [hc1, getElem!_pos _ _ (by simp; omega)]; simpa [coinAt, V] using ht
      · have := (hc.set i.val ht).2 j (by omega)
        rwa [Function.update_of_ne e, ← Array.set_val_eq, ← hc1] at this
    · rw [e3, e4, e6, e5, e8, e7, zAt]
      simp only [coinAt, V]
      push_cast
      ring
  · rintro it it' ⟨g, c, y⟩ e ⟨hg, hc, hy⟩
    simp only [relation.check_loop0.body, e, bind_tc_ok]
    rw [nine] at hg hc hy
    exact (spec_ok _).2 ⟨_, rfl, hg, hc, hy⟩

theorem weights_spec {c : Std.Array Fe 9#usize} {s} (hc : Upto c.val 9 s) {w : alloc.vec.Vec Fe} (hw : Upto w.val 512 fun _ => 1) :
    relation.check_loop1 ⟨⟨0#usize, relation.LEVELS⟩⟩ c w ⦃ r => Upto r.val 512 (weightAt s 9) ⦄ := by
  unfold relation.check_loop1
  have nine : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  refine Glaze.Rotation.down_loop _ (fun k (x : alloc.vec.Vec Fe) => Upto x.val 512 fun j => if j < 2 ^ (9 - k) then weightAt s (9 - k) j else 1) _ _ _
    (by rw [nine]; exact hw.congr le_rfl fun _ _ => by simp [weightAt]) ?_ ?_
  · intro l it it' x hl e h2
    rw [nine] at hl
    simp only [relation.check_loop1.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step with WIDTH_spec as ⟨w2, hw2⟩
    step with half_width j w2 hl hj hw2 as ⟨m, hm⟩
    rw [show 9 - (l.val + 1) = 8 - l.val by omega, ← hm] at h2
    have m2 : 2 * m.val ≤ 512 := by
      rw [hm, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (show 8 - l.val + 1 ≤ 9 by omega)
    obtain ⟨k, hk⟩ : ∃ k, k = 8 - l.val := ⟨_, rfl⟩
    rw [← hk] at hm h2
    have := @usize_big
    let G (n j : ℕ) := if j < n ∨ (m.val ≤ j ∧ j < m.val + n) then weightAt s (k + 1) j else if j < m.val then weightAt s k j else 1
    unfold relation.check_loop1_loop0
    refine spec_bind (Pₘ := fun y => Upto y.val 512 (G m.val)) ?_ ?_
    · refine index_loop _ (fun n (y : alloc.vec.Vec Fe) => Upto y.val 512 (G n)) _ _ _ _ (by simp)
        (h2.congr le_rfl fun j _ => by simp [G]) ?_ ?_
      · intro i jt jt' y hi e g
        have lo : G i.val i.val = weightAt s k i.val := by simp only [G]; rw [if_neg (by omega), if_pos hi]
        simp only [relation.check_loop1_loop0.body, e, bind_tc_ok]
        step with g.read i (by omega) as ⟨f, hf⟩
        step with hc.array l hl as ⟨f1, hf1⟩
        step with mul_is (hf.congr lo) hf1 as ⟨f2, hf2⟩
        step as ⟨i1, e1⟩
        step with g.write i1 (by omega) as ⟨_, back, hb⟩
        have g4 := (hb _ _ hf2).2
        step with g4.read i (by omega) as ⟨f3, hf3⟩
        step as ⟨i2, e2⟩
        step with g4.read i2 (by omega) as ⟨f4, hf4⟩
        rw [Function.update_of_ne (by omega)] at hf3
        replace hf3 := hf3.congr lo
        rw [e2, ← e1, Function.update_self] at hf4
        step with sub_is hf3 hf4 as ⟨f5, hf5⟩
        step with g4.write i (by omega) as ⟨_, back1, hb1⟩
        refine ⟨_, rfl, (hb1 _ _ hf5).2.congr le_rfl fun j _ => ?_⟩
        have el : 8 - k = l.val := by omega
        by_cases c : j = i.val
        · subst c; simp only [Function.update_self, G]; rw [if_pos (by omega), weightAt, if_pos (by omega), el]
        rw [Function.update_of_ne c]
        by_cases c' : j = i1.val
        · subst c'; simp only [Function.update_self, G]
          rw [if_pos (by omega), weightAt, if_neg (by omega), el, ← hm, e1, Nat.add_sub_cancel_left]
        rw [Function.update_of_ne c']
        exact if_congr (by omega) rfl rfl
      · intro jt jt' y e g
        simp only [relation.check_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, g⟩
    · intro y g
      refine (spec_ok _).2 ⟨_, rfl, g.congr le_rfl fun j _ => ?_⟩
      rw [show 9 - l.val = k + 1 by omega, pow_succ', ← hm]
      simp only [G]
      by_cases c : j < 2 * m.val
      · rw [if_pos (by omega), if_pos c]
      · rw [if_neg (by omega), if_neg c, if_neg (by omega)]
  · intro it it' x e h2
    simp only [relation.check_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2.congr le_rfl fun j hj => if_pos hj⟩

theorem dots_spec {x y w : alloc.vec.Vec Fe} {X Y W} (hx : Upto x.val 437 X) (hy : Upto y.val 437 Y) (hw : Upto w.val 512 W) :
    relation.check_loop2 ⟨0#usize, relation.PLACES⟩ x y w Fe.ZERO Fe.ZERO ⦃ a b =>
      Is a (∑ i ∈ Finset.range 437, W i * X i) ∧ Is b (∑ i ∈ Finset.range 437, W i * Y i) ⦄ := by
  unfold relation.check_loop2
  have n : relation.PLACES.val = 437 := by simp [relation.PLACES]
  refine index_loop _ (fun k (s : _ × _) => Is s.1 (∑ i ∈ Finset.range k, W i * X i) ∧ Is s.2 (∑ i ∈ Finset.range k, W i * Y i))
    _ _ _ _ (by simp) ⟨zero_is, zero_is⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨ha, hb⟩
    rw [n] at hi
    simp only [relation.check_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with hw.read i (by omega) as ⟨f, hf⟩
    step with hx.read i hi as ⟨f1, hf1⟩
    step with mul_is hf hf1 as ⟨f2, hf2⟩
    step with add_is ha hf2 as ⟨a1, ha1⟩
    step with hw.read i (by omega) as ⟨f3, hf3⟩
    step with hy.read i hi as ⟨f4, hf4⟩
    step with mul_is hf3 hf4 as ⟨f5, hf5⟩
    step with add_is hb hf5 as ⟨b1, hb1⟩
    exact ⟨_, rfl, ha1.congr (Finset.sum_range_succ _ _).symm, hb1.congr (Finset.sum_range_succ _ _).symm⟩
  · rintro it it' ⟨a, b⟩ e h
    simp only [relation.check_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ h⟩

theorem check_spec (hx : Laws) {c t} (hc : IsClaim c t) (h : Digest) (sent : Std.Array Fe 19#usize) (fold : Slice Fe) {v μ}
    (hv : Holds sent.val v) (hμ : Holds fold.val μ) (hl : μ.length = 19) :
    let V l := (v[2 * l]!, v[2 * l + 1]!)
    relation.check c h sent fold ⦃ r => Is r (point 9 (pairs v) (fun i => coinAt (dig h) V i) v[18]!
      (folds 0 (.last (digests (dig h) V 9) v[18]!)) (pairs μ) t) ⦄ := by
  intro V
  obtain ⟨x, y, cx, cy, lx, ly, ex, ey, cz⟩ := hc
  have nine : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  have uv := hv.upto
  have um := hμ.upto
  rw [← hv.length, sent.property] at uv
  rw [hl] at um
  unfold relation.check
  have m64 := Fd.max64
  step with U64.sub_spec (x := core.num.U64.MAX) (y := 8#u64) (by rw [m64]; simp) as ⟨i, hi⟩
  step with U64.ShiftRight_IScalar_spec as ⟨i1, hi1, _⟩
  step as ⟨half, hh⟩
  have hh : Is half 2⁻¹ := half_is (hh.congr (by
    rw [Fd.whole_eq, Fd.low_four]; simp [hi, hi1, m64, Fd.rmax]))
  step with coins_spec hx h sent fold uv um hh cz as ⟨h1, cs, z, g1, g2, g3⟩
  step with WIDTH_spec as ⟨w, hw⟩
  step with alloc.vec.from_elem_spec Fe.Insts.CoreCloneClone Fe.ONE w rfl as ⟨ws, hws, _⟩
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  step with weights_spec g2 (w := ws) (by rw [hws, hw]; exact upto_replicate one_is 512) as ⟨ws1, g4⟩
  step with dots_spec (lx ▸ cx.upto) (ly ▸ cy.upto) g4 as ⟨a, b, ha, hb⟩
  step as ⟨k, hk⟩
  step with uv.array k (by simp; omega) as ⟨s, hs⟩
  rw [hk, nine] at hs
  step as ⟨n1, hn1⟩
  have v9 : (UScalar.cast .U8 relation.LEVELS).val = 9 := by rw [UScalar.cast_val_eq, nine]; rfl
  step
  simp only [lift, bind_tc_ok]
  step with encode_is hs as ⟨p, hp⟩
  step with hx.xof _ _ label_named as ⟨st, hst⟩
  · simp
  have e : parts (Array.make 3#usize [(Array.make 1#usize [Std.U8.wrapping_add (UScalar.cast .U8 relation.LEVELS) 1#u8]).to_slice,
      h1.to_slice, p.to_slice]).to_slice.val = [[10], List.ofFn (dig h1), putF v[18]!] := by
    have : byte (Std.U8.wrapping_add (UScalar.cast .U8 relation.LEVELS) 1#u8) = 10 := Fin.ext (by simp [v9, U8.size, U8.numBits])
    rw [ofFn_dig]
    simp [parts, hp, this]
  rw [e, g1] at hst
  step as ⟨γ, _, hγ, _⟩
  step with sub_is ha hs as ⟨f, hf⟩
  step with mul_is hγ hf as ⟨f1, hf1⟩
  step with mul_is hs hb as ⟨f2, hf2⟩
  step with add_is hf1 hf2 as ⟨f3, hf3⟩
  refine spec_mono (sub_is hf3 g3) fun r hr => hr.congr ?_
  have cut : ∀ (u : List F) (U : ℕ → F) (W : ℕ → F), u.length = 437 → (∀ i, U i = u.getD i 0) →
      ∑ i ∈ Finset.range 437, W i * u[i]! = ∑ i ∈ Finset.range (2 ^ 9), W i * U i := by
    intro u U W lu eu
    rw [show 2 ^ 9 = 437 + 75 by norm_num, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range 75) fun i _ => by
      rw [eu, List.getD_eq_default _ _ (by omega), mul_zero], add_zero]
    exact Finset.sum_congr rfl fun i hi => by
      rw [eu, List.getD_eq_getElem _ _ (by simpa [lu] using hi), getElem!_pos u i (by simpa [lu] using hi)]
  have := point_eq V (fun l => (μ[2 * l]!, μ[2 * l + 1]!)) t.Z (coinAt (dig h) V) v[18]!
    (folds 0 (.last (digests (dig h) V 9) v[18]!)) 9 0 t.X t.Y rfl
  simp only [Nat.zero_add] at this
  rw [cut x t.X _ lx ex, cut y t.Y _ ly ey]
  exact this.symm

end Refine.Pingo
