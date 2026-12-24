import Refine.Pingo.Proof.Draws.Latent.Chance
import Refine.Pingo.Proof.Draws.Pins
import Refine.GlazeProof.Proof.Runs
/-! # The radius and the latent -/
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
namespace La
open Finset Glaze.Fx Rust.Scalar
open Refine.Pingo.Dr (wv)

theorem read_split (f : Flow) (j : ℕ) : (read f j 31).take 16 = read f j 16 ∧ (read f j 31).drop 16 = read f (j + 16) 15 := by
  have l : (read f j 16).length = 16 := by simp [Mldsa.read]
  have e : read f j (16 + 15) = read f j 16 ++ read f (j + 16) 15 := by
    simp only [Mldsa.read, List.ofFn_add, Fin.val_castLE, Fin.val_natAdd, add_assoc]
  rw [show 31 = 16 + 15 from rfl, e]
  exact ⟨List.take_left' l, List.drop_left' l⟩

theorem radius_runs {l : ℕ} (hl : l < 16) (low width scale : U128) (h1 : (low.val : ℤ) = lo l) (h2 : (width.val : ℤ) = lo (l + 1) - 1 - lo l)
    (h3 : (scale.val : ℤ) = sc l) {d f i} (h : Gives d f i) : Runs (latent.draw_loop0 d low width scale) (radiusBy l f i) fun r y =>
      (r.2.val : ℤ) = y.1 ∧ Gives r.1 f y.2 ∧ lo l ≤ y.1 ∧ y.1 ≤ lo (l + 1) - 1 := by
  obtain ⟨t1, t2, t3, -⟩ := tables l hl
  unfold latent.draw_loop0 radiusBy
  refine Runs.firstKept _ _ _ f (fun s j => Gives s f j) _ d i h fun s j hs => ?_
  unfold latent.draw_loop0.body
  step with number_of_spec s hs 16#usize (by decide) as ⟨w, s1, hw, g1⟩
  step as ⟨hi, lw, e⟩
  simp only [lift, bind_tc_ok]
  step with number_of_spec s1 g1 15#usize (by decide) as ⟨c, s2, hc, g2⟩
  have q : hi.val = width.val * w.val / 2 ^ 128 := by
    rw [← e, add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (lt128 lw), zero_add]
  have qle : hi.val ≤ width.val := q ▸ Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (lt128 w).le)
  have vr : (core.num.U128.wrapping_add low hi).val = low.val + hi.val := by
    rw [core.num.U128.wrapping_add_val_eq, size128]; exact Nat.mod_eq_of_lt (by omega)
  have pr : proposedBy (lo l) (lo (l + 1) - 1) (number ((read f j 31).take 16)) = (core.num.U128.wrapping_add low hi).val := by
    rw [vr, (read_split f j).1, proposedBy, ← h2, ← h1, q, hw]; push_cast; rfl
  generalize core.num.U128.wrapping_add low hi = rho at vr pr ⊢
  have r0 : lo l ≤ rho.val := by omega
  have r1 : (rho.val : ℤ) ≤ lo (l + 1) - 1 := by omega
  step with chance_spec rho scale hl r0 r1 h3 as ⟨t, ht, tl⟩
  step as ⟨b, hb⟩
  have cl : c.val < 2 ^ 120 := by
    rw [hc]; exact (number_lt _).trans_eq (by simp [Mldsa.read])
  have vb : b = 1#u128 ↔ c.val < t.val := by
    rw [UScalar.eq_equiv, hb, wsub, Nat.shiftRight_eq_div_pow, show (1#u128).val = 1 from rfl]
    clear * - cl tl
    omega
  simp only [ct.open, bind_tc_ok]
  rw [show (ints latent.STARTS.val)[l]! = lo l from rfl, show (ints latent.STARTS.val)[l + 1]! = lo (l + 1) from rfl,
    show (ints latent.SCALES.val)[l]! = sc l from rfl, pr, ← ht, (read_split f j).2]
  have hc : number (read f (j + 16) 15) = c.val := hc.symm
  rw [hc]
  by_cases k : c.val < t.val
  · rw [if_pos (by simpa using vb.2 k), if_pos (by exact_mod_cast k)]
    exact (spec_ok _).2 ⟨_, rfl, rfl, g2, r0, r1⟩
  · rw [if_neg (by simpa using fun e => k (vb.1 e)), if_neg (by exact_mod_cast k)]
    exact (spec_ok _).2 ⟨_, rfl, g2⟩

theorem scale_loop (rho : I128) (r0 : 0 ≤ rho.val) (r1 : rho.val ≤ 2 ^ 117) (g : alloc.vec.Vec I128) (y) (hg : Has g.val y) (b : ∀ i, |y i| ≤ 2 ^ 81) :
    latent.draw_loop1 ⟨0#usize, params.DIM⟩ rho g ⦃ r => Has r.val fun t => rho.val * y t / 2 ^ 112 ⦄ := by
  have D := DIM_val
  have R : latent.RHO_BITS.val = 112 := by simp [latent.RHO_BITS]
  unfold latent.draw_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec I128) => Has x.val fun t => if t.val < k then rho.val * y t / 2 ^ 112 else y t)
    _ _ _ _ (by simp) ⟨hg.1, fun t => hg.2 t⟩ ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < 257 := D ▸ hi
    have := hx.1
    simp only [latent.draw_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have va : a.val = y ⟨i.val, hi⟩ := by
      have := hx.2 ⟨i.val, hi⟩
      dsimp only at this
      rw [if_neg (lt_irrefl _)] at this
      rw [← this, ha, getElem!_pos _ _ (by omega)]
    step as ⟨w, hw⟩
    have m : |rho.val * a.val| ≤ 2 ^ 117 * 2 ^ 81 := by
      rw [abs_mul, abs_of_nonneg r0, va]; exact mul_le_mul r1 (b _) (abs_nonneg _) (by positivity)
    step with Dr.down_spec w latent.RHO_BITS (by omega) (by omega) (by
      rw [hw, R, abs_lt]; rw [abs_le] at m; generalize rho.val * a.val = p at m; clear * - m; omega) as ⟨q, hq⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, this], fun n => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, set_at _ _ _ _ (by omega)]
    dsimp only
    by_cases c : n.val = i.val
    · obtain rfl : n = ⟨i.val, hi⟩ := Fin.ext c
      rw [if_pos rfl, if_pos (Nat.lt_succ_self _), hq, hw, R, va]
    · rw [if_neg c, hx.2 n]
      exact if_congr (by omega) rfl rfl
  · intro it it' x e hx
    simp only [latent.draw_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.1, fun t => (hx.2 t).trans (if_pos (t.2.trans_eq D.symm))⟩
end La
open La Glaze.Fx Rust.Scalar

theorem latents : Latents := by
  intro _ d f i x w hat T hd hx hh hu hs hT
  have B := RANK_BITS_val
  unfold latent.draw latentAt
  simp only [lift, bind_tc_ok]
  refine Runs.step ?_
  step as ⟨a, ha⟩
  have va : a.val = 2 ^ 32 := by rw [ha, B]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  refine Runs.step ?_
  step as ⟨m, hm⟩
  have vr : (core.num.U64.wrapping_add x.u w.shift &&& m).val = (x.u.val + w.shift.val) % 2 ^ 32 := by
    rw [and_low (k := 32) (by omega), core.num.U64.wrapping_add_val_eq, size_eq]
    exact Nat.mod_mod_of_dvd _ (by decide)
  have rk : Scores.rank x.u.val w.shift.val = (core.num.U64.wrapping_add x.u w.shift &&& m).val := by rw [vr]; push_cast; rfl
  refine Runs.step ?_
  step with shell_spec _ (by rw [vr]; exact Nat.mod_lt _ (by positivity)) as ⟨l, hl, l16⟩
  rw [rk, ← hl]
  refine Runs.step (spec_mono (bounds_spec l l16) ?_)
  rintro ⟨low, width, scale⟩ ⟨h1, h2, h3⟩
  obtain ⟨t1, t2, t3, -, -, t6, t7⟩ := tables l.val l16
  rw [pinned.radius l16]
  refine Runs.map (radius_runs l16 low width scale h1 h2 h3 hd) ?_
  rintro ⟨d1, rho⟩ ⟨y, j⟩ - ⟨e, g, r0, r1⟩
  dsimp only at e g r0 r1 ⊢
  have y0 : 0 ≤ y := by omega
  have y1 : y ≤ 193 * 2 ^ 109 := by omega
  have vy : (UScalar.hcast .I128 rho).val = y := by rw [hcastI, e, bmod128 (by rw [abs_lt]; omega)]
  step with apply_spec hT (alloc.vec.Vec.deref x.direction) hat (Has.of (by simpa using hx)) hh as ⟨z, hz⟩
  have n : ∑ t, T.turned hat t ^ 2 ≤ (2 ^ 80 + 2588) ^ 2 := turned_eq T hat ▸ after_sq hT.2.1 hh _ (by rw [List.length_finRange])
  step with scale_loop _ (vy ▸ y0) (vy ▸ y1.trans (by norm_num)) z _ hz (entry_le (by positivity) (n.trans (by norm_num))) as ⟨g1, hg⟩
  rw [vy] at hg
  exact ⟨⟨rfl, vy, hg.are⟩, g, t6.trans (Int.ediv_le_ediv (by positivity) (by omega)),
    le_trans (Int.ediv_le_ediv (by positivity) (by omega)) t7, scaled_sq n y0 y1⟩

end Refine.Pingo
