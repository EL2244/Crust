import Refine.Pingo.Statement.Late
import Refine.Pingo.Proof.Draws.Latent
/-! # Radii, and the latent at one of them -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
namespace Late
open La Glaze.Fx Rust.Scalar

theorem radiusIn_eq {l : ℕ} (hl : l < 16) : radiusIn l = firstKept 31 fun b => let rad := proposedBy (lo l) (lo (l + 1) - 1) (number (b.take 16))
    if (number (b.drop 16) / 2 ^ dropped l : ℕ) < thresholdBy (sc l) rad then some rad else none := by
  obtain ⟨a, b, c⟩ := pinned l hl
  unfold radiusIn lo sc
  rw [b, a, c]; rfl

theorem one_runs (l : Usize) (hl : l.val < 16) (low width scale : U128) (h1 : (low.val : ℤ) = lo l.val) (h2 : (width.val : ℤ) = lo (l.val + 1) - 1 - lo l.val)
    (h3 : (scale.val : ℤ) = sc l.val) {d f i} (h : Gives d f i) : Runs (latent.late.radii_loop0_loop0 d l low scale width) (radiusIn l.val f i) fun r y =>
      (r.2.val : ℤ) = y.1 ∧ Gives r.1 f y.2 ∧ lo l.val ≤ y.1 ∧ y.1 ≤ lo (l.val + 1) - 1 := by
  obtain ⟨t1, t2, t3, -⟩ := tables l.val hl
  have dr : ∀ l < 16, (latent.late.DROPPED.val[l]!).val = dropped l ∧ dropped l ≤ 4 := by unfold latent.late.DROPPED dropped; decide
  rw [radiusIn_eq hl]
  unfold latent.late.radii_loop0_loop0
  refine Runs.firstKept _ _ _ f (fun s j => Gives s f j) _ d i h fun s j hs => ?_
  unfold latent.late.radii_loop0_loop0.body
  step with number_of_spec s hs 16#usize (by decide) as ⟨w, s1, hw, g1⟩
  step as ⟨hi, lw, e⟩
  simp only [lift, bind_tc_ok]
  step with number_of_spec s1 g1 15#usize (by decide) as ⟨c, s2, hc, g2⟩
  have q : hi.val = width.val * w.val / 2 ^ 128 := by
    rw [← e, add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (lt128 lw), zero_add]
  have qle : hi.val ≤ width.val := q ▸ Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (lt128 w).le)
  have vr : (core.num.U128.wrapping_add low hi).val = low.val + hi.val := by
    rw [core.num.U128.wrapping_add_val_eq, size128]; exact Nat.mod_eq_of_lt (by omega)
  have pr : proposedBy (lo l.val) (lo (l.val + 1) - 1) (number ((read f j 31).take 16)) = (core.num.U128.wrapping_add low hi).val := by
    rw [vr, (read_split f j).1, proposedBy, ← h2, ← h1, q, hw]; push_cast; rfl
  generalize core.num.U128.wrapping_add low hi = rho at vr pr ⊢
  have r0 : lo l.val ≤ rho.val := by omega
  have r1 : (rho.val : ℤ) ≤ lo (l.val + 1) - 1 := by omega
  step as ⟨n, hn⟩
  have vn : n.val = dropped l.val := by rw [hn, ← (dr _ hl).1, getElem!_pos]
  have := (dr _ hl).2
  step as ⟨k, hk⟩
  rw [vn, Nat.shiftRight_eq_div_pow] at hk
  step with chance_spec rho scale hl r0 r1 h3 as ⟨t, ht, tl⟩
  step as ⟨b, hb⟩
  have cl : k.val < 2 ^ 120 := by
    rw [hk, hc]; exact (Nat.div_le_self _ _).trans_lt ((number_lt _).trans_eq (by simp [Mldsa.read]))
  have vb : b = 1#u128 ↔ k.val < t.val := by
    rw [UScalar.eq_equiv, hb, wsub, Nat.shiftRight_eq_div_pow, show (1#u128).val = 1 from rfl]
    clear * - cl tl
    omega
  simp only [ct.open, bind_tc_ok]
  rw [pr, ← ht, (read_split f j).2, show number (read f (j + 16) 15) = c.val from hc.symm, ← hk]
  by_cases k : k.val < t.val
  · rw [if_pos (by simpa using vb.2 k), if_pos (by exact_mod_cast k)]
    exact (spec_ok _).2 ⟨_, rfl, rfl, g2, r0, r1⟩
  · rw [if_neg (by simpa using fun e => k (vb.1 e)), if_neg (by exact_mod_cast k)]
    exact (spec_ok _).2 ⟨_, rfl, g2⟩

theorem radii_runs {d f i} (out) (h : Gives d f i) :
    Runs (latent.late.radii d out) (radiiAt f i) fun r y => Gives r.1 f y.2 ∧ ints r.2.val = y.1 ∧ InShells y.1 := by
  have S := SHELLS_val
  have g1 (j : ℕ) (hj : j < 17) : (latent.STARTS.val[j]'(by simpa using hj)).val = lo j := by
    rw [lo, getElem!_pos _ _ (by simpa [ints] using hj)]; simp [ints]
  have g2 (j : ℕ) (hj : j < 16) : (latent.SCALES.val[j]'(by simpa using hj)).val = sc j := by
    rw [sc, getElem!_pos _ _ (by simpa [ints] using hj)]; simp [ints]
  unfold latent.late.radii latent.late.radii_loop0 radiiAt
  rw [show List.range 16 = List.range' (0#usize).val (params.SHELLS.val - (0#usize).val) by simp [S, List.range_eq_range']]
  refine Runs.index_loop _ (fun (y : List ℤ × ℕ) l => (radiusIn l f y.2).map fun r => (y.1 ++ [r.1], r.2))
    (fun k (s : glaze.draw.Draw × Std.Array I128 16#usize) y => Gives s.1 f y.2 ∧ y.1.length = k ∧ ∀ l < k, (s.2.val[l]!).val = y.1[l]! ∧
      Squares.least l ≤ (y.1[l]! + 2 ^ 99) / 2 ^ 100 ∧ (y.1[l]! + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends l)
    _ 0#usize params.SHELLS (d, out) ([], i) (by simp) ⟨h, rfl, by simp⟩ ?_ ?_
  · rintro l it it' ⟨s, a⟩ ⟨y, j⟩ - hl e ⟨q1, q2, q3⟩
    have hl : l.val < 16 := S ▸ hl
    obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := tables l.val hl
    simp only [latent.late.radii_loop0.body, e, bind_tc_ok, lift] at q1 q2 q3 ⊢
    refine Runs.step ?_; step as ⟨x1, e1⟩
    refine Runs.step ?_; step as ⟨x2, e2⟩
    refine Runs.step ?_; step as ⟨l1, el⟩
    refine Runs.step ?_; step as ⟨x3, e3⟩
    have v1 : x1.val = lo l.val := by rw [e1, g1 _ (by omega)]
    have v2 : x2.val = sc l.val := by rw [e2, g2 _ hl]
    have v3 : x3.val = lo (l.val + 1) := by rw [e3, ← g1 (l.val + 1) (by omega)]; simp [el]
    refine Runs.step ?_; step as ⟨x4, e4⟩
    refine Runs.step ?_; step as ⟨x5, e5⟩
    have v5 : x5.val = lo l.val := by rw [e5, g1 _ (by omega)]
    refine Runs.step ?_; step as ⟨x6, e6⟩
    refine Runs.map (one_runs l hl _ _ _ (by rw [hcastU]; omega) (by rw [hcastU]; omega) (by rw [hcastU]; omega) q1) ?_
    rintro ⟨d1, rho⟩ ⟨v, j'⟩ - ⟨w1, w2, r0, r1⟩
    dsimp only at w1 w2 r0 r1 ⊢
    have vy : (UScalar.hcast .I128 rho).val = v := by rw [hcastI, w1, bmod128 (by rw [abs_lt]; omega)]
    step as ⟨a', ha⟩
    refine ⟨_, rfl, w2, by simp [q2], fun n hn => ?_⟩
    rw [ha, Std.Array.set_val_eq, set_at _ _ _ _ (by simpa using hl)]
    by_cases c : n = l.val
    · rw [if_pos c, c, show (y ++ [v])[l.val]! = v by simp [← q2]]
      exact ⟨vy, t6.trans (Int.ediv_le_ediv (by positivity) (by omega)), le_trans (Int.ediv_le_ediv (by positivity) (by omega)) t7⟩
    · rw [if_neg c, show (y ++ [v])[n]! = y[n]! by rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]]
      exact q3 n (by omega)
  · rintro it it' ⟨s, a⟩ ⟨y, j⟩ e ⟨q1, q2, q3⟩
    simp only [latent.late.radii_loop0.body, e, bind_tc_ok]
    rw [S] at q2 q3
    refine (spec_ok _).2 ⟨_, rfl, q1, List.ext_getElem (by simp [ints, q2]) fun n h1 h2 => ?_, fun l hl => (q3 l hl).2⟩
    have := (q3 n (q2 ▸ h2)).1
    have h3 : n < a.val.length := by simpa [ints] using h1
    rw [getElem!_pos a.val n h3, getElem!_pos y n h2] at this
    simpa [ints] using this

theorem shell_range {ρ : List ℤ} (h : InShells ρ) {l : ℕ} (hl : l < 16) : 0 ≤ ρ[l]! ∧ ρ[l]! ≤ 193 * 2 ^ 109 := by
  have a : ∀ l < 16, 1 ≤ Squares.least l ∧ Scores.ends l ≤ 98377 := by decide
  have := h l hl; have := a l hl
  omega
theorem at_ints (ρ : Std.Array I128 16#usize) {l : ℕ} (hl : l < 16) : (ρ.val[l]'(by simpa using hl)).val = (ints ρ.val)[l]! := by
  rw [getElem!_pos _ _ (by simpa [ints] using hl)]; simp [ints]

theorem rounded_spec (ρ : Std.Array I128 16#usize) (h : InShells (ints ρ.val)) :
    latent.late.rounded ρ ⦃ r => ints r.val.val = (ints ρ.val).map fun x => (x + 2 ^ 99) / 2 ^ 100 ⦄ := by
  have S := SHELLS_val
  have R : latent.RHO_BITS.val = 112 := by simp [latent.RHO_BITS]
  have B : params.RADIUS_BITS.val = 12 := by simp [params.RADIUS_BITS]
  unfold latent.late.rounded latent.late.rounded_loop
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun k (z : zeroize.Zeroizing (Std.Array I64 16#usize)) => ∀ l < k, (z.val.val[l]!).val = ((ints ρ.val)[l]! + 2 ^ 99) / 2 ^ 100)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' z hl e q
    have hl : l.val < 16 := S ▸ hl
    have := shell_range h hl
    simp only [latent.late.rounded_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    step as ⟨x, ex⟩
    have vx : x.val = (ints ρ.val)[l.val]! := ex ▸ at_ints ρ hl
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step as ⟨c, ec⟩
    have vc : c.val = 2 ^ 99 := by rw [ec, show b.val = 99 by omega]; simp [Int.shiftLeft_eq, I128.size, I128.numBits]
    step as ⟨n, en⟩
    step as ⟨y, ey⟩
    have vy : y.val = (x.val + 2 ^ 99) / 2 ^ 100 := by
      rw [ey, core.num.I128.wrapping_add_val_eq, vc, show n.val = 100 by omega, bmod128 (by rw [abs_lt]; omega), Int.shiftRight_eq_div_pow]; rfl
    step as ⟨u, eu⟩
    refine ⟨_, rfl, fun m hm => ?_⟩
    have : (u.val[m]!) = if m = l.val then IScalar.cast .I64 y else z.val.val[m]! := by
      rw [eu, Std.Array.set_val_eq]; split
      · subst m; simp [hl]
      · simp only [List.getElem!_eq_getElem?_getD]; rw [List.getElem?_set_ne (by omega)]
    dsimp only
    rw [this]
    split
    · subst m; rw [← vx, ← vy, IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
    · exact q m (by omega)
  · intro it it' z e q
    simp only [latent.late.rounded_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [ints]) fun n h1 h2 => ?_⟩
    have hn : n < 16 := by simpa [ints] using h1
    have := q n (S ▸ hn)
    rw [getElem!_pos _ _ (by simpa using hn), ← at_ints ρ hn] at this
    simpa [ints] using this

theorem draw_spec (ρ : Std.Array I128 16#usize) (h : InShells (ints ρ.val)) (x : latent.Fixed) (w : latent.Twist) (hat T) (hx : IntsAre x.direction.val hat)
    (hh : ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2) (hT : IsRotation w.rotation T) : let l := Scores.shell (Scores.rank x.u.val w.shift.val)
      let g (t : Fin 257) := (ints ρ.val)[l]! * T.turned hat t / 2 ^ 112
      latent.late.draw x ρ w ⦃ r => IsLatent r (l, (ints ρ.val)[l]!, g) ∧ ∑ t, g t ^ 2 < 2 ^ 170 ⦄ := by
  have B := RANK_BITS_val
  have S := SHELLS_val
  unfold latent.late.draw
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  have va : a.val = 2 ^ 32 := by rw [ha, B]; simp [Nat.shiftLeft_eq, U64.size, U64.numBits]
  step as ⟨m, hm⟩
  have vr : (core.num.U64.wrapping_add x.u w.shift &&& m).val = (x.u.val + w.shift.val) % 2 ^ 32 := by
    rw [and_low (k := 32) (by omega), core.num.U64.wrapping_add_val_eq, size_eq]
    exact Nat.mod_mod_of_dvd _ (by decide)
  have rk : Scores.rank x.u.val w.shift.val = (core.num.U64.wrapping_add x.u w.shift &&& m).val := by rw [vr]; push_cast; rfl
  step with shell_spec _ (by rw [vr]; exact Nat.mod_lt _ (by positivity)) as ⟨l, hl, l16⟩
  rw [rk, ← hl]
  have pick : latent.late.draw_loop0 ⟨0#usize, params.SHELLS⟩ ρ l 0#i128 ⦃ r => r.val = (ints ρ.val)[l.val]! ⦄ := by
    unfold latent.late.draw_loop0
    refine index_loop _ (fun k (r : I128) => l.val < k → r.val = (ints ρ.val)[l.val]!) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro j it it' r hj e q
      simp only [latent.late.draw_loop0.body, e, bind_tc_ok, lift]
      have vx : (UScalar.cast .U64 l ^^^ UScalar.cast .U64 j).val = l.val ^^^ j.val := by
        rw [UScalar.val_xor]; congr 1 <;> scalar_tac
      have lt : l.val ^^^ j.val < 2 ^ 4 := Nat.xor_lt_two_pow (by omega) (by omega)
      step with below_spec _ 1#u64 (by rw [vx]; omega) (by simp) as ⟨k, hk⟩
      have hk : k.val = if l.val = j.val then 2 ^ 64 - 1 else 0 := by
        rw [hk, vx]; exact if_congr (by simp) rfl rfl
      step as ⟨x1, e1⟩
      step with Dr.pick_spec k x1 r _ hk as ⟨r', hr⟩
      refine ⟨_, rfl, fun lt => ?_⟩
      by_cases c : l.val = j.val
      · rw [hr, if_pos c, e1, at_ints ρ (by omega), c]
      · rw [hr, if_neg c]; exact q (by omega)
    · intro it it' r e q
      simp only [latent.late.draw_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q (by omega)⟩
  step with pick as ⟨rho, vy⟩
  obtain ⟨y0, y1⟩ := shell_range h l16
  step with apply_spec hT (alloc.vec.Vec.deref x.direction) hat (Has.of (by simpa using hx)) hh as ⟨z, hz⟩
  have n : ∑ t, T.turned hat t ^ 2 ≤ (2 ^ 80 + 2588) ^ 2 := turned_eq T hat ▸ after_sq hT.2.1 hh _ (by rw [List.length_finRange])
  have same : latent.late.draw_loop1 = latent.draw_loop1 := rfl
  rw [same]
  step with scale_loop _ (vy ▸ y0) (vy ▸ y1.trans (by norm_num)) z _ hz (entry_le (by positivity) (n.trans (by norm_num))) as ⟨g1, hg⟩
  rw [vy] at hg
  exact ⟨⟨rfl, vy, hg.are⟩, scaled_sq n y0 y1⟩

theorem radii : Radii := fun _ => ⟨fun _ _ _ out h => radii_runs out h, fun ρ h => ⟨rounded_spec ρ h, fun x w hat T hx hh _ _ hT => draw_spec ρ h x w hat T hx hh hT⟩⟩

end Late
end Refine.Pingo
