import Refine.PingoHelped.Proof.Keys.Base
/-! # Images, masks and fractions -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (Crypto Obeys xor enrolled didOf context tagOf Reading Doing formed)
open pingo (Keys)
open ControlFlow
namespace Kg
open Refine.Pingo.Kg
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)

theorem image_spec (rho : Std.Array U8 32#usize) (x : Slice Mldsa.Poly) (y : Common.Pair) (w : Fq) (h : Has x.val 11 fun c => ((Refine.Pingo.Run.coeffs y)[c]! : ℤ) * w) :
    pingo.keygen.image_of rho x ⦃ v => Has v.val 6 (spread (w • Common.image (Fips204.toMat (matrix (bytes rho.val))) y)) ⦄ := by
  unfold pingo.keygen.image_of
  simp only [k_eq, l_eq, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 6#usize as ⟨o, lo, _⟩
  step with Mldsa.expand_a_exact .MlDsa65 rho as ⟨m, hm, _⟩
  have lx := h.1
  step as ⟨t, ht, _⟩
  have tj (j : ℕ) (hj : j < 5) : t.val[j]! = x.val[j]! := by
    rw [ht, getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by omega)]; simp
  refine spec_bind (Mldsa.times_spec m (matrix (bytes rho.val)) t o.slice hm ⟨by simp [ht]; omega, fun j hj => tj j hj ▸ h.red (by omega)⟩ lo.ge) fun r ⟨r1, r2, r3⟩ => ?_
  have c1 (c : ℕ) (hc : c < 1280) : (Refine.Pingo.Run.coeffs y)[c]! = y.1 ⟨c, hc⟩ := by
    rw [Refine.Pingo.Run.coeffs, getElem!_pos _ c (by simp only [List.length_append, List.length_ofFn]; omega), List.getElem_append_left (by simpa only [List.length_ofFn] using hc), List.getElem_ofFn]
  have c2 (c : ℕ) (hc : c < 1536) : (Refine.Pingo.Run.coeffs y)[1280 + c]! = y.2 ⟨c, hc⟩ := by
    rw [Refine.Pingo.Run.coeffs, getElem!_pos _ _ (by simp only [List.length_append, List.length_ofFn]; omega), List.getElem_append_right (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
    exact congrArg y.2 (Fin.ext (by simp only [List.length_ofFn]; omega))
  have e1 : Common.modq (Fips204.toVec (Mldsa.vi t.val 5)) = w • Common.modq y.1 := funext fun c => by
    have := (h.2 c.val (by have := c.2; omega)).2
    simp only [Common.modq, Fips204.toVec, Mldsa.vi, Mldsa.ri, Fin.getElem_fin, Vector.getElem_ofFn, Pi.smul_apply, smul_eq_mul, Fin.divNat, Fin.modNat]
    rw [tj _ (by have := c.2; omega), ← c1 c.val c.2, mul_comm w, Int.cast_natCast]; exact this
  have e2 : Fips204.modq (Mldsa.vi t.val 5) = Mldsa.vq t.val 5 := by
    ext j hj i hi; simp [Fips204.modq, Mldsa.vi, Mldsa.vq, Mldsa.ri, Mldsa.rq, Fips204.toRq]
  have e3 := Fips204.app_toMat (matrix (bytes rho.val)) (Mldsa.vi t.val 5)
  rw [e1, e2, ← Fips204.matrixVectorNTT_intt, ← r2, Common.app_smul] at e3
  have h0 : Has r.val 6 (spread (w • (Fips204.toMat (matrix (bytes rho.val))).app (Common.modq y.1))) := by
    refine ⟨r3.1.trans lo, fun c hc => ⟨r1.2 _ (by omega) _ (Nat.mod_lt _ (by decide)), ?_⟩⟩
    rw [spread, dif_pos (by omega), e3]
    simp only [Fips204.toVec, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.divNat, Fin.modNat, cell]
  unfold pingo.keygen.image_of_loop
  let G := spread (w • (Fips204.toMat (matrix (bytes rho.val))).app (Common.modq y.1))
  refine index_loop _ (fun l (v : alloc.vec.Vec Mldsa.Poly) => Has v.val 6 fun c => if c / 256 < l then G c + ((Refine.Pingo.Run.coeffs y)[1280 + c]! : ℤ) * w else G c)
    _ _ _ _ (by simp) (h0.congr fun _ _ => (if_neg (Nat.not_lt_zero _)).symm) ?_ ?_
  · rintro l it it' v hl e q
    have hl : l.val < 6 := hl
    simp only [pingo.keygen.image_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, l_eq]
    refine spec_bind (vmut v l (by rw [q.1]; exact hl)) ?_
    rintro ⟨a, back⟩ ⟨rfl, hb⟩
    simp only [uncurry_apply_pair]
    step as ⟨i, hi⟩
    step with sget x i (by omega) as ⟨b, eb⟩
    step with Mldsa.add_assign_spec _ b (q.red hl) (eb ▸ h.red (by omega)) as ⟨u, u1, u2⟩
    refine ⟨_, rfl, hb u ▸ q.row (· + ·) _ hl b u (fun k hk => ?_) u1 u2⟩
    rw [eb]; exact (h.at (by omega) hk).2.trans (by rw [hi]; congr 3; omega)
  · rintro it it' v e q
    simp only [pingo.keygen.image_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, (Has.rows (op := (· + ·)) q).congr fun c hc => ?_⟩
    simp only [G, spread, dif_pos (show c < 6 * 256 by omega), Common.image, Pi.add_apply, c2 c (by omega), Pi.smul_apply, smul_eq_mul, Common.modq, mul_comm, mul_add]
/-- n words that hold the integers F modulo 2^32. -/
def Words (n : ℕ) (v : List U32) (F : ℕ → ℤ) : Prop := v.length = n ∧ ∀ c < n, ((v[c]!).val : ℤ) % 2 ^ 32 = F c % 2 ^ 32
theorem Words.set {n v F} (h : Words n v F) (c : ℕ) (hc : c < n) (y : U32) (z : ℤ) (e : (y.val : ℤ) % 2 ^ 32 = z % 2 ^ 32) :
    Words n (v.set c y) (Function.update F c z) := by
  refine ⟨by simp [h.1], fun d hd => ?_⟩
  rw [Refine.Pingo.Sto.bang_set _ _ _ _ (by rw [h.1]; exact hc)]
  split
  · rename_i g; rw [g, Function.update_self]; exact e
  · rw [Function.update_of_ne ‹_›]; exact h.2 d hd
theorem Words.congr {n v F G} (h : Words n v F) (e : ∀ c < n, F c = G c) : Words n v G := ⟨h.1, fun c hc => e c hc ▸ h.2 c hc⟩
theorem lift_loop (x : Slice I64) (l : List ℤ) (hx : ints x.val = l) (ll : l.length = 2816) (hb : ∀ c ∈ x.val, |c.val| < 2 ^ 49) (step : U32) (u : Fq)
    (hs : step.val < Common.q ∧ (step.val : Fq) = u) (b) (hb' : Has b.val.val 11 0) :
    keygen.KeyGen.contribute_loop0 ⟨0#usize, 2816#usize⟩ x step b ⦃ b => Has b.val.val 11 fun c => (l[c]! : ℤ) * u ⦄ := by
  have lx : x.val.length = 2816 := by rw [← ll, ← hx]; simp [ints]
  unfold keygen.KeyGen.contribute_loop0
  refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) =>
    Has y.val.val 11 fun c => if c < n then (l[c]! : ℤ) * u else 0) _ _ _ _ (by simp) (hb'.congr (by simp)) ?_ ?_
  · rintro c it it' b hc e q2
    have hc : c.val < 2816 := hc
    simp only [keygen.KeyGen.contribute_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨v, hv⟩
    have ev : v.val = l[c.val]! := by rw [hv, ← hx, getElem!_pos _ c.val (by simp [ints]; omega)]; simp [ints]
    have := hb v (hv ▸ List.getElem_mem _)
    step with Mldsa.reduce_signed_spec v (by rw [abs_lt] at this; omega) as ⟨r, hr⟩
    have r1 : r.val < Common.q := by have := Int.emod_lt_of_pos v.val (show (0 : ℤ) < Fips204.q by decide); rw [← hr] at this; exact_mod_cast this
    step with Mldsa.mul_spec r step r1 hs.1 as ⟨w, w1, w2⟩
    step as ⟨j, hj⟩
    refine spec_bind (umut b.val j (by rw [q2.1]; omega)) ?_
    rintro ⟨_, back2⟩ ⟨rfl, h2⟩
    simp only [uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨p, hp⟩
    refine ⟨_, rfl, ?_⟩
    simp only [h2, hp]
    refine (q2.set c j i (by omega) hj hi w w1).congr fun d _ => ?_
    by_cases g : d = c.val
    · rw [g, Function.update_self, if_pos (by omega), w2, hs.2, ← ev, ← Int.cast_natCast r.val, hr, ZMod.intCast_mod]
    · rw [Function.update_of_ne g]; exact if_congr (by omega) rfl rfl
  · rintro it it' b e q2
    simp only [keygen.KeyGen.contribute_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q2.congr fun c hc => if_pos hc⟩
theorem cast_loop (x : Slice I64) (l : List ℤ) (hx : ints x.val = l) (N : Usize) (ll : N.val ≤ l.length) (a) (ha : Words N.val a.val.val 0) :
    keygen.KeyGen.contribute_loop1 ⟨0#usize, N⟩ x a ⦃ a => Words N.val a.val.val (l[·]!) ⦄ := by
  have lx : x.val.length = l.length := by rw [← hx]; simp [ints]
  unfold keygen.KeyGen.contribute_loop1
  refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec U32)) =>
    Words N.val y.val.val fun c => if c < n then l[c]! else 0) _ _ _ _ (by simp) (ha.congr (by simp)) ?_ ?_
  · rintro c it it' a hc e q1
    have hc : c.val < N.val := hc
    simp only [keygen.KeyGen.contribute_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨v, hv⟩
    have ev : v.val = l[c.val]! := by subst hx; rw [getElem!_pos _ c.val (by omega)]; simp [ints, hv]
    refine spec_bind (umut a.val c (by rw [q1.1]; exact hc)) ?_
    rintro ⟨_, back⟩ ⟨-, h1⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [h1]
    refine (q1.set c.val hc _ l[c.val]! (by rw [IScalar.hcast_val_eq, ev]; simp only [UScalarTy.numBits]; omega)).congr fun d _ => ?_
    by_cases g : d = c.val
    · rw [g, Function.update_self, if_pos (by omega)]
    · rw [Function.update_of_ne g]; exact if_congr (by omega) rfl rfl
  · rintro it it' a e q1
    simp only [keygen.KeyGen.contribute_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q1.congr fun c hc => if_pos hc⟩
theorem mask_same : @keygen.KeyGen.contribute_loop2_loop0 = @pingo.keygen.KeyGen.contribute_loop1_loop0 := rfl
theorem pack_same : @keygen.KeyGen.contribute_loop4 = @pingo.keygen.KeyGen.contribute_loop3 := rfl
theorem frac_loop (i j N : Usize) (a) (F) (h : Words N.val a.val.val F) (mask f) (hm : Gives mask f 0) :
    keygen.KeyGen.contribute_loop2_loop1 ⟨0#usize, N⟩ i a j mask ⦃ r =>
      Words N.val r.val.val fun c => F c + (if i.val < j.val then (1 : ℤ) else -1) * number (read f (2 * c) 2) ⦄ := by
  unfold keygen.KeyGen.contribute_loop2_loop1
  refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec U32) × mldsa.keccak.Stream) => Gives y.2 f (2 * n) ∧
    Words N.val y.1.val.val fun c => if c < n then F c + (if i.val < j.val then (1 : ℤ) else -1) * number (read f (2 * c) 2) else F c) _ _ _ _ (by simp)
    ⟨hm, h.congr (by simp)⟩ ?_ ?_
  · rintro c it it' ⟨a, m⟩ hc e ⟨q1, q2⟩
    have hc : c.val < N.val := hc
    simp only [keygen.KeyGen.contribute_loop2_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with Mldsa.byte_spec m q1 as ⟨b0, m1, e0, g1⟩
    step with Mldsa.byte_spec m1 g1 as ⟨b1, m2, e1, g2⟩
    step as ⟨x, hx, _⟩
    have ev : (UScalar.cast .U32 b0 ||| x).val = number (read f (2 * c.val) 2) ∧ (UScalar.cast .U32 b0 ||| x).val < 2 ^ 16 := by
      have ha := b0.hBounds; have hb := b1.hBounds
      simp only [UScalarTy.numBits] at ha hb
      rw [show read f (2 * c.val) 2 = [byte b0, byte b1] by simp [Mldsa.read, List.ofFn_succ, e0, e1]]
      simp only [UScalar.val_or, hx, Nat.shiftLeft_eq, U32.size, U32.numBits, UScalarTy.numBits, UScalar.cast_val_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := b1.val) (by omega), Nat.mod_eq_of_lt (by omega), Nat.or_comm, mul_comm b1.val,
        ← Nat.two_pow_add_eq_or_of_lt ha]
      exact ⟨by simp [number, byte, Nat.ofDigits]; omega, by omega⟩
    generalize UScalar.cast .U32 b0 ||| x = v at ev ⊢
    have old := q2.2 c.val hc
    dsimp only at old
    rw [if_neg (lt_irrefl _)] at old
    refine spec_bind (Pₘ := fun u : U32 => (u.val : ℤ) % 2 ^ 32 = (F c.val + (if i.val < j.val then (1 : ℤ) else -1) * v.val) % 2 ^ 32) ?_ fun u hu => ?_
    · split
      · step with uget a.val c (by rw [q2.1]; exact hc) as ⟨y, ey⟩
        rw [← ey] at old
        rw [if_pos (by scalar_tac), core.num.U32.wrapping_add_val_eq]; simp only [UScalar.size, UScalarTy.numBits]; omega
      · step with uget a.val c (by rw [q2.1]; exact hc) as ⟨y, ey⟩
        rw [← ey] at old
        rw [if_neg (by scalar_tac), core.num.U32.wrapping_sub_val_eq]; simp only [UScalar.size, UScalarTy.numBits]; omega
    refine spec_bind (umut a.val c (by rw [q2.1]; exact hc)) ?_
    rintro ⟨_, back⟩ ⟨-, h1⟩
    refine (spec_ok _).2 ⟨_, rfl, g2, ?_⟩
    simp only [h1]
    refine (q2.set c.val hc u _ hu).congr fun d _ => ?_
    by_cases g : d = c.val
    · rw [g, Function.update_self, if_pos (Nat.lt_succ_self _), ev.1]
    · rw [Function.update_of_ne g]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨a, b⟩ e ⟨-, q⟩
    simp only [keygen.KeyGen.contribute_loop2_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q.congr fun c hc => if_pos hc⟩
theorem cut_loop (N : Usize) (a) (F) (h : Words N.val a.val.val F) : keygen.KeyGen.contribute_loop3 ⟨0#usize, N⟩ a ⦃ r =>
    r.val.val.length = N.val ∧ ∀ c < N.val, (r.val.val[c]!).val = (F c % 1024).toNat ⦄ := by
  unfold keygen.KeyGen.contribute_loop3
  refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec U32)) => Words N.val y.val.val fun c => if c < n then F c % 1024 else F c) _ _ _ _ (by simp)
    (h.congr (by simp)) ?_ ?_
  · rintro c it it' a hc e q
    have hc : c.val < N.val := hc
    simp only [keygen.KeyGen.contribute_loop3.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, step_spec.1]
    step as ⟨m, hm⟩
    refine spec_bind (umut a.val c (by rw [q.1]; exact hc)) ?_
    rintro ⟨y, back⟩ ⟨ey, h1⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [h1]
    have old := q.2 c.val hc
    dsimp only at old
    rw [if_neg (lt_irrefl _), ← ey] at old
    refine (q.set c.val hc (y &&& m) (F c.val % 1024) ?_).congr fun d _ => ?_
    · rw [UScalar.val_and, show m.val = 2 ^ 10 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]; omega
    · by_cases g : d = c.val
      · rw [g, Function.update_self, if_pos (Nat.lt_succ_self _)]
      · rw [Function.update_of_ne g]; exact if_congr (by omega) rfl rfl
  · rintro it it' a e q
    simp only [keygen.KeyGen.contribute_loop3.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, q.1, fun c hc => ?_⟩
    have e1 := q.2 c hc; have := (a.val.val[c]!).hBounds
    dsimp only at e1
    rw [if_pos (by exact hc)] at e1; simp only [UScalarTy.numBits] at this; omega

end Kg

end Refine.PingoHelped
