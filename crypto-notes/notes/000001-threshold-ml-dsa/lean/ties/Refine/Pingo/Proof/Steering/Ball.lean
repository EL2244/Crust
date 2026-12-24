import Refine.Pingo.Proof.Steering.Admit
import Refine.Pingo.Proof.Bodies
import Rust.Std.SpecBits
import Refine.Pingo.Proof.Names.Shift
/-! # Four hashes and their challenges -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open Refine.Mldsa (Gives read)
open _root_.JointTest (Rules Chal Fit polyMul conjugate)
namespace Ch

open Fips204 (real)
/-- One byte of SampleInBall. -/
def ballStep (o : Common.Out) : (ℕ → ℤ) × ℕ → Fin 256 → (ℕ → ℤ) × ℕ := fun (c, i) j =>
  if i < 256 ∧ j.val ≤ i then (Function.update (Function.update c i (c j)) j
    (if (o (.ofNat _ ((i - 207) / 8))).val.testBit ((i - 207) % 8) then -1 else 1), i + 1) else (c, i)
def ballTo (f : ℕ → Fin 256) (n : ℕ) : (ℕ → ℤ) × ℕ := ((List.range' 8 n).map f).foldl (ballStep fun i => f i.val) (fun _ => 0, 207)
theorem ball_eq (f : ℕ → Fin 256) (k : Fin 256) : Common.sampleInBall (fun i => f i.val) k = (ballTo f 248).1 k := by
  have : (List.ofFn fun i : Fin 256 => f i.val).drop 8 = (List.range' 8 248).map f :=
    List.ext_getElem (by rw [List.length_drop, List.length_ofFn, List.length_map, List.length_range']) fun i _ _ => by
      rw [List.getElem_drop, List.getElem_ofFn, List.getElem_map, List.getElem_range', one_mul]
  unfold Common.sampleInBall ballTo
  rw [this]; generalize (List.range' 8 248).map f = l; rfl
theorem ballTo_succ (f n) : ballTo f (n + 1) = ballStep (fun i => f i.val) (ballTo f n) (f (8 + n)) := by
  rw [ballTo, List.range'_concat, List.map_append, List.foldl_append, one_mul]; rfl
theorem ball_done (f n m) (h : (ballTo f n).2 = 256) : ballTo f (n + m) = ballTo f n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc, ballTo_succ, ih, ballStep]; exact if_neg (by omega)

theorem read_getD (f : Glaze.Flow) (i n t : ℕ) (ht : t < n) : (read f i n).getD t 0 = f (i + t) := by
  rw [List.getD_eq_getElem _ _ (by simpa [Mldsa.read] using ht)]; simp only [Mldsa.read, List.getElem_ofFn]
theorem le_number' : ∀ (b : Bytes) {n}, b.length = n → le n (number b) = b
  | [], _, rfl => rfl
  | a :: b, _, rfl => by
    have := le_number' b rfl
    have h : number (a :: b) = a.val + 256 * number b := rfl
    simp only [le, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map] at this ⊢
    rw [h]
    refine congrArg₂ _ (Fin.ext (by simp)) (Eq.trans (List.map_congr_left fun i _ => ?_) this)
    have := a.2
    simp only [Function.comp, Nat.succ_eq_add_one, pow_succ', ← Nat.div_div_eq_div_mul]
    congr 2; omega
theorem byte_of (f : Glaze.Flow) (w t : ℕ) (ht : t < 8) : number (read f (8 * w) 8) / 2 ^ (8 * t) % 256 = (f (8 * w + t)).val := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  show (_ % 2 ^ 8).testBit j = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Four.number_bit]
  by_cases c : j < 8
  · rw [decide_eq_true c, Bool.true_and, show (j + 8 * t) / 8 = t by omega, show (j + 8 * t) % 8 = j by omega]
    rw [read_getD _ _ _ _ ht]
  · rw [decide_eq_false c, Bool.false_and, Nat.testBit_eq_false_of_lt ((f _).2.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 8 ≤ j)))]

theorem short_ball (block : Slice Lanes) (f : ℕ → Glaze.Flow) (hb : block.length = 17) (hw : WordsOf block.val f 0) (l : Usize) (hl : l.val < 4) :
    steer.challenges_loop0_loop1 ⟨8#usize, 136#usize⟩ block l (Std.Array.repeat 256#usize 0#i64) 0#usize ⦃ c n =>
      n.val + 207 = (ballTo (f l.val) 128).2 ∧ n.val ≤ 49 ∧ ∀ k < 256, (c.val[k]!).val = (ballTo (f l.val) 128).1 k ⦄ := by
  unfold steer.challenges_loop0_loop1
  have word (w : ℕ) (h : w < 17) : ((block.val[w]'(by simpa [hb] using h)).val[l.val]!).val = number (read (f l.val) (8 * w) 8) := by
    have := hw l.val hl w (by simpa [hb] using h)
    rwa [getElem!_pos block.val, Nat.zero_add] at this
  refine index_loop _ (fun t (y : Std.Array I64 256#usize × Usize) => 8 ≤ t ∧ y.2.val + 207 = (ballTo (f l.val) (t - 8)).2 ∧ y.2.val ≤ 49 ∧
    ∀ k < 256, (y.1.val[k]!).val = (ballTo (f l.val) (t - 8)).1 k) _ _ _ _ (by simp)
    ⟨by simp, rfl, by simp, fun k hk => by rw [Mldsa.repeat_get _ _ _ hk]; rfl⟩ ?_ ?_
  · rintro t it it' ⟨c, n⟩ ht e ⟨h0, h1, h2, h3⟩
    have ht : t.val < 136 := ht
    dsimp only at h1 h2 h3
    simp only [steer.challenges_loop0_loop1.body, e, bind_tc_ok, lift, tau_eq]
    step as ⟨i, ei⟩; step as ⟨a, ea⟩
    step with Mldsa.read_spec a l hl as ⟨x, ex⟩
    step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩
    generalize hj : UScalar.cast .Usize (UScalar.cast .U8 i4) = j
    have vj : j.val = (f l.val t.val).val := by
      have : j.val = i4.val % 256 := by rw [← hj, show ∀ y : U8, (UScalar.cast .Usize y).val = y.val from fun y => by scalar_tac, UScalar.cast_val_eq]; rfl
      rw [this, e4, ex, ea, word i.val (by omega), Nat.shiftRight_eq_div_pow, e3, byte_of _ _ _ (by omega)]; congr 2; omega
    have nx : ballTo (f l.val) (t.val + 1 - 8) = ballStep (fun i => f l.val i.val) (ballTo (f l.val) (t.val - 8)) (f l.val t.val) := by
      rw [show t.val + 1 - 8 = t.val - 8 + 1 by omega, ballTo_succ, show 8 + (t.val - 8) = t.val by omega]
    generalize ballTo (f l.val) (t.val - 8) = B at h1 h3 nx
    obtain ⟨C, m⟩ := B
    dsimp only at h1 h3
    have jl := (f l.val t.val).2
    split
    · rename_i c1
      have c1 : n.val < 49 := by scalar_tac
      step as ⟨i8, e8⟩; step as ⟨i9, e9⟩
      split
      · rename_i c2
        have c2 : j.val ≤ m := by scalar_tac
        step with Mldsa.read_spec c j (by simp; omega) as ⟨v, ev⟩
        step as ⟨i12, e12⟩; step as ⟨i13, e13⟩; step as ⟨c', ec⟩; step as ⟨a1, ea1⟩
        step with Mldsa.read_spec a1 l hl as ⟨w, ew⟩
        step as ⟨i15, e15⟩
        have bit : (i15 &&& 1#u64).val = ((f l.val ((m - 207) / 8)).val.testBit ((m - 207) % 8)).toNat := by
          rw [Scalar.and_low (k := 1) rfl, e15, ew, ea1, word 0 (by norm_num), Nat.shiftRight_eq_div_pow, pow_one, ← Nat.toNat_testBit, Four.number_bit,
            show m - 207 = n.val by omega]
          rw [read_getD _ _ _ _ (by omega)]; simp
        have b1 : (i15 &&& 1#u64).val ≤ 1 := by rw [bit]; exact Bool.toNat_le _
        have hc : (UScalar.hcast .I64 (i15 &&& 1#u64)).val = (i15 &&& 1#u64).val := by
          rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
        step as ⟨i18, e18⟩; step as ⟨i19, e19⟩; step as ⟨c2', ec2⟩; step as ⟨n1, en⟩
        rw [ballStep, if_pos ⟨by omega, vj ▸ c2⟩] at nx
        refine ⟨(_, _), rfl, by omega, by rw [nx]; dsimp only; omega, by dsimp only; omega, fun k hk => ?_⟩
        rw [nx]; dsimp only
        rw [ec2, Mldsa.set_get _ _ _ _ (by simp; omega), ec, Mldsa.set_get _ _ _ _ (by simp; omega), ← vj, Function.update_apply, Function.update_apply,
          show i13.val = m by omega]
        split_ifs with d1 d2 d3
        · rw [e19, e18, hc, bit, show (Fin.ofNat 256 ((m - 207) / 8)).val = (m - 207) / 8 from Nat.mod_eq_of_lt (by omega)] at *; simp [d2]
        · rw [e19, e18, hc, bit, show (Fin.ofNat 256 ((m - 207) / 8)).val = (m - 207) / 8 from Nat.mod_eq_of_lt (by omega)] at *; simp [d2]
        · rw [ev]; exact h3 _ (by omega)
        · exact h3 k hk
      · rename_i c2
        rw [ballStep, if_neg (fun h => c2 (by have := h.2; scalar_tac))] at nx
        exact (spec_ok _).2 ⟨(_, _), rfl, by omega, by rw [nx]; exact h1, h2, by rw [nx]; exact h3⟩
    · rename_i c1
      rw [ballStep, if_neg (fun h => c1 (by have := h.1; scalar_tac))] at nx
      exact (spec_ok _).2 ⟨(_, _), rfl, by omega, by rw [nx]; exact h1, h2, by rw [nx]; exact h3⟩
  · rintro it it' ⟨c, n⟩ e ⟨-, h⟩
    simp only [steer.challenges_loop0_loop1.body, e, bind_tc_ok, spec_ok]
    rw [show (136#usize).val - 8 = 128 by simp] at h
    exact ⟨_, rfl, h⟩

theorem hash_bytes (hashes : Std.Array Lanes 6#usize) (l : Usize) (hl : l.val < 4) (m : Bytes)
    (hm : m = hashes.val.flatMap fun w => le 8 (w.val[l.val]!).val) :
    steer.challenges_loop0_loop0 ⟨0#usize, 6#usize⟩ hashes l (Std.Array.repeat 64#usize 0#u8) ⦃ c => bytes c.val = m ++ .replicate 16 0 ⦄ := by
  unfold steer.challenges_loop0_loop0
  have l6 : hashes.val.length = 6 := hashes.property
  refine index_loop _ (fun w (c : Std.Array U8 64#usize) => bytes c.val = ((hashes.val.take w).flatMap fun x => le 8 (x.val[l.val]!).val) ++
    .replicate (64 - 8 * w) 0) _ _ _ _ (by simp) (by rw [Array.repeat_val]; simp only [bytes, List.map_replicate]; rfl) ?_ ?_
  · intro w it it' c hw e hc
    have hw : w.val < 6 := hw
    simp only [steer.challenges_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨i, e0⟩; step as ⟨i1, e1⟩; step as ⟨i2, e2⟩
    step as ⟨s, back, g1, g2, g3⟩
    step as ⟨a, ea⟩
    step with Mldsa.read_spec a l hl as ⟨x, ex⟩
    have lx : (core.num.U64.to_le_bytes x).val.length = 8 := (core.num.U64.to_le_bytes x).property
    step with core.slice.Slice.copy_from_slice.step_spec _ s (core.num.U64.to_le_bytes x).to_slice (by rw [g2]; simp; omega) as ⟨s2, hs2⟩
    refine ⟨_, rfl, ?_⟩
    have lp : ((hashes.val.take w.val).flatMap fun x => le 8 (x.val[l.val]!).val).length = 8 * w.val := by
      simp only [List.length_flatMap, le_length, List.map_const', List.sum_replicate, List.length_take, smul_eq_mul]; rw [min_eq_left (by omega), mul_comm]
    have lc : c.val.length = 64 := c.property
    rw [g3, hs2, to_slice_val, List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_singleton, ← ea, ← ex]
    generalize ((hashes.val.take w.val).flatMap fun x => le 8 (x.val[l.val]!).val) = P at hc lp
    have bx : bytes (core.num.U64.to_le_bytes x).val = le 8 x.val := u64_to_le x
    rw [List.setSlice!, lx, e0, min_eq_left (by simp; omega), List.take_of_length_le lx.le]
    simp only [bytes, List.map_append, List.map_take, List.map_drop] at hc bx ⊢
    rw [hc, bx, ← lp, List.take_left, ← List.drop_drop, List.drop_left, List.drop_replicate, lp]
    congr 2
  · intro it it' c e hc
    simp only [steer.challenges_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [hc, hm, List.take_of_length_le (by simp)]; rfl⟩

/-- The hash of m, with its challenge. -/
def Drawn (y : Std.Array U8 64#usize × Std.Array I64 256#usize) (m : Bytes) : Prop :=
  bytes y.1.val = real.h m 48 ++ .replicate 16 0 ∧ IntsAre y.2.val (Common.sampleInBall fun i => real.H (real.h m 48) i.val)
theorem ints_of {a : Std.Array I64 256#usize} {c : Chal} (h : ∀ k : Fin 256, (a.val[k.val]!).val = c k) : IntsAre a.val c :=
  List.ext_getElem (by rw [ints, List.length_map, List.length_ofFn]; exact a.property) fun k h1 h2 => by
    have hk : k < 256 := by rwa [List.length_ofFn] at h2
    simp only [ints, List.getElem_map, List.getElem_ofFn]
    rw [← h ⟨k, hk⟩, getElem!_pos]

theorem challenges_spec (hw : Words64) (input : Slice Lanes) (m : ℕ → Bytes) (hm : WordsAre input.val m) :
    steer.challenges 136#usize input ⦃ r => ∀ l < 4, Drawn r.val[l]! (m l) ⦄ := by
  have hx := laws hw
  unfold steer.challenges
  simp only [lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  step with Four.shake256_spec input m hm as ⟨f, hf⟩
  step with block_spec hx hf as ⟨s1, f1, l1, w1, _⟩
  step as ⟨s2, h2, l2⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ (Std.Array.repeat 6#usize (Std.Array.repeat 4#usize 0#u64)).to_slice s2 (by simp [l2]) as ⟨s3, h3⟩
  generalize hh : (Std.Array.repeat 6#usize (Std.Array.repeat 4#usize 0#u64)).from_slice s3 = hashes
  have hv : hashes.val = s1.val.take 6 := by rw [← hh, Array.from_slice_val _ _ (by rw [h3]; simpa using l2), h3, h2]; simp [List.slice]
  have l1' : s1.val.length = 17 := l1
  have hs (l : ℕ) (hl : l < 4) : real.h (m l) 48 = hashes.val.flatMap fun w => le 8 (w.val[l]!).val := by
    have g (n : ℕ) (hn : n ≤ 17) : read (real.H (m l)) 0 (8 * n) = (s1.val.take n).flatMap fun w => le 8 (w.val[l]!).val := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have := w1 l hl n (by omega)
        rw [getElem!_pos s1.val n (by omega)] at this
        rw [List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_singleton, ← ih (by omega), this,
          le_number' _ (by simp [Mldsa.read]), Nat.mul_succ]
        simp only [Mldsa.read, List.ofFn_add, Fin.val_castLE, Fin.val_natAdd, Nat.mul_zero, Nat.zero_add]
    rw [hv, ← g 6 (by norm_num)]
    simp only [Fips204.Xof.h, Mldsa.read, Nat.zero_add]
  step with Four.shake256_spec hashes.to_slice (fun l => real.h (m l) 48) (by simpa using hs) as ⟨b, hb⟩
  step with block_spec hx hb as ⟨bl, f2, l3, w3, _⟩
  unfold steer.challenges_loop0
  have four : stream.LANES = 4#usize := by unfold stream.LANES; rfl
  rw [four]
  refine spec_mono (fill_loop _ (fun l y => Drawn y (m l)) _ _ _ (by simp) (by simp) ?_ ?_) fun r h l hl => h.1 l (Nat.zero_le _) hl
  · intro l it it' x _ hl e _ hx'
    have hl : l.val < 4 := hl
    simp only [steer.challenges_loop0.body, e, bind_tc_ok, lift, tau_eq]
    step as ⟨y1, y2, back, ey, eb⟩
    have y0 : (y1, y2) = (Std.Array.repeat 64#usize 0#u8, Std.Array.repeat 256#usize 0#i64) := by
      rw [ey, ← getElem!_pos x.val, hx' _ (.inr le_rfl), Mldsa.repeat_get _ _ _ hl]
    cases y0; subst eb
    step with hash_bytes hashes l hl _ (hs l.val hl) as ⟨ct, hct⟩
    generalize hF : (fun l => real.H (real.h (m l) 48)) = F at w3
    step with short_ball bl F l3 w3 l hl as ⟨c, n, n1, n2, n3⟩
    rw [show F l.val = real.H (real.h (m l.val) 48) from congrFun hF.symm _] at n1 n3
    split
    · simp only [params.FORMAT, glaze.params.Format.set, bind_tc_ok]
      step with Mldsa.challenge_common ct.to_slice (by simp) as ⟨lg, c1, c2, c3⟩
      have t48 : (bytes ct.to_slice.val).take 48 = real.h (m l.val) 48 := by
        rw [to_slice_val, hct, List.take_left' (Fips204.h_length _ _)]
      rw [t48] at c2
      have fill : steer.challenges_loop0_loop2 ⟨0#usize, 256#usize⟩ c lg ⦃ r => ∀ j < 256, (r.val[j]!).val = Common.modpm (lg.val[j]!).val Fips204.q ⦄ := by
        unfold steer.challenges_loop0_loop2
        refine spec_mono (fill_loop _ (fun j (y : I64) => y.val = Common.modpm (lg.val[j]!).val Fips204.q) _ _ _ (by simp) (by simp) ?_ ?_)
          fun r h j hj => h.1 j (Nat.zero_le _) hj
        · intro i it it' y _ hi e _ _
          have hi : i.val < 256 := hi
          simp only [steer.challenges_loop0_loop2.body, e, bind_tc_ok, lift]
          step with Mldsa.read_spec lg i hi as ⟨p, hp⟩
          step with Mldsa.centre_spec p (hp ▸ c1 _ hi) as ⟨u, hu⟩
          step as ⟨z, hz⟩
          exact ⟨IScalar.cast .I64 u, by rw [← hp, ← hu]; simp, by rw [hz]⟩
        · intro it it' y e
          simp [steer.challenges_loop0_loop2.body, e]
      step with fill as ⟨c2', hc2⟩
      refine ⟨_, ⟨hct, ints_of fun k => ?_⟩, rfl⟩
      rw [hc2 k k.2]
      refine Eq.trans ?_ (congrFun c2 k)
      show _ = (Mldsa.centre1 (Mldsa.rq lg))[k.val]
      rw [Mldsa.centre1, Vector.getElem_map, Mldsa.rq, Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (c1 k k.2)]
    · rename_i c0
      refine (spec_ok _).2 ⟨_, ⟨hct, ints_of fun k => ?_⟩, rfl⟩
      rw [n3 k k.2, ball_eq, show 248 = 128 + 120 by rfl, ball_done _ _ _ (by scalar_tac)]
  · intro it it' x e; simp [steer.challenges_loop0.body, e]

end Ch

end Refine.Pingo
