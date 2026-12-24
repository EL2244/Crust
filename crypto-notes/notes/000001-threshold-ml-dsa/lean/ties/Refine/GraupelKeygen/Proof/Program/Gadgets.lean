import Refine.GraupelKeygen.Proof.Program.GadgetsTrits
import Refine.GraupelKeygen.Proof.Program.GadgetsCompare
/-! # Signs, bits and numbers -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog Layout
open Refine.MoulinUnaided.Wire (Abort)
variable {R : Prog.Run} {p p' p'' : program.Program} {ls ms ms' : List Line} {l : Line} {h c d d' n : ℕ}
  {u v r r' : program.Wires} {X Y : ℕ → Val} {a b : ℕ → ℕ}
variable {m : gadgets.Masks} {used : ℕ} {C : gadgets.Comparisons} {xs : List (List (Val × Val))} {rdy : Prop} {t : gadgets.Trits}
open Gad
variable [graupel_keygen.Ext]
theorem numbers_all (g0 : Good R p) {width : Usize} (hw : 0 < width.val ∧ width.val ≤ 62) (a : Has R p u (n * width.val) X)
    (rdy : Rdys p u) (room : Room p ((n + 2) * (width.val + 1))) :
    gadgets.numbers p u width ⦃ y => Quiet R p y.2 ((n + 2) * (width.val + 1)) ∧ Rdys y.2 y.1 ∧
      Has R y.2 y.1 n fun i => ∑ j ∈ range width.val, (2 : Fp) ^ j • X (width.val * i + j) ⦄ := by
  have len := a.len
  have big : (n + 2) * (width.val + 1) = width.val * (n + 1) + (width.val + n + 1) + 1 := by ring
  unfold gadgets.numbers gadgets.numbers_loop
  refine spec_bind (len_spec _) fun i hi => ?_
  step as ⟨count, hcount⟩
  have cn : count.val = n := by rw [hcount, hi, len, Nat.mul_div_cancel _ hw.1]
  refine spec_bind (index_loop _ (fun k (y : program.Program × alloc.vec.Vec program.Input) =>
      Quiet R p y.1 (k * (n + 1)) ∧ y.2.val.length = k ∧ ∀ j < k,
        Has R y.1 y.2.val[j]!.wires n (fun i => X (width.val * i + j)) ∧ Scales R y.1 y.2.val[j]!.factor 0 n (fun _ => 2 ^ j) ∧
          Rdys y.1 y.2.val[j]!.wires)
    (fun y => Quiet R p y.1 (width.val * (n + 1)) ∧ y.2.val.length = width.val ∧ ∀ j < width.val,
        Has R y.1 y.2.val[j]!.wires n (fun i => X (width.val * i + j)) ∧ Scales R y.1 y.2.val[j]!.factor 0 n (fun _ => 2 ^ j) ∧
          Rdys y.1 y.2.val[j]!.wires) _ _ _ (by simp)
    ⟨by simpa using Prog.Step.refl g0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_) ?_
  · rintro j it it' ⟨q, v⟩ hj e ⟨go, lv, hv⟩
    dsimp only at go lv hv
    have le : (j.val + 1) * (n + 1) ≤ width.val * (n + 1) := Nat.mul_le_mul_right _ hj
    have a' := a.mono go.toLater
    have inside (t) (ht : t < n) : j.val + width.val * t < n * width.val := by nlinarith
    simp only [gadgets.numbers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (stride_spec go.good a'.valid (fun pos => by rw [len, cn]; exact inside _ (by omega))
      (quiet_room go room (by rw [cn]; nlinarith))) fun ⟨w, q'⟩ ⟨g, b⟩ => ?_
    rw [cn] at g b
    step as ⟨z, hz⟩
    refine spec_bind (fp_from_i64 z) fun f hf => ?_
    refine spec_bind (factor_number R q' 0 n hf) fun f' hf' => ?_
    refine spec_bind (alloc.vec.Vec.push_spec v _ (below_max (by omega)))
      fun v' e' => spec.ret ⟨_, rfl, ?_, ?_, fun t ht => ?_⟩
    · exact quiet_then go g (by nlinarith)
    · simp [e', lv]
    dsimp only
    by_cases et : t = j.val
    · subst et
      rw [show v'.val[j.val]! = ⟨w, f'⟩ by rw [e', ← lv]; simp]
      have z2 : (z.val : Fp) = 2 ^ j.val := by
        have : z.val = 2 ^ j.val := by
          have : (2 : ℤ) ^ j.val < 2 ^ 62 := pow_lt_pow_right₀ (by norm_num) (by omega)
          rw [hz, Int.shiftLeft_eq, one_mul, Int.bmod_eq_of_le] <;> simp only [I64.size, I64.numBits, IScalarTy.I64_numBits_eq] <;>
            have := pow_pos (show (0 : ℤ) < 2 by norm_num) j.val <;> omega
        rw [this]; push_cast; rfl
      refine ⟨b.has fun t ht => ?_, z2 ▸ hf', fun t ht => ?_⟩
      · rw [g.den _ (a'.valid.below _ (len ▸ inside t ht)), a'.den _ (inside t ht), Nat.add_comm]
      · rw [b.len] at ht
        rw [b.wire t ht]
        exact g.rdy _ (a'.valid.below _ (len ▸ inside t ht)) ((rdy.mono a.valid go.toLater) _ (len ▸ inside t ht))
    · rw [e', prefix_get (List.prefix_append _ _) (by omega)]
      obtain ⟨m, sc, r⟩ := hv t (by omega)
      exact ⟨m.mono g.toLater, sc.mono g.toLater le_rfl, r.mono m.valid g.toLater⟩
  · rintro it it' ⟨q, v⟩ e hv
    simp only [gadgets.numbers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hv⟩
  rintro ⟨q, v⟩ ⟨go, lv, hv⟩
  simp only [Std.uncurry_apply_pair]
  dsimp only at go lv hv
  rw [← deref_val v] at lv hv
  refine spec_mono (lanes_spec go.good (inputs := v.deref) lv hw.1 (Nat.zero_le _) (fun j hj => ⟨(hv j hj).1, (hv j hj).2.1⟩)
    (quiet_room go room (by omega)))
    fun y ⟨go', m, _, _, r⟩ => ⟨quiet_then go go' (by omega), r (Nat.zero_le _) fun j hj => (hv j hj).2.2, m⟩
theorem numbers_spec (g : Good R p) (a : Has R p u 44 X) (rdy : Rdys p u) {width : Usize} (hw : width.val = 44) (room : Room p (2 ^ 8)) :
    gadgets.numbers p u width ⦃ y => Quiet R p y.2 (2 ^ 8) ∧ Rdys y.2 y.1 ∧
      Has R y.2 y.1 1 fun _ => ∑ j ∈ range 44, (2 : Fp) ^ j • X j ⦄ := by
  refine spec_mono (numbers_all (n := 1) (X := X) g (by omega) (by rwa [hw]) rdy (room_le room (by rw [hw]; norm_num)))
    fun y ⟨q, r, b⟩ => ⟨quiet_le q (by rw [hw]; norm_num), r, b.congr fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  simp only [hw, Nat.mul_zero, Nat.zero_add]
variable (s : St R p ls h c)
include s
theorem roots_spec (hu : At p u n a) (src : ∀ i < n, Source (a i)) (sound : Bool) (hc : c + n < 2 ^ 31) :
    graupel_keygen.program.inverse_roots p u sound ⦃ y => Go R p y.2.1 ls [] h c n ∧
      Holds y.2.1 y.1 n (fun i => invRoot (sq R.vals (a i))) ∧ (y.2.2 = true ↔ sound = true ∧ ∀ i < n, Sq (sq R.vals (a i))) ⦄ := by
  unfold graupel_keygen.program.inverse_roots graupel_keygen.program.inverse_roots_loop0 graupel_keygen.program.inverse_roots_loop1
  have len := hu.len
  have f := s.good.toFormed
  have small : n < 2 ^ 31 := by omega
  refine spec_bind (len_spec _) fun i hi => spec_bind (len_spec _) fun j hj => ?_
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U64) => Fps v.val k fun i => sq R.vals (a i))
    (fun y : program.Program × alloc.vec.Vec U64 => y.1 = p ∧ Fps y.2.val n fun i => sq R.vals (a i)) _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ (fun i it it' v hi e hv => ?_) fun it it' v e hv => ?_) ?_
  · rw [hj, len] at hi
    simp only [graupel_keygen.program.inverse_roots_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    refine spec_bind (at_spec f hu.valid (len ▸ hi)) fun w ⟨hw, _⟩ => ?_
    have ex : (UScalar.cast .Usize w).val = a i := by rw [castSize, hw, hu.wire i hi]
    refine spec_bind (opened_square s (x := UScalar.cast .Usize w) (ex ▸ src i hi)) fun q hq => ?_
    refine spec_bind hq fun y hy => ?_
    rw [ex] at hy
    refine spec_bind (alloc.vec.Vec.push_spec v y (by have := hv.1; scalar_tac)) fun v' e' => ?_
    exact spec.ret ⟨_, rfl, e' ▸ hv.push hy⟩
  · simp only [graupel_keygen.program.inverse_roots_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, rfl, by rwa [hj, len] at hv⟩
  rintro ⟨_, sqs⟩ ⟨rfl, hsq⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (inverse_roots_spec (s := sqs.deref) (deref_val sqs ▸ hsq)) fun inv hinv => ?_
  refine spec_bind (index_loop _ (fun k (b : Bool) => b = true ↔ sound = true ∧ ∀ i < k, Sq (sq R.vals (a i)))
    (fun b : Bool => b = true ↔ sound = true ∧ ∀ i < n, Sq (sq R.vals (a i))) _ _ _ (by simp) (by simp)
    (fun i it it' b hi e hb => ?_) fun it it' b e hb => ?_) fun b hb => ?_
  · have lt : i.val < n := hinv.1 ▸ hi
    simp only [graupel_keygen.program.inverse_roots_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs with hs
    · refine spec_bind (vec_read _ hi) fun y ey => ?_
      rw [ne_of_eq moulin_core.field.Fp.Insts.CoreCmpPartialEqFp (c := decide _) rfl, bind_tc_ok]
      refine spec.ret ⟨_, rfl, ?_⟩
      have w : Word y (invRoot (sq R.vals (a i))) := ey ▸ hinv.2 i lt
      have z : y = moulin_core.field.Fp.ZERO ↔ ¬ Sq (sq R.vals (a i)) := by
        rw [UScalar.eq_equiv, w, fp_zero, (ZMod.val_injective _).eq_iff, invRoot]
        split_ifs with q
        · exact iff_of_false (inv_ne_zero (root_ne q)) (not_not.2 q)
        · exact iff_of_true rfl q
      simp only [Nat.forall_lt_succ_right, Bool.not_eq_true', decide_eq_false_iff_not, z, not_not, ← and_assoc, ← hb, hs, true_and]
    · exact spec.ret ⟨_, rfl, iff_of_false nofun fun h => hs (hb.2 ⟨h.1, fun j hj => h.2 j (by omega)⟩)⟩
  · simp only [graupel_keygen.program.inverse_roots_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, by rwa [show inv.len.val = n from hinv.1] at hb⟩
  refine spec_bind (store_spec s.good (s := inv.deref) (deref_val inv ▸ hinv) (s.room hc)) fun ⟨k, q⟩ ⟨g, hk⟩ => ?_
  exact spec.ret ⟨s.quiet g, hk, hb⟩
theorem signs_new (hu : At p u n a) (src : ∀ i < n, Source (a i)) (sound : Bool) (hc : c + n < 2 ^ 31) :
    gadgets.Signs.new p u sound ⦃ y => Go R p y.2.1 ls [] h c n ∧ At y.2.1 y.1.a n a ∧
      Holds y.2.1 y.1.inverses n (fun i => invRoot (sq R.vals (a i))) ∧
      (y.2.2 = true ↔ sound = true ∧ ∀ i < n, Sq (sq R.vals (a i))) ⦄ := by
  unfold gadgets.Signs.new gadgets.Signs.new_loop0 gadgets.Signs.new_loop1
  have len := hu.len
  have f := s.good.toFormed
  have small : n < 2 ^ 31 := by omega
  refine spec_bind (len_spec _) fun i hi => spec_bind (len_spec _) fun j hj => ?_
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec U64) => Fps v.val k fun i => sq R.vals (a i))
    (fun y : program.Program × alloc.vec.Vec U64 => y.1 = p ∧ Fps y.2.val n fun i => sq R.vals (a i)) _ _ _ (by simp)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩ (fun i it it' v hi e hv => ?_) fun it it' v e hv => ?_) ?_
  · rw [hj, len] at hi
    simp only [gadgets.Signs.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    refine spec_bind (at_spec f hu.valid (len ▸ hi)) fun w ⟨hw, _⟩ => ?_
    have ex : (UScalar.cast .Usize w).val = a i := by rw [castSize, hw, hu.wire i hi]
    refine spec_bind (opened_square s (x := UScalar.cast .Usize w) (ex ▸ src i hi)) fun q hq => ?_
    refine spec_bind hq fun y hy => ?_
    rw [ex] at hy
    refine spec_bind (alloc.vec.Vec.push_spec v y (by have := hv.1; scalar_tac)) fun v' e' => ?_
    exact spec.ret ⟨_, rfl, e' ▸ hv.push hy⟩
  · simp only [gadgets.Signs.new_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, rfl, by rwa [hj, len] at hv⟩
  rintro ⟨_, sqs⟩ ⟨rfl, hsq⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (inverse_roots_spec (s := sqs.deref) (deref_val sqs ▸ hsq)) fun inv hinv => ?_
  refine spec_bind (index_loop _ (fun k (b : Bool) => b = true ↔ sound = true ∧ ∀ i < k, Sq (sq R.vals (a i)))
    (fun b : Bool => b = true ↔ sound = true ∧ ∀ i < n, Sq (sq R.vals (a i))) _ _ _ (by simp) (by simp)
    (fun i it it' b hi e hb => ?_) fun it it' b e hb => ?_) fun b hb => ?_
  · have lt : i.val < n := hinv.1 ▸ hi
    simp only [gadgets.Signs.new_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split_ifs with hs
    · refine spec_bind (vec_read _ hi) fun y ey => ?_
      rw [ne_of_eq moulin_core.field.Fp.Insts.CoreCmpPartialEqFp (c := decide _) rfl, bind_tc_ok]
      refine spec.ret ⟨_, rfl, ?_⟩
      have w : Word y (invRoot (sq R.vals (a i))) := ey ▸ hinv.2 i lt
      have z : y = moulin_core.field.Fp.ZERO ↔ ¬ Sq (sq R.vals (a i)) := by
        rw [UScalar.eq_equiv, w, fp_zero, (ZMod.val_injective _).eq_iff, invRoot]
        split_ifs with q
        · exact iff_of_false (inv_ne_zero (root_ne q)) (not_not.2 q)
        · exact iff_of_true rfl q
      simp only [Nat.forall_lt_succ_right, Bool.not_eq_true', decide_eq_false_iff_not, z, not_not, ← and_assoc, ← hb, hs, true_and]
    · exact spec.ret ⟨_, rfl, iff_of_false nofun fun h => hs (hb.2 ⟨h.1, fun j hj => h.2 j (by omega)⟩)⟩
  · simp only [gadgets.Signs.new_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, by rwa [show inv.len.val = n from hinv.1] at hb⟩
  refine spec_bind (store_spec s.good (s := inv.deref) (deref_val inv ▸ hinv) (s.room hc)) fun ⟨k, q⟩ ⟨g, hk⟩ => ?_
  exact spec.ret ⟨s.quiet g, hu.mono g.toLater, hk, hb⟩
theorem signs_bits {g : gadgets.Signs} {x : ℕ → Fp} (hu : At p g.a n a) (src : ∀ i < n, Source (a i)) (hx : Holds p g.inverses n x)
    (hc : c + (n + 3) < 2 ^ 31) : g.bits p ⦃ y => Go R p y.2 ls [] h c (n + 3) ∧ Rdys y.2 y.1 ∧ InRow y.1 ∧
      Has R y.2 y.1 n fun i => (2 : Fp)⁻¹ • (unit + x i • cell (a i)) ⦄ := by
  have len := hu.len
  have f := s.good.toFormed
  have small : n < 2 ^ 31 := by omega
  obtain ⟨m, rdy⟩ := s.base hu fun i hi => by have := (meets_source (src i hi)).2; unfold Layout.one; omega
  unfold gadgets.Signs.bits gadgets.Signs.times
  refine spec_bind (len_spec _) fun i hi => ?_
  refine spec_bind (ones_spec f (by omega)) fun o ⟨ho, ro⟩ => ?_
  refine spec_bind half_spec fun y hy => ?_
  refine spec_bind (factor_number R p 0 n hy) fun y hy => ?_
  refine spec_bind half_spec fun x' hx' => ?_
  refine spec_bind (Pₘ := fun z => z.wires = g.a ∧ Scales R p z.factor 0 n fun i => 2⁻¹ * x i)
    (spec_bind (factor_stored R 0 hx' hx) fun z hz => (spec_ok _).2 ⟨rfl, hz⟩) fun z ⟨e, hz⟩ => ?_
  rw [hi, len] at ho
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (lanes_spec s.good (m := 2) (n := n) (top := 0) rfl (by omega)
    (F := fun j i => if j = 0 then 2⁻¹ else 2⁻¹ * x i)
    (Y := fun j i => if j = 0 then Prog.unit p else cell (a i)) (Nat.zero_le _) (fun j hj => ?_)
    (s.room (by omega))) fun w ⟨q, b, r1, r2, r⟩ => ⟨(s.quiet q).weaken (by omega), r (Nat.zero_le _) fun j hj => ?_, ⟨r1, r2⟩,
      b.congr fun i _ => ?_⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ⟨ho, hy⟩
    · exact ⟨e ▸ m, hz⟩
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ro
    · exact e ▸ rdy
  · simp only [sum_range_succ, sum_range_zero, zero_add, if_true, one_ne_zero, if_false, s.unit, smul_add, mul_smul]
theorem bits_spec (hu : At p u n a) (src : ∀ i < n, Source (a i)) (sound : Bool) (hc : c + (2 * n + 3) < 2 ^ 31) :
    gadgets.bits p u sound ⦃ y => Go R p y.2.1 ls [] h c (2 * n + 3) ∧ Rdys y.2.1 y.1 ∧ InRow y.1 ∧
      (y.2.2 = true ↔ sound = true ∧ ∀ i < n, Sq (sq R.vals (a i))) ∧ (∃ Z, Has R y.2.1 y.1 n Z) ∧
      ((∀ i < n, Sq (sq R.vals (a i))) → Has R y.2.1 y.1 n fun i => bit R.vals (a i)) ⦄ := by
  unfold gadgets.bits
  refine spec_bind (signs_new s hu src sound (by omega)) fun ⟨g, q, b⟩ ⟨go, hg, hx, hb⟩ => ?_
  refine spec_bind (signs_bits go.st0 hg src hx (by omega)) fun ⟨w, q'⟩ ⟨go', r, row, m⟩ => ?_
  refine spec.ret ⟨goOf0 (go.later.trans go'.later) go'.st0 (by omega), r, row, hb, ⟨_, m⟩, fun sq => m.congr fun i hi => ?_⟩
  rw [invRoot, if_pos (sq i hi)]; rfl
theorem bit_pairs_spec {e : ℕ} (hp : ls ++ [.pairs e] <+: order) (hu : Has R p u 44 (bitOf R.vals e)) (rdy : Rdys p u) (row : InRow u)
    (hv : At p v 22 fun i => free ((Line.pairs e).blind + i)) (hc : c + 2 ^ 8 < 2 ^ 31) :
    gadgets.bit_pairs p u v ⦃ y => Go R p y.2 ls [.pairs e] h c (2 ^ 8) ∧ Has R y.2 y.1 22 (pair R.vals e) ⦄ := by
  have f := s.good.toFormed
  have len := hu.len
  unfold gadgets.bit_pairs
  refine spec_bind (len_spec _) fun i hi => ?_
  refine spec_bind (slice_spec f hu.valid (s := 1#usize) (by simp; omega) hi.le) fun w ⟨b, l1, l2⟩ => ?_
  refine spec_bind (every_other_spec f b.valid (l1 ▸ row.1) (l2 ▸ row.2.le)) fun w1 b1 => ?_
  refine spec_bind (every_other_spec f hu.valid row.1 row.2.le) fun w2 b2 => ?_
  have e1 : (w.len.val + 1) / 2 = 22 := by rw [b.len, hi]; simp; omega
  have e2 : (u.len.val + 1) / 2 = 22 := by omega
  rw [e1] at b1; rw [e2] at b2
  have at1 (j) (hj : j < 22) : wireAt p w (2 * j) = wireAt p u (2 * j + 1) := by
    rw [b.wire _ (by rw [hi]; simp; omega)]; simp [Nat.add_comm]
  refine spec_mono (and_line s hp (l := .pairs e) rfl (X := fun j => bitOf R.vals e (2 * j + 1)) (Y := fun j => bitOf R.vals e (2 * j))
    (b1.has fun j hj => by rw [at1 j hj, hu.den _ (by omega)])
    (b2.has fun j hj => by rw [hu.den _ (by omega)])
    (fun j hj => by rw [b1.len] at hj; rw [b1.wire j hj, at1 j hj]; exact rdy _ (by omega))
    (fun j hj => by rw [b2.len] at hj; rw [b2.wire j hj]; exact rdy _ (by omega))
    (fun _ _ => rfl) hv (by simp only [Line.len]; omega)) fun y ⟨go, m⟩ => ⟨go.weaken (by simp [Line.len]), m⟩
end Refine.GraupelKeygen.Program
