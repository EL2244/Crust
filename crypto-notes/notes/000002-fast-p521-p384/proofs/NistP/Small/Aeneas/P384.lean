import NistP.Small.Aeneas.P384.Rows
import NistP.Small.Aeneas.P384.Fold
/-! # p384.rs -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp
set_option exponentiation.threshold 1000
namespace F384
local notation "p" => params384.p

theorem p_pos : 0 < p := by rw [p_eq]; norm_num
theorem rep_mod {c} {a : Six} {n u} (h : num a.val = n % p) (e : (n : ZMod p) = u) : format384.rep c (wl a.val) u :=
  (rep_iff ..).2 ⟨h ▸ Nat.mod_lt _ p_pos, by rw [h, ZMod.natCast_mod, e]⟩
theorem six (a : Six) : a.val.take 6 = a.val := List.take_of_length_le (by simp)

theorem mul_spec (x y : Six) : p384.P384.Insts.FastpWordsElement6.mul x y ⦃ r => num r.val = num x.val * num y.val % p ⦄ := by
  unfold p384.P384.Insts.FastpWordsElement6.mul
  step*
  rw [r_post, ← a_post]; simp [below, upto]

theorem sqr_spec (x : Six) : p384.P384.Insts.FastpWordsElement6.sqr x ⦃ r => num r.val = num x.val * num x.val % p ⦄ := by
  unfold p384.P384.Insts.FastpWordsElement6.sqr
  step*
  apply spec_bind (array_spec _ _ _ _ _ (fun j v => v.val = z x.val (j / 2) * z x.val (j / 2) / 2 ^ (64 * (j % 2)) % 2 ^ 64) (by simp [core.default.DefaultU64]) ?_)
  · intro d hd
    replace hd : ∀ j < 12, z d.val j = z x.val (j / 2) * z x.val (j / 2) / 2 ^ (64 * (j % 2)) % 2 ^ 64 := hd
    have sq (i) (h : i < 6) : z d.val (2 * i) + 2 ^ 64 * z d.val (2 * i + 1) = z x.val i * z x.val i := by
      have := Nat.mul_lt_mul'' (z_lt x.val i) (z_lt x.val i)
      rw [hd _ (by omega), hd _ (by omega), show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega, show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega]
      omega
    step*
    have e : 2 * num t.val + num d.val = num x.val * num x.val := by
      have s0 := sq 0 (by omega); have s1 := sq 1 (by omega); have s2 := sq 2 (by omega); have s3 := sq 3 (by omega); have s4 := sq 4 (by omega); have s5 := sq 5 (by omega)
      rw [num_all d]; rw [num_all x] at t_post ⊢
      simp only [below, upto, if_true, show (12#usize : Usize).val = 12 from rfl, show (6#usize : Usize).val = 6 from rfl, Nat.reduceAdd, Nat.reduceMul] at t_post s0 s1 s2 s3 s4 s5 ⊢
      zify at t_post s0 s1 s2 s3 s4 s5 ⊢
      linear_combination 2 * t_post + s0 + 2 ^ 128 * s1 + 2 ^ 256 * s2 + 2 ^ 384 * s3 + 2 ^ 512 * s4 + 2 ^ 640 * s5
    have := Nat.mul_lt_mul'' (num_lt x.val) (num_lt x.val)
    have tw (a : Std.Array U64 12#usize) : a.val.take 12 = a.val := List.take_of_length_le (by simp)
    simp only [s_post, s1_post, s2_post, s3_post, Array.val_to_slice, tw, Array.property, show (6#usize : Usize).val = 6 from rfl] at t1_post1 a_post1 this
    have : c.val = 0 := by omega
    rw [r_post, show num a.val = num x.val * num x.val by omega]
  · intro i hi
    simp only [p384.ElementP3846.sqr.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    step as ⟨k, hk⟩; step as ⟨u, hu⟩; step as ⟨u', hu'⟩; step as ⟨v, hv⟩; step as ⟨v', hv'⟩
    have b : u'.val * v'.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
    step*
    rw [UScalar.cast_val_eq, i8_post, i5_post, i7_post, i6_post, ← hk, ← hu, show u'.val = u.val by scalar_tac, show v'.val = u.val by scalar_tac, Nat.shiftRight_eq_div_pow]; rfl

theorem add_spec (x y : Six) (hx : num x.val < p) (hy : num y.val < p) : p384.P384.Insts.FastpWordsElement6.add x y ⦃ r => num r.val = (num x.val + num y.val) % p ⦄ := by
  have P : num p384.ElementP3846.add.P.val = p := by unfold p384.ElementP3846.add.P; decide +kernel
  unfold p384.P384.Insts.FastpWordsElement6.add
  step*
  all_goals
    have := num_lt t.val; have := num_lt t1.val
    simp only [s_post, s1_post, s2_post, s3_post, Array.val_to_slice, six, P, Array.property, show (6#usize : Usize).val = 6 from rfl, p_eq] at *
    have m := i_post ▸ mask_val _ _ (show top.val ≤ c.val by omega) t1_post
  · split at m <;> simp [m]
  · rw [s4_post, Array.val_to_slice, ← num_upto _ _ (by simp), six] at r_post
    split at m <;> split at r_post <;> omega

theorem sub_spec (x y : Six) (hx : num x.val < p) (hy : num y.val < p) : p384.P384.Insts.FastpWordsElement6.sub x y ⦃ r => num r.val = (num x.val + (p - num y.val)) % p ⦄ := by
  unfold p384.P384.Insts.FastpWordsElement6.sub core.num.U64.wrapping_neg
  step*
  all_goals have m : (U64.wrapping_sub 0#u64 c).val = _ := mask_val 0#u64 c (Nat.zero_le _) t_post
  · split at m <;> simp [m]
  · have := num_lt t.val
    rw [s2_post, Array.val_to_slice, ← num_upto _ _ (by simp)] at r_post
    simp only [s_post, s1_post, Array.val_to_slice, six, Array.property, show (6#usize : Usize).val = 6 from rfl, show (0#u64 : U64).val = 0 from rfl, p_eq] at *
    split at m <;> split at r_post <;> omega

theorem set_spec (w : Nine) (h : num w.val < p) : p384.P384.Insts.FastpWordsElement6.set w ⦃ r => num r.val = num w.val ⦄ := by
  apply spec_mono (array_spec _ _ _ _ _ (fun j v => v.val = z w.val j) (by simp [core.default.DefaultU64]) fun i hi => index_z w i (by scalar_tac))
  intro r (hr : ∀ j < 6, z r.val j = z w.val j)
  rw [num_all r, num_all w] at *
  simp only [upto, show (9#usize : Usize).val = 9 from rfl, show (6#usize : Usize).val = 6 from rfl, p_eq, Nat.reduceMul] at h ⊢
  simp (disch := omega) only [hr]
  omega

theorem get_spec (x : Six) : p384.P384.Insts.FastpWordsElement6.get x ⦃ r => num r.val = num x.val ⦄ := by
  apply spec_mono (array_spec _ _ _ _ _ (fun j v => v.val = if j < 6 then z x.val j else 0) (by simp [core.default.DefaultU64]) fun i hi => ?_)
  · intro r (hr : ∀ j < 9, z r.val j = if j < 6 then z x.val j else 0)
    rw [num_all r, num_all x]
    simp only [upto, show (9#usize : Usize).val = 9 from rfl, show (6#usize : Usize).val = 6 from rfl]
    simp (disch := omega) only [hr]
    simp
  · simp only [p384.ElementP3846.get.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    split
    · rw [if_pos (by scalar_tac)]; exact index_z x i (by scalar_tac)
    · rw [if_neg (by scalar_tac)]; simp

theorem masked {a x : Six} {on : Prop} [Decidable on] (h : ∀ j < 6, z a.val j = if on then z x.val j else 0) : num a.val = if on then num x.val else 0 := by
  rw [num_all a, num_all x]
  simp only [upto, show (6#usize : Usize).val = 6 from rfl]
  simp (disch := omega) only [h]
  split <;> simp

theorem and_mask (x m : U64) (h : m.val = 0 ∨ m.val = ones) : (x &&& m).val = if m.val = 0 then 0 else x.val := by
  rw [UScalar.val_and]
  rcases h with h | h <;> rw [h]
  · simp
  · rw [if_neg (by decide), ones, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt (z_lt [x] 0)

theorem negate_spec (x : Six) (mask : U64) (h : mask.val = 0 ∨ mask.val = ones) (hx : num x.val < p) :
    p384.P384.Insts.FastpWordsEntry6.negate x mask ⦃ r => num r.val = (if mask.val = 0 then num x.val else p - num x.val) % p ⦄ := by
  unfold p384.P384.Insts.FastpWordsEntry6.negate
  apply spec_bind (array_spec _ _ _ _ _ (fun j v => v.val = if mask.val = 0 then z x.val j else 0) (by simp [core.default.DefaultU64]) fun i hi => ?_)
  · intro a ha
    apply spec_bind (array_spec _ _ _ _ _ (fun j v => v.val = if mask.val ≠ 0 then z x.val j else 0) (by simp [core.default.DefaultU64]) fun i hi => ?_)
    · intro b hb
      have ea := masked ha; have eb := masked hb
      apply spec_mono (sub_spec a b (by split at ea <;> have := p_pos <;> omega) (by split at eb <;> have := p_pos <;> omega))
      intro r hr
      rw [hr, ea, eb]; by_cases c : mask.val = 0 <;> simp [c]
    · simp only [p384.EntryP3846.negate.closure_1.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
      step*
      rw [and_mask _ _ h, i1_post]; split <;> simp [*]
  · simp only [p384.EntryP3846.negate.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    step*
    have n : i2.val = ones - mask.val := by rw [i2_post]; exact BitVec.toNat_not
    have o : ones ≠ 0 := by decide
    rw [and_mask _ _ (by omega), i1_post]; split <;> split <;> first | rfl | omega

end F384
open F384

theorem arith384 : Arith p384.P384.Insts.FastpWordsElement6 format384 where
  rises _ _ _ _ _ h := h
  zero := by simpa [wl] using (rep_iff 0 (.repeat 6#usize 0#u64) 0).2 (by simp [List.replicate, p_pos])
  mul a b u v h k := spec_mono (F384.mul_spec a b) fun _ e => rep_mod e (by rw [Nat.cast_mul, ((rep_iff ..).1 h).2, ((rep_iff ..).1 k).2])
  sqr a u h := spec_mono (sqr_spec a) fun _ e => rep_mod e (by rw [Nat.cast_mul, ((rep_iff ..).1 h).2])
  add a b _ _ u v _ _ _ h k := spec_mono (F384.add_spec a b ((rep_iff ..).1 h).1 ((rep_iff ..).1 k).1) fun _ e =>
    rep_mod e (by rw [Nat.cast_add, ((rep_iff ..).1 h).2, ((rep_iff ..).1 k).2])
  sub a b u v h k := spec_mono (F384.sub_spec a b ((rep_iff ..).1 h).1 ((rep_iff ..).1 k).1) fun _ e =>
    rep_mod e (by rw [Nat.cast_add, Nat.cast_sub ((rep_iff ..).1 k).1.le, ((rep_iff ..).1 h).2, ((rep_iff ..).1 k).2, ZMod.natCast_self]; ring)
  set w h := spec_mono (set_spec w h) fun _ e => (rep_iff ..).2 ⟨e ▸ h, by rw [e]⟩
  get a u h := spec_mono (get_spec a) fun _ e => by rw [e, ← ((rep_iff ..).1 h).2, ZMod.val_cast_of_lt ((rep_iff ..).1 h).1]
  negate a mask u m h := spec_mono (negate_spec a mask m ((rep_iff ..).1 h).1) fun _ e => rep_mod e (by
    split
    · exact ((rep_iff ..).1 h).2
    · rw [Nat.cast_sub ((rep_iff ..).1 h).1.le, ((rep_iff ..).1 h).2, ZMod.natCast_self, zero_sub])
  canonical a u h := (spec_ok _).2 h

end NistP.Small.Aeneas
