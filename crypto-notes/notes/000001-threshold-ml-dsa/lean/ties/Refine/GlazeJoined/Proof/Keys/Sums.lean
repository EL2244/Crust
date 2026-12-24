import Refine.GlazeJoined.Proof.Keys.Check
import Refine.GlazeJoined.Proof.Keys.Image
import Refine.GlazeJoined.Proof.Nonce.Build
/-! # The test that the shares add up to the key -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff)
open Common (Fq q)
open Fips204 (toRq modq)
open Mldsa (Poly AllRed rq vq ri vi)
open glaze.dealer (Member)

theorem ok_of {α : Type} {x : Result α} {c : α} (h : x ⦃ y => y = c ⦄) : x = ok c := by
  obtain ⟨_, e, rfl⟩ := spec_imp_exists h; exact e
theorem wrap (x : ℤ) (h : |x| < 2 ^ 63) : x.bmod (2 ^ 64) = x := by
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
theorem inverse_spec (d : I64) : keys.inverse_odd d ⦃ x => x.val = (fun x : ℤ => (x * (2 - (d.val * x).bmod (2 ^ 64)).bmod (2 ^ 64)).bmod (2 ^ 64))^[5] d.val ⦄ := by
  unfold keys.inverse_odd keys.inverse_odd_loop
  refine Glaze.Steer.signed_loop Glaze.Steer.steps32 _ (fun k (x : I64) => x.val =
    (fun x : ℤ => (x * (2 - (d.val * x).bmod (2 ^ 64)).bmod (2 ^ 64)).bmod (2 ^ 64))^[k] d.val) _ 5 _ rfl ?_ ?_ _ rfl d rfl
  · intro k i it it' x _ hk e hx
    simp only [keys.inverse_odd_loop.body, e, bind_tc_ok, lift]
    refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    rw [Function.iterate_succ_apply', ← hx, core.num.I64.wrapping_mul_val_eq, core.num.I64.wrapping_sub_val_eq, core.num.I64.wrapping_mul_val_eq]
    simp [I64.size, I64.numBits]
  · intro it it' x e hx
    simp only [keys.inverse_odd_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, rfl, hx⟩
theorem summed_spec (M : Slice Member) (j i : Usize) (hi : i.val < 256) (h25 : M.val.length ≤ 25)
    (hM : ∀ m ∈ M.val, j.val < m.share.val.length ∧ ∀ x ∈ m.share.val, ∀ v ∈ ip x, |v| ≤ 2 ^ 40 - 1) :
    keys.summed M j i ⦃ s => s.val = (M.val.map fun m => (ip m.share.val[j.val]!)[i.val]!).sum ∧ |s.val| ≤ 25 * 2 ^ 40 ⦄ := by
  unfold keys.summed keys.summed_loop
  refine index_loop _ (fun k (s : I64) => s.val = ((M.val.take k).map fun m => (ip m.share.val[j.val]!)[i.val]!).sum ∧ |s.val| ≤ k * 2 ^ 40)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' s hk e ⟨h1, h2⟩
    have hk : k.val < M.val.length := by simpa using hk
    obtain ⟨l, b⟩ := hM _ (List.getElem_mem hk)
    simp only [keys.summed_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index]
    step as ⟨m, em⟩
    subst em
    step with Glaze.Comb.vec_read M.val[k.val].share j l as ⟨a, ea⟩
    step with read_spec a i hi as ⟨x, ex⟩
    have := rows_all.1 b j l i hi
    rw [← ea, ← ex, abs_le] at this
    rw [abs_le] at h2
    have e : (core.num.I64.wrapping_add s x).val = s.val + x.val := by rw [core.num.I64.wrapping_add_val_eq]; exact wrap (s.val + x.val) (by rw [abs_lt]; omega)
    refine ⟨_, rfl, ?_, by rw [e, abs_le]; push_cast; omega⟩
    rw [e, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, ← h1, ex, ea, ← ip_get! _ _ hi]; simp
  · rintro it it' s e ⟨h1, h2⟩
    simp only [keys.summed_loop.body, e, bind_tc_ok]
    simp only [Slice.len_val, List.take_length] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2.trans (by change (M.val.length : ℤ) * _ ≤ _; omega)⟩
/-- A short quotient modulo 2^64 is the quotient over the integers. -/
theorem quotient {S D odd inv : ℤ} {t : ℕ} (hD : D = 2 ^ t * odd ∧ 0 < odd ∧ odd ≤ 2520 ∧ t ≤ 3) (hi : odd * inv % 2 ^ 64 = 1) (hS : |S| < 2 ^ 49) :
    let y := (S / 2 ^ t * inv).bmod (2 ^ 64)
    (S % 2 ^ t = 0 ∧ -2 ^ 13 ≤ y ∧ y < 2 ^ 13 ↔ S % D = 0 ∧ -2 ^ 13 ≤ S / D ∧ S / D < 2 ^ 13) ∧ (S % D = 0 → -2 ^ 13 ≤ S / D → S / D < 2 ^ 13 → y = S / D) := by
  obtain ⟨rfl, o0, o1, t3⟩ := hD
  intro y
  have p : (0 : ℤ) < 2 ^ t := by positivity
  have back (s : ℤ) (a : -2 ^ 13 ≤ s) (b : s < 2 ^ 13) : (2 ^ t * odd * s / 2 ^ t * inv).bmod (2 ^ 64) = s := by
    rw [mul_assoc, Int.mul_ediv_cancel_left _ p.ne', mul_right_comm, ← Int.bmod_mul_bmod, ← Int.emod_bmod (odd * inv), show ((2 ^ 64 : ℕ) : ℤ) = 2 ^ 64 by norm_num, hi]
    rw [show (1 : ℤ).bmod (2 ^ 64) = 1 by decide, one_mul]; exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  have two : S % (2 ^ t * odd) = 0 → -2 ^ 13 ≤ S / (2 ^ t * odd) → S / (2 ^ t * odd) < 2 ^ 13 → y = S / (2 ^ t * odd) := fun a b c => by
    obtain ⟨s, rfl⟩ := Int.dvd_of_emod_eq_zero a
    rw [Int.mul_ediv_cancel_left _ (by positivity)] at b c ⊢
    exact back s b c
  refine ⟨⟨fun ⟨a, b, c⟩ => ?_, fun ⟨a, b, c⟩ => ⟨?_, two a b c ▸ b, two a b c ▸ c⟩⟩, two⟩
  · obtain ⟨z, rfl⟩ := Int.dvd_of_emod_eq_zero a
    have ey : y = (z * inv).bmod (2 ^ 64) := by simp only [y]; rw [Int.mul_ediv_cancel_left _ p.ne']
    have dv : (2 ^ 64 : ℤ) ∣ odd * y - z := by
      have h1 : y ≡ z * inv [ZMOD 2 ^ 64] := by rw [ey]; exact Int.bmod_emod
      have h2 : odd * inv ≡ 1 [ZMOD 2 ^ 64] := hi
      have := (h1.mul_left odd).trans (show odd * (z * inv) ≡ z [ZMOD 2 ^ 64] by rw [mul_left_comm]; simpa using h2.mul_left z)
      exact this.symm.dvd
    have z1 : |z| < 2 ^ 49 := lt_of_le_of_lt (by rw [abs_mul, abs_of_pos p]; exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))) hS
    have e : odd * y - z = 0 := Int.eq_zero_of_abs_lt_dvd dv (by rw [abs_lt] at z1 ⊢; constructor <;> nlinarith)
    rw [show z = odd * y by omega, ← mul_assoc, Int.mul_emod_right, Int.mul_ediv_cancel_left _ (by positivity)]
    exact ⟨rfl, b, c⟩
  · exact Int.emod_eq_zero_of_dvd ((Dvd.intro _ rfl).trans (Int.dvd_of_emod_eq_zero a))
theorem low_bits (x m : I64) (t : ℕ) (ht : t ≤ 3) (hm : m.val = 2 ^ t - 1) : (IScalar.hcast .U64 (x &&& m)).val = 0 ↔ x.val % 2 ^ t = 0 := by
  have nat (y : I64) : (IScalar.hcast .U64 y).val = y.bv.toNat ∧ (y.bv.toNat : ℤ) = y.val % 2 ^ 64 := by
    have a : (IScalar.hcast .U64 y).val = y.bv.toNat := by
      show (y.bv.signExtend 64).toNat = _
      rw [show y.bv.signExtend 64 = y.bv from BitVec.signExtend_eq _]
    refine ⟨a, ?_⟩
    rw [← a, IScalar.hcast_val_eq]; simp only [UScalarTy.U64_numBits_eq]; omega
  have : m.bv.toNat = 2 ^ t - 1 := by have := (nat m).2; interval_cases t <;> omega
  rw [(nat _).1]
  change (x.bv &&& m.bv).toNat = 0 ↔ _
  rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
  have := (nat x).2
  interval_cases t <;> omega

variable (p : glaze.fips.Public) (u : Slice Ints) (M : Slice Member) (n : ℕ)
/-- The sum of the shares less D u_0, at a place. -/
def less (D : ℤ) (j i : ℕ) : ℤ := (M.val.map fun m => (ip m.share.val[j]!)[i]!).sum - D * if u.val = [] then 0 else (ip u.val[j]!)[i]!
def Quot (D : ℤ) (j i : ℕ) : Prop := less u M D j i % D = 0 ∧ -2 ^ 13 ≤ less u M D j i / D ∧ less u M D j i / D < 2 ^ 13
abbrev Sum := zeroize.Zeroizing (Vec Ints)
/-- The state after the rows below j and the places below i of row j. -/
def Upto (D : ℤ) (l j i : ℕ) (off : U64) (sq : Std.Array I64 2#usize) (s : Sum) : Prop := s.val.val.length = n ∧
  (off.val = 0 ↔ ∀ a < n, ∀ b < 256, 256 * a + b < 256 * j + i → Quot u M D a b) ∧
  (off.val = 0 → (∀ a < n, ∀ b < 256, 256 * a + b < 256 * j + i → ((s.val.val[a]!).val[b]!).val = less u M D a b / D) ∧
    ∀ c < 2, (sq.val[c]!).val = ∑ x ∈ range (256 * j + i) with (if x / 256 < l then 0 else 1) = c, (less u M D (x / 256) (x % 256) / D) ^ 2 ∧
      (sq.val[c]!).val ≤ ((256 * j + i : ℕ) : ℤ) * 2 ^ 26)
set_option maxHeartbeats 400000 in
theorem row_loop (bits : U32) (scale inv : I64) (twos : U32) (odd : ℤ) (j : Usize) (hj : j.val < n) (n15 : n ≤ 15) (b0 : bits.val = 0) (h25 : M.val.length ≤ 25)
    (hD : scale.val = 2 ^ twos.val * odd ∧ 0 < odd ∧ odd ≤ 2520 ∧ twos.val ≤ 3) (D2 : 0 < scale.val ∧ scale.val ≤ 2520) (hi : odd * inv.val % 2 ^ 64 = 1)
    (hu : u.val = [] ∨ u.val.length = n ∧ ∀ a ∈ u.val, Small 36 (ip a)) (hM : ∀ m ∈ M.val, m.share.val.length = n ∧ ∀ x ∈ m.share.val, ∀ v ∈ ip x, |v| ≤ 2 ^ 40 - 1)
    (off sq s) (h : Upto u M n scale.val (par (setOf p.format)).l j.val 0 off sq s) :
    keys.sums_to_loop0_loop0 ⟨0#usize, glaze.ring.N⟩ p u M bits scale off sq twos s inv j ⦃ p' off' sq' s' =>
      p' = p ∧ Upto u M n scale.val (par (setOf p.format)).l (j.val + 1) 0 off' sq' s' ⦄ := by
  have hN := N_val
  unfold keys.sums_to_loop0_loop0
  refine index_loop _ (fun i (x : U64 × Std.Array I64 2#usize × Sum) => Upto u M n scale.val (par (setOf p.format)).l j.val i x.1 x.2.1 x.2.2) _ _ _ _ (by simp) h ?_ ?_
  · rintro i it it' ⟨off, sq, s⟩ hi' e ⟨h1, h2, h3⟩
    have hi' : i.val < 256 := hN ▸ hi'
    dsimp only at h1 h2 h3
    simp only [keys.sums_to_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, uncurry_apply_pair]
    step with summed_spec M j i hi' h25 (fun m hm => ⟨(hM m hm).1 ▸ hj, (hM m hm).2⟩) as ⟨t, et, bt⟩
    step as ⟨d, ed⟩
    rw [b0, Int.shiftRight_zero] at ed
    refine spec_bind (Pₘ := fun c : I64 => c.val = (if u.val = [] then 0 else (ip u.val[j.val]!)[i.val]!) ∧ |c.val| < 2 ^ 36) ?_ fun c ⟨ec, bc⟩ => ?_
    · unfold keys.entry_of
      step as ⟨b, eb⟩
      by_cases z : u.val = []
      · rw [if_pos (by simp [eb, z]), if_pos z]; simp
      · obtain ⟨lu, su⟩ := hu.resolve_left z
        rw [if_neg (by simpa [eb] using z), if_neg z]
        step with slice_read u j (by omega) as ⟨a, ea⟩
        refine spec_mono (read_spec a i hi') fun x ex => ?_
        rw [ip_get! _ _ hi', ex, ea]; exact ⟨rfl, rows_all.1 su j (by omega) i hi'⟩
    have bm : |scale.val * c.val| ≤ 2520 * 2 ^ 36 := by rw [abs_mul, abs_of_pos D2.1]; exact mul_le_mul D2.2 bc.le (abs_nonneg _) (by norm_num)
    generalize ex : core.num.I64.wrapping_sub t (core.num.I64.wrapping_mul d c) = x
    have ex : x.val = less u M scale.val j.val i.val ∧ |x.val| < 2 ^ 49 := by
      rw [abs_le] at bm bt
      rw [← ex, core.num.I64.wrapping_sub_val_eq, core.num.I64.wrapping_mul_val_eq, ed, wrap (_ * _) (by rw [abs_lt]; omega), wrap _ (by rw [abs_lt]; omega), less, ← et, ← ec]
      exact ⟨rfl, by rw [abs_lt]; omega⟩
    obtain ⟨q1, q2⟩ := quotient hD hi ex.2
    have js : j.val < s.val.val.length := by omega
    step as ⟨a0, back, ea, eb⟩
    step as ⟨a1, e1⟩
    subst eb
    have js1 : j.val < (s.val.set j a1).val.length := by simpa using js
    have r1 := Glaze.Comb.vec_read _ j js1
    rw [Fast.vec_set_get _ _ _ js, if_pos rfl] at r1
    replace r1 := ok_of r1
    have g1 := read_spec a1 i hi'
    rw [e1, set_get a0 i x i hi', if_pos rfl, ← e1] at g1
    replace g1 := ok_of g1
    simp only [r1, g1, bind_tc_ok]
    step as ⟨w, ew⟩
    have ew : w.val = 2 ^ twos.val := by rw [ew, Int.shiftLeft_eq, one_mul, show I64.size = 2 ^ 64 by simp [I64.size, I64.numBits]]; exact wrap _ (by have := hD.2.2.2; interval_cases twos.val <;> norm_num)
    have : 1 ≤ w.val := by rw [ew]; exact one_le_pow₀ (by norm_num)
    step as ⟨m, em⟩
    step as ⟨z, ez⟩
    generalize ey : core.num.I64.wrapping_mul z inv = y
    have ey : y.val = (x.val / 2 ^ twos.val * inv.val).bmod (2 ^ 64) := by
      rw [← ey, core.num.I64.wrapping_mul_val_eq, ez, Int.shiftRight_eq_div_pow]; simp [I64.size, I64.numBits]
    rw [← ey, ex.1] at q1 q2
    step as ⟨a4, back, ea4, eb⟩
    step as ⟨a5, e5⟩
    subst eb
    have r2 := Glaze.Comb.vec_read ((s.val.set j a1).set j a5) j (by simpa using js)
    rw [Fast.vec_set_get _ _ _ js1, if_pos rfl] at r2
    replace r2 := ok_of r2
    have g2 := read_spec a5 i hi'
    rw [e5, set_get a4 i y i hi', if_pos rfl, ← e5] at g2
    replace g2 := ok_of g2
    simp only [r2, g2, bind_tc_ok]
    step as ⟨k, ek⟩
    have ek : k.val = 2 ^ 13 := by rw [ek]; simp only [I64.size, I64.numBits]; decide
    step as ⟨v, ev⟩
    have fv : v.val = 0 ↔ -2 ^ 13 ≤ y.val ∧ y.val < 2 ^ 13 := by
      have b := y.hBounds
      have : ((IScalar.hcast .U64 (core.num.I64.wrapping_add y k)).val : ℤ) = (y.val + k.val) % 2 ^ 64 := by
        rw [IScalar.hcast_val_eq, core.num.I64.wrapping_add_val_eq]
        simp only [UScalarTy.U64_numBits_eq, I64.size, I64.numBits, IScalarTy.I64_numBits_eq, Int.bmod_def]; omega
      rw [ev, Nat.shiftRight_eq_div_pow]; simp at b; omega
    step as ⟨l, el⟩
    generalize hc : UScalar.cast_fromBool .Usize (decide (j ≥ l)) = c'
    have side : (if j.val < (par (setOf p.format)).l then 0 else 1) = c'.val := by rw [← hc, part_read, el]
    have c2 : c'.val < 2 := by rw [← side]; split <;> omega
    step with read_spec sq c' c2 as ⟨o, eo⟩
    step as ⟨sq', es⟩
    have zero : ((off ||| IScalar.hcast .U64 (x &&& m)) ||| v).val = 0 ↔ off.val = 0 ∧ Quot u M scale.val j.val i.val := by
      rw [UScalar.val_or, UScalar.val_or, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, low_bits x m _ hD.2.2.2 (by rw [em, ew]), fv, ex.1, and_assoc, q1]; rfl
    have at' {a b : ℕ} (hb : b < 256) : 256 * a + b < 256 * j.val + (i.val + 1) ↔ 256 * a + b < 256 * j.val + i.val ∨ a = j.val ∧ b = i.val := by omega
    refine ⟨_, rfl, by simpa using h1, ?_, fun z => ?_⟩
    · rw [zero, h2]
      exact ⟨fun ⟨x, y⟩ a ha b hb c => ((at' hb).1 c).elim (x a ha b hb) fun ⟨e1, e2⟩ => e1 ▸ e2 ▸ y,
        fun x => ⟨fun a ha b hb c => x a ha b hb (by omega), x _ hj _ hi' (by omega)⟩⟩
    obtain ⟨z0, z1, z2, z3⟩ := zero.1 z
    obtain ⟨h4, h5⟩ := h3 z0
    have yv := q2 z1 z2 z3
    refine ⟨fun a ha b hb c => ?_, fun c hc => ?_⟩
    · dsimp only
      rw [Fast.vec_set_get _ _ _ js1, Fast.vec_set_get _ _ _ js]
      by_cases d1 : a = j.val
      · rw [if_pos d1, e5, set_get a4 i y b hi']
        by_cases d2 : b = i.val
        · rw [if_pos d2, yv, d1, d2]
        · rw [if_neg d2, ea4, ← getElem!_pos (s.val.set j a1).val j.val js1, Fast.vec_set_get _ _ _ js, if_pos rfl, e1, set_get a0 i x b hi', if_neg d2, ea, ← getElem!_pos s.val.val j.val js, ← d1]
          exact h4 a ha b hb (by omega)
      · rw [if_neg d1, if_neg d1]; exact h4 a ha b hb (by omega)
    · dsimp only
      have dv : (256 * j.val + i.val) / 256 = j.val ∧ (256 * j.val + i.val) % 256 = i.val := by omega
      obtain ⟨s1, s2⟩ := h5 c hc
      rw [es, set_get sq c' _ c c2, ← add_assoc, range_add_one, filter_insert, dv.1, side]
      by_cases d : c = c'.val
      · subst d
        have n0 : 0 ≤ o.val := by rw [eo, s1]; exact sum_nonneg fun _ _ => sq_nonneg _
        have y2 : 0 ≤ y.val * y.val ∧ y.val * y.val ≤ 2 ^ 26 := ⟨mul_self_nonneg _, by rw [← yv] at z2 z3; nlinarith only [z2, z3]⟩
        rw [← eo] at s1 s2
        rw [if_pos rfl, if_pos rfl, sum_insert (by simp), dv.1, dv.2, ← yv, ← s1, core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_mul_val_eq,
          wrap (_ * _) (by rw [abs_lt]; omega), wrap _ (by rw [abs_lt]; push_cast at s2; omega)]
        exact ⟨by ring, by push_cast at s2 ⊢; omega⟩
      · rw [if_neg d, if_neg (Ne.symm d)]; exact ⟨s1, by push_cast at s2 ⊢; omega⟩
  · rintro it it' ⟨off, sq, s⟩ e h
    simp only [keys.sums_to_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rw [hN] at h
    simpa only [Upto, add_zero, mul_add, mul_one] using h

theorem compare_spec (k : ℕ) (h1 : AllRed p.t1.val k) (h0 : k ≤ p.t0.val.length ∧ ∀ x ∈ p.t0.val, ∀ v ∈ ip x, -4095 ≤ v ∧ v ≤ 4096)
    (w : zeroize.Zeroizing (Vec Poly)) (hw : w.val.val.length = k) (off : U64) :
    keys.sums_to_loop1 ⟨0#usize, w.val.len⟩ p off w ⦃ d => d.val = 0 ↔ off.val = 0 ∧ ∀ r < k, ∀ i < 256, (((w.val.val[r]!).val[i]!).val : ℤ) =
      (2 ^ 13 * ((p.t1.val[r]!).val[i]!).val + ((p.t0.val[r]!).val[i]!).val) % q ⦄ := by
  have hN := N_val
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → Prop, ∀ r i, P r i ↔ (((w.val.val[r]!).val[i]!).val : ℤ) =
    (2 ^ 13 * ((p.t1.val[r]!).val[i]!).val + ((p.t0.val[r]!).val[i]!).val) % q := ⟨_, fun _ _ => .rfl⟩
  simp only [← hP]
  unfold keys.sums_to_loop1
  refine index_loop _ (fun u (s : glaze.fips.Public × U64) => s.1 = p ∧ (s.2.val = 0 ↔ off.val = 0 ∧ ∀ r < u, ∀ i < 256, P r i)) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro r it it' ⟨p₀, d⟩ hr e ⟨e₀, a⟩
    obtain rfl : p = p₀ := e₀.symm
    have hr : r.val < k := by simpa [hw] using hr
    simp only [keys.sums_to_loop1.body, e, bind_tc_ok]
    have inner : keys.sums_to_loop1_loop0 ⟨0#usize, glaze.ring.N⟩ p d w r ⦃ p' z => p' = p ∧ (z.val = 0 ↔ d.val = 0 ∧ ∀ i < 256, P r.val i) ⦄ := by
      unfold keys.sums_to_loop1_loop0
      refine index_loop _ (fun u (z : U64) => z.val = 0 ↔ d.val = 0 ∧ ∀ i < u, P r.val i) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' z hi e b
        have hi : i.val < 256 := hN ▸ hi
        have q' : q = 8380417 := rfl
        simp only [keys.sums_to_loop1_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.index_slice_index]
        step with Glaze.Comb.vec_read p.t1 r (by have := h1.1; omega) as ⟨a1, e1⟩
        step with read_spec a1 i hi as ⟨x1, ex1⟩
        have b1 : x1.val < q := by rw [ex1, e1]; exact h1.2 _ hr _ hi
        have c1 : (UScalar.hcast .I64 x1).val = x1.val := by
          rw [UScalar.hcast_val_eq]
          exact Int.bmod_eq_of_le (by simp) (by simp; omega)
        step as ⟨s, es⟩
        have es : s.val = 2 ^ 13 * x1.val := by
          rw [es, c1, Int.shiftLeft_eq, mul_comm]
          exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)
        step with Glaze.Comb.vec_read p.t0 r (by omega) as ⟨a0, e0⟩
        step with read_spec a0 i hi as ⟨x0, ex0⟩
        have b0 := rows_all.1 h0.2 r (by omega) i hi
        rw [← e0, ← ex0] at b0
        step as ⟨t, et⟩
        step with Glaze.Comb.vec_read w.val r (by omega) as ⟨a2, e2⟩
        step with read_spec a2 i hi as ⟨x2, ex2⟩
        step with Mldsa.reduce_signed_spec t (by omega) as ⟨v, ev⟩
        refine ⟨_, rfl, ?_⟩
        rw [UScalar.val_or, Nat.or_eq_zero_iff, b, show (UScalar.cast .U64 (x2 ^^^ v)).val = (x2 ^^^ v).val by scalar_tac, UScalar.val_xor, Nat.xor_eq_zero_iff,
          Nat.forall_lt_succ_right, and_assoc]
        simp only [hP, ← e1, ← e0, ← e2, ← ex1, ← ex0, ← ex2, ← es, ← et, ← ev, Nat.cast_inj]
      · intro it it' z e b
        simp only [keys.sums_to_loop1_loop0.body, e, bind_tc_ok]
        rw [hN] at b
        exact (spec_ok _).2 ⟨_, rfl, rfl, b⟩
    refine spec_bind inner fun ⟨p', z⟩ ⟨ep, b⟩ => (spec_ok _).2 ⟨_, rfl, ep, ?_⟩
    dsimp only at a b ⊢
    rw [b, a, and_assoc, Nat.forall_lt_succ_right (p := fun r => ∀ i < 256, P r i)]
  · rintro it it' ⟨p₀, d⟩ e ⟨-, a⟩
    simp only [keys.sums_to_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hw] using a⟩

end Refine.GlazeJoined.Held
