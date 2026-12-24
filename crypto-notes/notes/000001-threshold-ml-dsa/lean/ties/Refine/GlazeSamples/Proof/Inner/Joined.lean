import Refine.GlazeSamples.Proof.Inner.Lanes
import Refine.GlazeSamples.Proof.Inner.Remainders
/-! # From scaled residues to the integer modulo Q2 -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Finset
open MoulinUnaided.Ring
set_option exponentiation.threshold 400
set_option maxRecDepth 4000

theorem size128 : UScalar.size .U128 = 2 ^ 128 := by simp [U128.size_eq]
theorem cell_zero (j : ℕ) (hj : j < 8) : cell (Array.repeat 2#usize (Array.repeat 4#usize 0#u64)) j = 0 := by
  have a : (Array.repeat 2#usize (Array.repeat 4#usize 0#u64)).val[j % 2]! = Array.repeat 4#usize 0#u64 := by
    rw [Array.repeat_val, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]
  rw [cell, a, Array.repeat_val, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; rfl
theorem weight_le (k : Fin 8) (j : ℕ) : weight k j ≤ 2 ^ 32 := by
  unfold weight; split
  · exact (weight_lt k).le
  · have := limb_lt (but k 8 % Q2) j; omega
/-- The sum over the first n lanes. -/
def upto (y : E) (n j : ℕ) : ℕ := ∑ k ∈ range n, if h : k < 8 then y.val[k]!.val * weight ⟨k, h⟩ j else 0
theorem weighed [Wide.Laws] {y : E} (hy : ∀ k < 8, y.val[k]!.val < 2 ^ 28) (s : Sums) (hs : ∀ j < 8, cell s j = 0) :
    inner.primes.joined_loop ⟨0#usize, 8#usize⟩ y s ⦃ r => ∀ j < 8, cell r j = ∑ k : Fin 8, y.val[k.val]!.val * weight k j ⦄ := by
  unfold inner.primes.joined_loop
  refine index_loop _ (fun n s => ∀ j < 8, cell s j = upto y n j ∧ cell s j ≤ n * 2 ^ 60) _ _ _ _ (by simp) (fun j hj => by simp [upto, hs j hj]) ?_ ?_
  · intro i it it' s hi e inv
    have hi : i.val < 8 := hi
    simp only [inner.primes.joined_loop.body, e, bind_tc_ok, inner.primes.apart, core.hint.black_box, lift]
    step as ⟨a, ea⟩
    have ea : a.val = y.val[i.val]!.val := by rw [ea, getElem!_pos _ _ (by simpa using hi)]
    have la := hy _ hi
    refine spec_bind weights_table fun t ht => ?_
    step as ⟨w, ew⟩
    have ew : ∀ j < 8, half w j = weight ⟨i.val, hi⟩ j := fun j hj => by rw [← ht ⟨i.val, hi⟩ j hj, ew, getElem!_pos _ _ (by simpa using hi)]
    have m : (UScalar.cast .U64 a).val % 2 ^ 32 = y.val[i.val]!.val := by rw [wide_val, ea]; omega
    have b : ∀ j, y.val[i.val]!.val * weight ⟨i.val, hi⟩ j ≤ 2 ^ 60 := fun j => (Nat.mul_le_mul la.le (weight_le _ j)).trans (by norm_num)
    refine spec_bind (add_times_spec s _ w fun j hj => by rw [m, ew j hj]; have := (inv j hj).2; have := b j; omega) fun r hr =>
      (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    rw [hr j hj, m, ew j hj, upto, sum_range_succ, dif_pos hi, ← upto, ← (inv j hj).1]
    exact ⟨rfl, by have := (inv j hj).2; have := b j; omega⟩
  · intro it it' s e inv
    simp only [inner.primes.joined_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun j hj => ?_⟩
    rw [(inv j hj).1, upto, show (8#usize).val = 8 from rfl, sum_range]
    exact sum_congr rfl fun k _ => dif_pos k.2
theorem cell_at (s : Sums) (a b : Usize) (ha : a.val < 2) (hb : b.val < 4) {β : Type} {f : U64 → Result β} {post : β → Prop}
    (h : ∀ v : U64, v.val = cell s (2 * b.val + a.val) → f v ⦃ post ⦄) : (do let x ← Array.index_usize s a; let v ← Array.index_usize x b; f v) ⦃ post ⦄ := by
  refine spec_bind (Array.index_usize_spec s a (by simpa using ha)) fun x ex => spec_bind (Array.index_usize_spec x b (by simpa using hb)) fun v ev => h v ?_
  rw [cell, show (2 * b.val + a.val) % 2 = a.val by omega, show (2 * b.val + a.val) / 2 = b.val by omega, getElem!_pos s.val _ (by simpa using ha), ← ex,
    getElem!_pos _ _ (by simpa using hb), ev]
theorem three_limbs (a b c : U64) (ha : a.val < 2 ^ 63) (hb : b.val < 2 ^ 63) (hc : c.val < 2 ^ 63) {u v : U128}
    (hu : u.val = (UScalar.cast .U128 b).val <<< 30 % U128.size) (hv : v.val = (UScalar.cast .U128 c).val <<< 60 % U128.size) :
    (core.num.U128.wrapping_add (core.num.U128.wrapping_add (UScalar.cast .U128 a) u) v).val = a.val + b.val * 2 ^ 30 + c.val * 2 ^ 60 := by
  have e (x : U64) : (UScalar.cast .U128 x).val = x.val := by scalar_tac
  rw [e, Nat.shiftLeft_eq, U128.size_eq] at hu hv
  rw [core.num.U128.wrapping_add_val_eq, core.num.U128.wrapping_add_val_eq, e, size128]; omega
theorem recombine {c : ℕ → ℕ} {y B : Fin 8 → ℕ} {w A : ℕ} (hB : ∀ k, B k < 2 ^ 180) (hA : A < 2 ^ 180)
    (h : ∀ j < 6, c j = ∑ k, y k * limb (B k) j + w * limb A j) : ∑ j ∈ range 6, c j * 2 ^ (30 * j) = ∑ k, y k * B k + w * A := by
  rw [sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj), add_mul, sum_mul], sum_add_distrib, sum_comm]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k _ => ?_) ?_
  · conv_rhs => rw [← limbs_join (hB k), mul_sum]
    exact sum_congr rfl fun j _ => mul_assoc ..
  · conv_rhs => rw [← limbs_join hA, mul_sum]
    exact sum_congr rfl fun j _ => mul_assoc ..

theorem joined_spec [L : Wide.Laws] {y : E} {z : ℤ} (h : Eight 2 y (scale * 256 * (z : W))) (hz : |z| < 2 ^ 214) :
    inner.primes.joined y ⦃ r => big r = z % Q2 ⦄ := by
  have hy : ∀ k : Fin 8, y.val[k.val]!.val < 2 ^ 28 := fun k => by have := (h k).1; have := P_lt k; omega
  obtain ⟨t, et⟩ := divides (y := fun k => y.val[k.val]!.val) fun k => (h k).2
  have ew := wraps hy hz et
  have q := Q2_range
  have qn : 0 < Q2 ∧ Q2 < 2 ^ 176 := by exact_mod_cast q
  unfold inner.primes.joined
  refine spec_bind (weighed (fun k hk => hy ⟨k, hk⟩) _ cell_zero)
    fun s hs => cell_at s _ _ (by simp) (by simp) fun i ei => ?_
  have small : ∀ j, ∑ k : Fin 8, y.val[k.val]!.val * limb (but k 8 % Q2) j ≤ 2 ^ 61 := fun j =>
    (sum_le_sum fun k _ => Nat.mul_le_mul (hy k).le (limb_lt _ j).le).trans (by simp)
  have ei : i.val = ∑ k : Fin 8, y.val[k.val]!.val * (2 ^ 58 / P k) := ei.trans ((hs 6 (by omega)).trans (sum_congr rfl fun k _ => by rw [weight, if_pos rfl]))
  have li : i.val ≤ 2 ^ 63 := ei ▸ (sum_le_sum fun k _ => Nat.mul_le_mul (hy k).le (weight_lt k).le).trans (by simp)
  rw [← ei] at ew
  step as ⟨a, ea⟩
  have ea : a.val = 2 ^ 57 := by rw [ea, U64.size_eq]; decide
  simp only [lift, bind_tc_ok]
  have eb : (core.num.U64.wrapping_add i a).val = i.val + 2 ^ 57 := by rw [core.num.U64.wrapping_add_val_eq, ea, size64]; clear * - li; omega
  step as ⟨w, e⟩
  rw [eb, Nat.shiftRight_eq_div_pow] at e
  rw [← e] at ew
  have lw : w.val < 2 ^ 6 := by clear * - e li; omega
  generalize hA : Q2 - but 8 8 % Q2 = A
  refine spec_bind all_table fun al hal => ?_
  rw [hA] at hal
  have mw : w.val % 2 ^ 32 = w.val := by clear * - lw; omega
  have wl : ∀ j, w.val * limb A j ≤ 2 ^ 36 := fun j => (Nat.mul_le_mul lw.le (limb_lt A j).le).trans (by norm_num)
  refine spec_bind (add_times_spec s w al fun j hj => ?_) fun r hr => ?_
  · have b : cell s j ≤ 2 ^ 63 := hs j hj ▸ (sum_le_sum fun k _ => Nat.mul_le_mul (hy k).le (weight_le k j)).trans (by simp)
    rw [mw, hal j hj]; have := wl j; clear * - this b; omega
  have val : ∀ j < 6, cell r j = ∑ k : Fin 8, y.val[k.val]!.val * limb (but k 8 % Q2) j + w.val * limb A j := fun j hj => by
    rw [hr j (by omega), mw, hal j (by omega), hs j (by omega)]
    exact congrArg (· + _) (sum_congr rfl fun k _ => by rw [weight, if_neg (by omega)])
  have lt : ∀ j < 6, cell r j < 2 ^ 63 := fun j hj => by have b := small j; have := wl j; rw [val j hj]; clear * - this b; omega
  have whole := recombine (B := fun k : Fin 8 => but k 8 % Q2) (fun k => by have := Nat.mod_lt (but k 8) qn.1; clear * - this qn; omega)
    (show A < 2 ^ 180 by clear * - hA qn; omega) val
  generalize hn : ∑ k : Fin 8, y.val[k.val]!.val * (but k 8 % Q2) + w.val * A = n at whole
  have ln : n < 2 ^ 208 := by
    have a : ∑ k : Fin 8, y.val[k.val]!.val * (but k 8 % Q2) ≤ 2 ^ 207 :=
      (sum_le_sum fun k _ => Nat.mul_le_mul (hy k).le ((Nat.mod_lt _ qn.1).trans qn.2).le).trans (by simp)
    have b : w.val * A ≤ 2 ^ 6 * 2 ^ 176 := Nat.mul_le_mul lw.le (by clear * - hA qn; omega)
    clear * - a b hn; omega
  have en : (n : ℤ) % Q2 = z % Q2 := by
    have a : (A : ℤ) = Q2 - but 8 8 % Q2 := by rw [← hA, Nat.cast_sub (Nat.mod_lt _ qn.1).le, Int.natCast_mod]
    have c : (∑ k : Fin 8, (y.val[k.val]!.val : ℤ) * (but k 8 % Q2)) ≡ ∑ k : Fin 8, (y.val[k.val]!.val : ℤ) * but k 8 [ZMOD Q2] :=
      Int.ModEq.sum fun k _ => (Int.mod_modEq _ _).mul_left _
    rw [← hn]; push_cast; rw [a, ew]
    refine (c.add (((Int.modEq_zero_iff_dvd.2 dvd_rfl).sub (Int.mod_modEq _ _)).mul_left t)).trans ?_
    rw [et, show z + but 8 8 * t + t * (0 - but 8 8) = z by ring]
  refine cell_at r _ _ (by simp) (by simp) fun c0 e0 => cell_at r _ _ (by simp) (by simp) fun c1 e1 => cell_at r _ _ (by simp) (by simp) fun c2 e2 =>
    cell_at r _ _ (by simp) (by simp) fun c3 e3 => cell_at r _ _ (by simp) (by simp) fun c4 e4 => cell_at r _ _ (by simp) (by simp) fun c5 e5 => ?_
  have e0 : c0.val = cell r 0 := e0
  have e1 : c1.val = cell r 1 := e1
  have e2 : c2.val = cell r 2 := e2
  have e3 : c3.val = cell r 3 := e3
  have e4 : c4.val = cell r 4 := e4
  have e5 : c5.val = cell r 5 := e5
  have l0 := e0 ▸ lt 0 (by omega); have l1 := e1 ▸ lt 1 (by omega); have l2 := e2 ▸ lt 2 (by omega)
  have l3 := e3 ▸ lt 3 (by omega); have l4 := e4 ▸ lt 4 (by omega); have l5 := e5 ▸ lt 5 (by omega)
  simp only [sum_range_succ, range_zero, sum_empty, ← e0, ← e1, ← e2, ← e3, ← e4, ← e5] at whole
  clear * - whole ln en l0 l1 l2 l3 l4 l5 L
  step as ⟨d0, f0⟩; step as ⟨d1, f1⟩; step as ⟨u1, g1⟩; step as ⟨d2, f2⟩; step as ⟨u2, g2⟩
  step as ⟨d3, f3⟩; step as ⟨d4, f4⟩; step as ⟨u4, g4⟩; step as ⟨d5, f5⟩; step as ⟨u5, g5⟩
  simp only [Array.make_val, List.getElem_cons_zero, List.getElem_cons_succ] at f0 f1 f2 f3 f4 f5
  subst f0 f1 f2 f3 f4 f5
  have lo := three_limbs _ _ _ l0 l1 l2 g1 g2
  have hi := three_limbs _ _ _ l3 l4 l5 g4 g5
  generalize core.num.U128.wrapping_add (core.num.U128.wrapping_add (UScalar.cast .U128 d0) u1) u2 = low at lo
  generalize core.num.U128.wrapping_add (core.num.U128.wrapping_add (UScalar.cast .U128 d3) u4) u5 = high at hi
  step as ⟨c, ec⟩
  rw [Nat.shiftRight_eq_div_pow] at ec
  have eh : (core.num.U128.wrapping_add high c).val = n / 2 ^ 90 := by
    rw [core.num.U128.wrapping_add_val_eq, size128]; clear * - whole lo hi ec ln; omega
  have el : low.val % 2 ^ 90 = n % 2 ^ 90 := by clear * - whole lo; omega
  generalize core.num.U128.wrapping_add high c = top at eh
  clear * - eh el ln en L
  have cut (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := UScalar.cast_val_eq ..
  step as ⟨m, em⟩
  step as ⟨o, eo⟩
  have eo : o.val = 2 ^ 26 := by rw [eo, U64.size_eq]; decide
  step as ⟨k, ek⟩
  step as ⟨v, ev⟩
  step as ⟨x, ex⟩
  step as ⟨g, eg⟩
  rw [Nat.shiftRight_eq_div_pow] at em ex eg
  have a1 : (UScalar.cast .U64 m &&& k).val = low.val / 2 ^ 64 % 2 ^ 26 := by
    rw [UScalar.val_and, ek, eo, Nat.and_two_pow_sub_one_eq_mod, cut, em]; omega
  have a2 : v.val = top.val % 2 ^ 38 * 2 ^ 26 := by rw [ev, cut, Nat.shiftLeft_eq, U64.size_eq]; omega
  have a3 : (UScalar.cast .U64 m &&& k ||| v).val = low.val / 2 ^ 64 % 2 ^ 26 + top.val % 2 ^ 38 * 2 ^ 26 := by
    rw [UScalar.val_or, a1, a2, Nat.or_comm, mul_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)), add_comm]
  refine spec_mono (L.reduce_long n _ _ ln ?_ (by rw [cut, eg]; omega)) fun r hr => hr.trans en
  obtain ⟨j, ej⟩ := wrap_mod (((UScalar.cast .U64 low).val : ℤ) + 2 ^ 64 * (UScalar.cast .U64 m &&& k ||| v).val + 2 ^ 128 * (UScalar.cast .U64 x).val)
  rw [big_make, ej, a3, cut, cut, ex]
  clear * - eh el; omega

end Refine.GlazeSamples.Inner.Own
