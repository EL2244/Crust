import Refine.Glaze.Proof.Normal.Locate
import Refine.Glaze.Proof.Draw
/-! # Standard normal values -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rust.Scalar ControlFlow Fx Nm
namespace Nm
theorem read_add (f : Flow) (i a b : ℕ) : read f i (a + b) = read f i a ++ read f (i + a) b := by
  simp [Mldsa.read, List.ofFn_add, Nat.add_assoc]
theorem read_length (f : Flow) (i n : ℕ) : (read f i n).length = n := by simp [Mldsa.read]
theorem number_append (a b : Bytes) : number (a ++ b) = number a + number b * 256 ^ a.length := by
  simp only [number, List.map_append, Nat.ofDigits_append, List.length_map, Nat.mul_comm]
theorem firstKept_place {α : Type} {w : ℕ} {keep : Bytes → Option α} {f : Flow} {i : ℕ} {p} (h : firstKept w keep f i = some p) :
    ∃ j, keep (read f j w) = some p.1 ∧ i + w ≤ p.2 := by
  unfold firstKept at h
  split at h
  · cases h
    exact ⟨_, (Option.some_get _).symm, by dsimp only; rw [Nat.mul_succ]; omega⟩
  · cases h
theorem read24 (f : Flow) (i : ℕ) : read f i 24 = read f i 8 ++ (read f (i + 8) 8 ++ read f (i + 8 + 8) 8) := by
  rw [← read_add, ← read_add]
theorem number24 (f : Flow) (i : ℕ) : number (read f i 24) =
    number (read f i 8) + number (read f (i + 8) 8) * 2 ^ 64 + number (read f (i + 8 + 8) 8) * 2 ^ 128 := by
  rw [read24, number_append, number_append, read_length, read_length]; ring
theorem wide_read (f : Flow) (i n : ℕ) : Normal.wide (read f i (16 + n)) = number (read f i 8) * 2 ^ 64 + number (read f (i + 8) 8) := by
  rw [show 16 + n = 8 + (8 + n) by omega, read_add, read_add, Normal.wide, List.take_left' (read_length ..),
    List.drop_left' (read_length ..), List.take_left' (read_length ..)]
theorem wide_spec {f i} (d) (h : Gives d f i) : normal.wide d ⦃ x d' =>
    x.val = number (read f i 8) * 2 ^ 64 + number (read f (i + 8) 8) ∧ Gives d' f (i + 16) ⦄ := by
  unfold normal.wide
  step as ⟨hi, d1, e1, g1⟩
  step as ⟨lo, d2, e2, g2⟩
  simp only [lift, bind_tc_ok]
  step as ⟨s, es⟩
  have := lt64 hi
  have v : s.val = hi.val * 2 ^ 64 := by
    rw [es, c128, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  refine ⟨?_, g2⟩
  rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 64) (by rw [c128]; exact lt64 lo) v, c128, e1, e2, Nat.add_comm]
theorem zeros (n : ℕ) (hn : n < 32) : ((Array.repeat 32#usize 0#i128).val[n]!).val = 0 := by
  rw [getElem!_pos _ n (by simpa using hn)]; simp only [Array.repeat_val, List.getElem_replicate]; rfl
theorem round_abs {x : ℤ} {s : ℕ} {lo hi : ℤ} (h1 : lo * 2 ^ s ≤ x) (h2 : x ≤ hi * 2 ^ s) (hs : 1 ≤ s) :
    lo ≤ roundedUp x s ∧ roundedUp x s ≤ hi := by
  have p : (0 : ℤ) < 2 ^ s := by positivity
  have p1 : (0 : ℤ) < 2 ^ (s - 1) := by positivity
  have e : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  exact ⟨Int.le_ediv_of_mul_le p (by omega), Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul p (by rw [add_mul]; omega))⟩
theorem size_le {p : ℕ} (h1 : 2 ^ 64 ≤ p) (h2 : p ≤ 2 ^ 191) : |roundedUp (Normal.invert tables.NORMAL p) 32| ≤ 15 * 2 ^ 80 := by
  have := normal_between.invert h1 h2
  have := round_abs (x := Normal.invert tables.NORMAL p) (s := 32) (lo := -2 ^ 80) (hi := 15 * 2 ^ 80) (by omega) (by omega) (by omega)
  rw [abs_le]; omega

theorem carry1 {u v w c t m c1 N : ℕ} (a : u + v * 2 ^ 64 + w * 2 ^ 128 + c * 2 ^ 64 = N) (et : t = v + c) (em : m = t % 2 ^ 64)
    (ec : c1 = t / 2 ^ 64) : u + m * 2 ^ 64 + w * 2 ^ 128 + c1 * 2 ^ 128 = N := by
  have : m + 2 ^ 64 * c1 = v + c := by rw [em, ec, Nat.mod_add_div, et]
  linarith
theorem carry2 {u v w c t m c1 N : ℕ} (a : u + v * 2 ^ 64 + w * 2 ^ 128 + c * 2 ^ 128 = N) (et : t = w + c) (em : m = t % 2 ^ 64)
    (ec : c1 = t / 2 ^ 64) : u + v * 2 ^ 64 + m * 2 ^ 128 + c1 * 2 ^ 192 = N := by
  have : m + 2 ^ 64 * c1 = w + c := by rw [em, ec, Nat.mod_add_div, et]
  linarith
theorem carry_loop (x y z : U64) (hz : z.val < 2 ^ 63) : normal.standard_at_loop ⟨0#usize, 3#usize⟩ (Array.make 3#usize [x, y, z]) 1#u128
    ⦃ a => val3 a = x.val + y.val * 2 ^ 64 + z.val * 2 ^ 128 + 1 ⦄ := by
  unfold normal.standard_at_loop
  refine index_loop _ (fun k s => s.2.val ≤ 1 ∧ val3 s.1 + s.2.val * 2 ^ (64 * k) = x.val + y.val * 2 ^ 64 + z.val * 2 ^ 128 + 1)
    _ _ _ _ (by simp) ⟨le_rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨a, c⟩ hi e ⟨a1, a2⟩
    obtain ⟨u, v, w, rfl⟩ := three_words a
    dsimp only at a1 a2
    simp only [normal.standard_at_loop.body, e, bind_tc_ok, lift]
    have hm := max128
    step as ⟨s, es⟩
    have ls := lt64 s
    have vs := c128 s
    step as ⟨t, et⟩
    step as ⟨b, eb⟩
    step as ⟨c1, ec⟩
    rw [Nat.shiftRight_eq_div_pow] at ec
    have vt := c64 t
    refine ⟨_, rfl, by show c1.val ≤ 1; omega, ?_⟩
    rw [val3_make] at a2
    have hi : i.val < 3 := hi
    have : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by scalar_tac
    generalize x.val + y.val * 2 ^ 64 + z.val * 2 ^ 128 + 1 = N at *
    rw [vs] at et
    clear hm vs
    rcases this with rfl | rfl | rfl
    · obtain rfl : u = s := es.symm
      obtain rfl : b = Array.make 3#usize [UScalar.cast .U64 t, v, w] := eb
      rw [val3_make]; show _ + c1.val * 2 ^ 64 = _; change _ + c.val * 2 ^ 0 = _ at a2; omega
    · obtain rfl : v = s := es.symm
      obtain rfl : b = Array.make 3#usize [u, UScalar.cast .U64 t, w] := eb
      exact carry1 a2 et vt ec
    · obtain rfl : w = s := es.symm
      obtain rfl : b = Array.make 3#usize [u, v, UScalar.cast .U64 t] := eb
      exact carry2 a2 et vt ec
  · rintro it it' ⟨a, c⟩ e ⟨a1, a2⟩
    simp only [normal.standard_at_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := lt64 x; have := lt64 y
    change val3 a + c.val * 2 ^ 192 = _ at a2
    omega
/-- The series of the marked row, narrowed. -/
theorem series_spec {rows lo hi} (hb : Between rows lo hi) (h0 : -2 ^ 120 ≤ lo ∧ hi ≤ 2 ^ 120) {p : ℕ} (h1 : 2 ^ 64 ≤ p)
    (h2 : p ≤ 2 ^ 191) (c : Std.Array I128 32#usize) (t : I128) (ht : t.val = (Normal.locate p).2)
    (hc : ∀ n < 32, (c.val[n]!).val = ((rows.val[(Normal.locate p).1]!).val[n]!).val) :
    normal.chebyshev (Array.to_slice c) t ⦃ r => r.val = Normal.invert rows p ∧ |r.val| < 2 ^ 126 ⦄ := by
  have l := locate_le h1 h2
  have e : ints (Array.to_slice c).val = ints (rows.val[(Normal.locate p).1]!).val := by simpa using ints_eq hc
  refine spec_mono (chebyshev_spec _ t (ht ▸ l.2) (e ▸ (hb _ l.1).1)) fun r hr => ?_
  have v : r.val = Normal.invert rows p := by rw [hr, e, ht]; rfl
  have := hb.invert h1 h2
  exact ⟨v, by rw [v, abs_lt]; omega⟩
theorem standard_at_spec (x y z : U64) (N : ℕ) (hN : N = x.val + y.val * 2 ^ 64 + z.val * 2 ^ 128) (h : 2 ^ 96 ≤ N % 2 ^ 191) :
    normal.standard_at (Array.make 3#usize [x, y, z]) ⦃ r => r.val =
      let v := roundedUp (Normal.invert tables.NORMAL (N % 2 ^ 191 + 1)) 32
      if N < 2 ^ 191 then v else -v ⦄ := by
  unfold normal.standard_at
  simp only [lift, bind_tc_ok]
  step as ⟨x1, ex⟩
  obtain rfl : x = x1 := ex.symm
  step as ⟨y1, ey⟩
  obtain rfl : y = y1 := ey.symm
  step as ⟨z1, ez⟩
  obtain rfl : z = z1 := ez.symm
  step as ⟨m, em⟩
  have em : m.val = 2 ^ 63 - 1 := by rw [em]; decide
  have vz := and_low (x := z) em
  have lx := lt64 x; have ly := lt64 y; have lz := lt64 z
  step with carry_loop x y (z &&& m) (by omega) as ⟨a, ea⟩
  have ea : val3 a = N % 2 ^ 191 + 1 := by omega
  have p1 : 2 ^ 64 ≤ N % 2 ^ 191 + 1 := by omega
  have p2 : N % 2 ^ 191 + 1 ≤ 2 ^ 191 := by omega
  have sg : 2 ^ 63 ≤ z.val ↔ ¬ N < 2 ^ 191 := by omega
  clear hN vz lx ly lz h
  generalize N % 2 ^ 191 + 1 = p at *
  step with locate_spec a (ea ▸ p1) (ea ▸ p2) as ⟨here, t, hh, ht⟩
  rw [ea] at hh ht
  step with gather_spec _ tables.NORMAL here core.num.U64.MAX (b := True) _ (locate_le p1 p2).1 hh
    (Mask.of_val (by decide)) (fun _ => zeros) as ⟨c, hc⟩
  step as ⟨z1, ez⟩
  obtain rfl : z = z1 := ez.symm
  step as ⟨n, hn⟩
  step with widen_spec n hn as ⟨minus, hm⟩
  step with series_spec normal_between (by norm_num) p1 p2 c t ht (by simpa using hc) as ⟨v, ev, bv⟩
  have nf : normal.NORMAL_FRAC.val = 80 := by simp [normal.NORMAL_FRAC]
  step with narrow_spec v normal.NORMAL_FRAC (by omega) (by omega) bv as ⟨w, ew⟩
  rw [nf, ev] at ew
  have bw := abs_le.1 (size_le p1 p2)
  have xo := sign_xor hm w
  rw [← show w.val = roundedUp (Normal.invert tables.NORMAL p) 32 from ew] at bw ⊢
  by_cases u : 2 ^ 63 ≤ z.val
  · rw [if_pos u] at xo hm
    step as ⟨r, er⟩
    rw [if_neg (sg.1 u)]; omega
  · rw [if_neg u] at xo hm
    step as ⟨r, er⟩
    rw [if_pos (not_not.1 (mt sg.2 u))]; omega
end Nm

theorem standard_runs {f i} (d) (h : Gives d f i) :
    Runs (normal.standard d) (Normal.standard f i) fun r y => r.1.val = y.1 ∧ Gives r.2 f y.2 := by
  have loop : Runs (normal.standard_loop d) (Normal.standard f i) fun r y =>
      normal.standard_at r.2 ⦃ v => v.val = y.1 ⦄ ∧ Gives r.1 f y.2 := by
    unfold normal.standard_loop Normal.standard
    refine Runs.firstKept _ _ _ _ (fun d j => Gives d f j) _ d i h fun d j g => ?_
    unfold normal.standard_loop.body
    step as ⟨x, d1, ex, g1⟩
    step as ⟨y, d2, ey, g2⟩
    step as ⟨z, d3, ez, g3⟩
    step as ⟨z1, e1⟩
    obtain rfl : z = z1 := e1.symm
    step as ⟨s, es⟩
    step as ⟨y1, e1⟩
    obtain rfl : y = y1 := e1.symm
    step as ⟨t, et⟩
    simp only [lift, bind_tc_ok]
    step as ⟨m, em⟩
    simp only [ct.open, bind_tc_ok]
    have hN := number24 f j
    rw [← ex, ← ey, ← ez] at hN
    have lx := lt64 x; have ly := lt64 y; have lz := lt64 z
    rw [Nat.shiftLeft_eq, size64] at es
    rw [Nat.shiftRight_eq_div_pow] at et
    have z0 : (s ||| t).val = 0 ↔ number (read f j 24) % 2 ^ 191 < 2 ^ 96 := by
      rw [UScalar.val_or, Nat.or_eq_zero_iff]; omega
    by_cases u : number (read f j 24) % 2 ^ 191 < 2 ^ 96
    · have : ¬ m = 0#u64 := fun c => by rw [c, if_pos (z0.2 u)] at em; exact absurd em (by decide)
      simp only [if_pos u, this, decide_false, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨_, rfl, g3⟩
    · have : m = 0#u64 := UScalar.eq_of_val_eq (by rw [em, if_neg (mt z0.1 u)]; rfl)
      simp only [if_neg u, this, decide_true, if_true]
      exact (spec_ok _).2 ⟨_, rfl, standard_at_spec x y z _ hN (by omega), g3⟩
  unfold normal.standard
  cases e : Normal.standard f i with
  | none => rw [e] at loop; rw [show normal.standard_loop d = .div from loop]; show _ = _; simp
  | some y =>
    rw [e] at loop
    refine Runs.some (spec_bind loop ?_)
    rintro ⟨d1, x⟩ ⟨a, g⟩
    step with a as ⟨v, ev⟩
    exact ⟨ev, g⟩
theorem standard_lt {f i y} (h : Normal.standard f i = some y) : |y.1| ≤ 15 * 2 ^ 80 ∧ i + 24 ≤ y.2 := by
  obtain ⟨j, e, le⟩ := firstKept_place h
  refine ⟨?_, le⟩
  dsimp only at e
  split at e
  · cases e
  · have := size_le (p := number (read f j 24) % 2 ^ 191 + 1) (by omega) (Nat.mod_lt _ (by positivity))
    rw [← Option.some.inj e]
    split
    · exact this
    · rwa [abs_neg]
theorem standard_le {f i y} (h : Normal.standard f i = some y) : |y.1| < 2 ^ 84 ∧ i + 24 ≤ y.2 :=
  ⟨(standard_lt h).1.trans_lt (by norm_num), (standard_lt h).2⟩
theorem vector_wide_runs {f i} (d) (n : Usize) (h : Gives d f i) :
    Runs (normal.vector_wide d n) (draws (Normal.standard f) n.val i) fun r y => ints r.1.val = y.1 ∧ Gives r.2 f y.2 := by
  unfold normal.vector_wide normal.vector_wide_loop
  refine Runs.draws_loop _ _ (fun xs j (s : draw.Draw × Vec I128) => ints s.2.val = xs ∧ Gives s.1 f j) _ n _ i ⟨rfl, h⟩ ?_ ?_
  · rintro k it it' ⟨d, out⟩ xs j hk e hl ⟨a, g⟩
    simp only [normal.vector_wide_loop.body, e, bind_tc_ok]
    have r := standard_runs d g
    cases e : Normal.standard f j with
    | none => rw [e] at r; rw [show normal.standard d = .div from r]; show _ = _; simp
    | some y =>
      rw [e] at r
      refine Runs.some (spec_bind r ?_)
      rintro ⟨x, d1⟩ ⟨ex, g1⟩
      have : out.val.length = k.val := by rw [← hl, ← a]; simp
      step as ⟨o, eo⟩
      exact ⟨_, rfl, by simp only [eo, ← a, ← ex]; simp [ints], g1⟩
  · rintro it it' ⟨d, out⟩ xs j e _ ⟨a, g⟩
    simp only [normal.vector_wide_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a, g⟩

end Refine.Glaze
