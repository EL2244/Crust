import Refine.RimeEarned.Proof.Groups.Run.Tools
import Refine.RimeEarned.Proof.Groups.Deal.Shared
/-! # The calls of points.rs, and packed polynomials -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
omit [rime_earned.Ext] in section
theorem prime_fact : Fact (Nat.Prime prime) := ⟨by norm_num [prime]⟩
theorem set_word {ty} {n : ℕ} {v : List (Array (UScalar ty) 256#usize)} (hl : v.length = n) (c : ℕ) (hc : c < 256 * n) (i : Usize) (hi : i.val = c % 256) (y)
    (p : ℕ) : (((v.set (c / 256) ((v[c / 256]!).set i y))[p / 256]!).val[p % 256]!) = if p = c then y else (v[p / 256]!).val[p % 256]! := by
  rw [get_set _ _ _ _ (by omega)]
  split_ifs with e f f
  · rw [Array.set_val_eq, get_set _ _ _ _ (by simp; omega), if_pos (by omega)]
  · rw [Array.set_val_eq, get_set _ _ _ _ (by simp; omega), if_neg (by omega), e]
  · omega
  · rfl
theorem three_bytes (a b c : U8) : a.val ||| b.val <<< 8 % U32.size ||| c.val <<< 16 % U32.size = number [byte a, byte b, byte c] := by
  have ha : a.val < 2 ^ 8 := (byte a).isLt
  have hb : b.val < 2 ^ 8 := (byte b).isLt
  have hc : c.val < 2 ^ 8 := (byte c).isLt
  have s : U32.size = 2 ^ 32 := by rw [U32.size, U32.numBits]; rfl
  rw [s, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.or_comm a.val, mul_comm b.val,
    ← Nat.two_pow_add_eq_or_of_lt ha, Nat.or_comm, mul_comm c.val, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  simp only [number_cons, byte_val, show number [] = 0 from rfl]; omega
end
theorem below_call {x t l} (h : IsHk x t l) (mask bound : U32) (e : ℕ) (he : e ≤ 24) (hm : mask.val = 2 ^ e - 1) (hb : bound.val ≤ 2 ^ 24)
    (n : Usize) (hn : n.val ≤ 15) (hr : Rich (Hk t l) e bound.val (256 * n.val)) : groups.points.below x mask bound n
      ⦃ r => Words n.val r.val (kept (Hk t l) e bound.val) ∧ ∀ p < 256 * n.val, kept (Hk t l) e bound.val p < bound.val ⦄ := by
  have := @usize_big
  obtain ⟨T, hT⟩ := hr
  unfold groups.points.below
  refine spec_bind h.finish fun s hs => spec_bind (Signed.rows_spec _ (fun _ => rfl) _ n) fun v hv => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  generalize Hk t l = f at *
  unfold groups.points.below_loop
  refine ghost_loop _ (fun k (y : mldsa.keccak.Stream × alloc.vec.Vec Poly × Usize) => ∃ t, k = T - t ∧ Mldsa.Gives y.1 f (3 * t) ∧
    y.2.2.val = Nat.count (tried f e · < bound.val) t ∧ y.2.2.val ≤ 256 * n.val ∧ y.2.1.val.length = n.val ∧ ∀ p < y.2.2.val,
      (((y.2.1.val[p / 256]!).val[p % 256]!).val : ℤ) = kept f e bound.val p ∧ kept f e bound.val p < bound.val) _ ?_ T _
    ⟨0, rfl, hs, rfl, by simp, hv, fun p hp => by simp at hp⟩
  rintro k ⟨s, out, c⟩ ⟨t, rfl, g, hc, le, lo, ho⟩
  dsimp only at g hc le lo ho ⊢
  unfold groups.points.below_loop.body
  step as ⟨i, hi⟩
  split_ifs with lt
  swap
  · have e : c.val = 256 * n.val := by have : ¬ c.val < i.val := lt; omega
    exact (spec_ok _).2 (.inl ⟨_, rfl, ⟨lo, fun p hp => (ho p (e ▸ hp)).1⟩, fun p hp => (ho p (e ▸ hp)).2⟩)
  have lt : c.val < 256 * n.val := hi ▸ lt
  have tT : t < T := by
    by_contra q
    have := Nat.count_monotone (tried f e · < bound.val) (show T ≤ t by omega)
    omega
  simp only [lift, bind_tc_ok, ct.open]
  refine spec_bind (Mldsa.byte_spec s g) fun ⟨b0, s1⟩ ⟨e0, g1⟩ => spec_bind (Mldsa.byte_spec s1 g1) fun ⟨b1, s2⟩ ⟨e1, g2⟩ => ?_
  simp only [Std.uncurry_apply_pair] at e0 e1 g1 g2 ⊢
  step as ⟨i5, h5, _⟩
  refine spec_bind (Mldsa.byte_spec s2 g2) fun ⟨b2, s3⟩ ⟨e2, g3⟩ => ?_
  simp only [Std.uncurry_apply_pair] at e2 g3 ⊢
  step as ⟨i8, h8, _⟩
  generalize hv : (core.convert.num.FromU32U8.from b0 ||| i5 ||| i8) &&& mask = w
  have ew : w.val = tried f e t := by
    rw [← hv, Scalar.and_low hm, UScalar.val_or, UScalar.val_or, h5, h8, tried, ← e0, ← e1, show 3 * t + 2 = 3 * t + 1 + 1 from rfl, ← e2,
      ← three_bytes]; rfl
  have w24 : w.val < 2 ^ 24 := by rw [ew]; exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) he)
  step as ⟨i11, h11, _⟩
  have e11 : i11.val = if w.val < bound.val then 1 else 0 := by
    rw [h11]; exact Scalar.top_of_sub (k := 31) rfl (show w.val < 2 ^ 31 by omega) (by omega)
  split_ifs with q
  · have good : tried f e t < bound.val := by
      have : i11.val = 1 := congrArg UScalar.val q
      rw [e11, ew] at this; by_contra z; simp [z] at this
    step as ⟨i13, h13⟩
    refine spec_bind (vec_mut out i13 (by omega)) fun ⟨a, back⟩ ⟨ha, hback⟩ => ?_
    dsimp only at ha hback
    step as ⟨i14, h14⟩
    step as ⟨a1, ha1⟩
    step as ⟨c1, hc1⟩
    refine .inr ⟨_, T - (t + 1), rfl, by omega, t + 1, rfl, g3, by rw [Nat.count_succ, if_pos good]; dsimp only; omega, by dsimp only; omega,
      by simp [hback, lo], fun p hp => ?_⟩
    dsimp only at hp ⊢
    rw [hback, ha1, ha, h13, set_word lo c.val lt i14 h14]
    split_ifs with z
    · rw [z, kept, hc, Nat.nth_count (p := (tried f e · < bound.val)) good, ew]; exact ⟨rfl, by exact_mod_cast good⟩
    · exact ho p (by omega)
  · have bad : ¬ tried f e t < bound.val := fun z => q (UScalar.eq_of_val_eq (by rw [e11, ew, if_pos z]; rfl))
    exact (spec_ok _).2 (.inr ⟨_, T - (t + 1), rfl, by omega, t + 1, rfl, g3, by rw [Nat.count_succ, if_neg bad]; exact hc, le, lo, ho⟩)
theorem add_row (u v : Slice Poly) (w : U32) (j : Usize) (hu : j.val < u.val.length) (hv : j.val < v.val.length) :
    groups.points.add_times_loop0_loop0 ⟨0#usize, 256#usize⟩ u w v j ⦃ r => r.val.length = u.val.length ∧
      (∀ m, m ≠ j.val → r.val[m]! = u.val[m]!) ∧ ∀ c < 256, ((r.val[j.val]!).val[c]!).val =
        (w.val * ((v.val[j.val]!).val[c]!).val + ((u.val[j.val]!).val[c]!).val) % prime ⦄ := by
  unfold groups.points.add_times_loop0_loop0
  refine index_loop _ (fun k (r : Slice Poly) => r.val.length = u.val.length ∧ (∀ m, m ≠ j.val → r.val[m]! = u.val[m]!) ∧
    ∀ c < 256, ((r.val[j.val]!).val[c]!).val = if c < k then (w.val * ((v.val[j.val]!).val[c]!).val + ((u.val[j.val]!).val[c]!).val) % prime
      else ((u.val[j.val]!).val[c]!).val) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro c it it' r hc e ⟨a1, a2, a3⟩
    have hc : c.val < 256 := hc
    unfold groups.points.add_times_loop0_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (slice_index v j hv) fun a ha => spec_bind (array_index a c hc) fun y hy =>
      spec_bind (slice_index r j (by omega)) fun b hb => spec_bind (array_index b c hc) fun z hz => spec_bind (reduce_spec _) fun o ho => ?_
    step as ⟨b', back, hb', hback⟩
    step as ⟨b2, h2⟩
    have eb : (back b2).val = r.val.set j.val b2 := by rw [hback, Slice.set_val_eq]
    refine ⟨_, rfl, by simp [eb, a1], fun m hm => by rw [eb, get_set _ _ _ _ (by omega), if_neg hm, a2 m hm], fun k hk => ?_⟩
    rw [eb, get_set _ _ _ _ (by omega), if_pos rfl, h2, Array.set_val_eq, get_set _ _ _ _ (by simpa using hc)]
    have ez := a3 c.val hc
    rw [if_neg (by omega), ← hb, ← hz] at ez
    split_ifs with q q' q'
    · have y32 : y.val < 2 ^ 32 := y.hBounds
      have w32 : w.val < 2 ^ 32 := w.hBounds
      have z32 : z.val < 2 ^ 32 := z.hBounds
      have : w.val * y.val ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
      rw [ho, q, ← ha, ← hy, ← ez, core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, Scalar.size_eq]
      show (w.val * y.val % 2 ^ 64 + z.val) % 2 ^ 64 % prime = _
      rw [Nat.mod_eq_of_lt (show w.val * y.val < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show w.val * y.val + z.val < 2 ^ 64 by omega)]
    · omega
    · have := a3 k hk; rw [if_pos (by omega)] at this; rw [← this, hb', getElem!_pos r.val _ (by omega)]
    · have := a3 k hk; rw [if_neg (by omega)] at this; rw [← this, hb', getElem!_pos r.val _ (by omega)]
  · rintro it it' r e ⟨a1, a2, a3⟩
    unfold groups.points.add_times_loop0_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, a1, a2, fun c hc => by rw [a3 c hc, if_pos (by simpa using hc)]⟩
theorem add_times_call (u v : Slice Poly) (w : U32) {n a b} (hu : Residues n u.val a) (hv : Words n v.val b) :
    groups.points.add_times u w v ⦃ r => Residues n r.val fun p => a p + w.val * b p ⦄ := by
  have np : NeZero prime := ⟨by decide⟩
  unfold groups.points.add_times groups.points.add_times_loop0
  refine index_loop _ (fun k (r : Slice Poly) => r.val.length = n ∧ ∀ m < n, ∀ c < 256, (((r.val[m]!).val[c]!).val : ℤ) =
    if m < k then ((a (256 * m + c) + w.val * b (256 * m + c)).val : ℤ) else (a (256 * m + c)).val) _ _ _ _ (by simp)
    ⟨hu.1, fun m hm c hc => by simpa using words_get hu hm hc⟩ ?_ ?_
  · rintro j it it' r hj e ⟨a1, a2⟩
    have hj : j.val < n := by simpa [hu.1] using hj
    unfold groups.points.add_times_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_row r v w j (by omega) (by rw [hv.1]; exact hj)) fun r' ⟨b1, b2, b3⟩ => (spec_ok _).2
      ⟨_, rfl, b1.trans a1, fun m hm c hc => ?_⟩
    by_cases q : m = j.val
    · have := a2 m hm c hc
      rw [if_neg (by omega), q, Nat.cast_inj] at this
      rw [if_pos (by omega), q, b3 c hc, this, ← words_get hv hj hc, ← ZMod.val_natCast]
      congr 2; push_cast; rw [ZMod.natCast_zmod_val]; ring
    · rw [b2 m q, a2 m hm c hc]; congr 1; simp; omega
  · rintro it it' r e ⟨a1, a2⟩
    unfold groups.points.add_times_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, words_of a1 fun m hm c hc => by rw [a2 m hm c hc, if_pos (by simpa [hu.1] using hm)]⟩
theorem weight_call (pts : Slice U32) (hn : (nats pts.val).Nodup) (hb : ∀ u ∈ nats pts.val, u < 64) (a : Usize) (ha : a.val < pts.val.length)
    (x : U32) (hx : x.val < 64) : groups.points.weight pts a x ⦃ r => (r.val : ZMod prime) =
      (((nats pts.val).filter (· ≠ (nats pts.val)[a.val]!)).map fun w : ℕ =>
        ((x.val : ZMod prime) - w) * ((((nats pts.val)[a.val]! : ℕ) : ZMod prime) - w)⁻¹).prod ⦄ := by
  have pf := prime_fact
  have get (j : ℕ) : (nats pts.val)[j]! = (pts.val[j]!).val := by
    simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]; cases pts.val[j]? <;> rfl
  have lt (j : ℕ) (hj : j < pts.val.length) : (pts.val[j]!).val < 64 := hb _ (get j ▸ get_mem (by simpa using hj))
  have sub (y z : ℕ) (hz : z < 64) : (((y + prime - z) % prime : ℕ) : ZMod prime) = y - z := by
    rw [ZMod.natCast_mod, Nat.cast_sub (by unfold prime; omega), Nat.cast_add, ZMod.natCast_self, add_zero]
  generalize hu : (nats pts.val)[a.val]! = u
  unfold groups.points.weight groups.points.weight_loop
  refine spec_bind (Pₘ := fun y : U32 × U32 => (y.1.val : ZMod prime) = (((nats pts.val).filter (· ≠ u)).map fun w : ℕ => (x.val : ZMod prime) - w).prod ∧
    (y.2.val : ZMod prime) = (((nats pts.val).filter (· ≠ u)).map fun w : ℕ => (u : ZMod prime) - w).prod) ?_ ?_
  · refine index_loop _ (fun k (y : U32 × U32) =>
      (y.1.val : ZMod prime) = ((((nats pts.val).take k).filter (· ≠ u)).map fun w : ℕ => (x.val : ZMod prime) - w).prod ∧
      (y.2.val : ZMod prime) = ((((nats pts.val).take k).filter (· ≠ u)).map fun w : ℕ => (u : ZMod prime) - w).prod) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · rintro b it it' ⟨y, z⟩ hb' e ⟨a1, a2⟩
      have hb' : b.val < pts.val.length := by simpa using hb'
      dsimp only at a1 a2
      have tk := take_succ_get (nats pts.val) b.val (by simpa using hb')
      unfold groups.points.weight_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      split_ifs with q
      · have q : b.val ≠ a.val := by simpa [UScalar.eq_equiv] using q
        have ne : (nats pts.val)[b.val]! ≠ u := fun z => q (by
          rw [← hu, getElem!_pos (nats pts.val) _ (by simpa using hb'), getElem!_pos (nats pts.val) _ (by simpa using ha)] at z
          exact (List.Nodup.getElem_inj_iff hn).1 z)
        have l1 := lt _ hb'; have l2 := lt _ ha
        have pv : prime = 1048573 := rfl
        refine spec_bind prime_val fun P hP => ?_
        step as ⟨i1, h1⟩
        refine spec_bind (slice_index pts b hb') fun pb hpb => ?_
        rw [← hpb] at l1
        step as ⟨i3, h3⟩
        refine spec_bind prime_val fun P2 hP2 => ?_
        step as ⟨i5, h5⟩
        refine spec_bind (prime_mul_spec _ _) fun y' hy' => spec_bind (slice_index pts a ha) fun pa hpa => spec_bind prime_val fun P3 hP3 => ?_
        rw [← hpa] at l2
        step as ⟨i8, h8⟩
        refine spec_bind (slice_index pts b hb') fun pb' hpb' => ?_
        rw [← hpb] at hpb'
        subst hpb'
        step as ⟨i10, h10⟩
        refine spec_bind prime_val fun P4 hP4 => ?_
        step as ⟨i12, h12⟩
        refine spec_bind (prime_mul_spec _ _) fun z' hz' => (spec_ok _).2 ⟨_, rfl, ?_⟩
        simp only [tk, List.filter_append, List.map_append, List.prod_append, ← a1, ← a2, List.filter_singleton, ne, ne_eq,
          not_false_eq_true, decide_true, cond_true, List.map_singleton, List.prod_singleton, hy', hz', ZMod.natCast_mod, Nat.cast_mul]
        rw [h5, h3, h1, h12, h10, h8, hP, hP2, hP3, hP4, sub _ _ l1, sub _ _ l1, get, ← hpb, ← hu, get, ← hpa]
        exact ⟨rfl, rfl⟩
      · have q : b.val = a.val := by simpa [UScalar.eq_equiv] using q
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [tk, List.filter_append, show (nats pts.val)[b.val]! = u by rw [q, hu]]
        simpa using And.intro a1 a2
    · rintro it it' ⟨y, z⟩ e h
      unfold groups.points.weight_loop.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
  · rintro ⟨y, z⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    refine spec_bind (prime_inverse_spec z) fun v hv => spec_mono (prime_mul_spec y v) fun r hr => ?_
    have inv (t : ZMod prime) : t ^ (prime - 2) = t⁻¹ := by
      by_cases c : t = 0
      · rw [c, inv_zero, zero_pow (by decide)]
      · refine (eq_inv_of_mul_eq_one_left ?_)
        rw [← pow_succ]; exact ZMod.pow_card_sub_one_eq_one c
    rw [hr, hv, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow, inv, a1, a2, List.prod_map_mul]
    congr 1
    induction (nats pts.val).filter (· ≠ u) with
    | nil => simp
    | cons w l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_inv, ih]
end Rn
end Refine.RimeEarned.Groups
