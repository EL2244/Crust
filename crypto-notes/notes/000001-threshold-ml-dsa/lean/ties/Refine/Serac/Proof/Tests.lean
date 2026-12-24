import Refine.Serac.Statement.Keys
import Refine.NunatakCores.Proof.Keys
/-! # Γ and the key test -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open Common.Negacyclic (mul conj)
open Refine.Mldsa (SignedPoly)
open _root_.MoulinCores (cross sideSquares KeyTest)

theorem exact32 {z : ℤ} (h : |z| < 2 ^ 31) : z.bmod (2 ^ 32) = z := by
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem exact64 {z : ℤ} (h : |z| < 2 ^ 63) : z.bmod (2 ^ 64) = z := by
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wadd64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact exact64 h
theorem wsub64 (x y : I64) (h : |x.val - y.val| < 2 ^ 63) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact exact64 h
theorem wmul64 (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact exact64 h

/-- Term b of coefficient i of a a*. -/
def lagTerm (a : SignedPoly) (i b : ℕ) : ℤ := (if b + i < 256 then 1 else -1) * ((a.val[(b + i) % 256]!).val * (a.val[b]!).val)
theorem self_eq (c : Fin 256 → ℤ) (k : Fin 256) :
    mul c (conj c) k = ∑ b : Fin 256, (if b.val + k.val < 256 then 1 else -1) * (c (k + b) * c b) := by
  rw [mul, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Equiv.neg_apply, conj, neg_eq_zero, neg_neg, sub_neg_eq_add]
  by_cases h : b = 0
  · subst h; simp
  · have : b.val ≠ 0 := fun e => h (Fin.ext e)
    have hb := b.2
    have e : (-b ≤ k) ↔ ¬ b.val + k.val < 256 := by rw [Fin.le_def, Fin.val_neg, if_neg h]; omega
    rw [if_neg h]
    by_cases c' : b.val + k.val < 256
    · rw [if_neg (by rw [e]; simpa using c'), if_pos c']; ring
    · rw [if_pos (e.2 c'), if_neg c']; ring
theorem self_le {c : Fin 256 → ℤ} {b : ℤ} (h : ∀ i, |c i| ≤ b) (i : Fin 256) : |mul c (conj c) i| ≤ 256 * b ^ 2 := by
  rw [self_eq]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (b ^ 2) fun j _ => ?_).trans (by simp))
  rw [abs_mul, abs_mul, show |(if j.val + i.val < 256 then 1 else -1 : ℤ)| = 1 by split <;> simp, one_mul, sq]
  exact mul_le_mul (h _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (h 0))
theorem lag_sum (a : SignedPoly) (k : Fin 256) : ∑ b ∈ Finset.range 256, lagTerm a k.val b = mul (coeffs a) (conj (coeffs a)) k := by
  rw [self_eq, Finset.sum_range]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [lagTerm, coeffs, Fin.val_add, Nat.add_comm]
theorem lagTerm_le {a : SignedPoly} (h : ∀ i, |coeffs a i| ≤ 4) (i : ℕ) {b : ℕ} (hb : b < 256) : |lagTerm a i b| ≤ 16 := by
  rw [lagTerm, abs_mul, abs_mul, show |(if b + i < 256 then 1 else -1 : ℤ)| = 1 by split <;> simp, one_mul]
  exact (mul_le_mul (h ⟨_, Nat.mod_lt _ (by omega)⟩) (h ⟨b, hb⟩) (abs_nonneg _) (by omega)).trans (by omega)
theorem lagSum_le {a : SignedPoly} (h : ∀ i, |coeffs a i| ≤ 4) (i : ℕ) {k : ℕ} (hk : k ≤ 256) :
    |∑ b ∈ Finset.range k, lagTerm a i b| ≤ 4096 := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ 16 fun j hj => lagTerm_le h i ?_).trans (by simp; omega))
  have := Finset.mem_range.1 hj; omega

theorem lagged_spec (a : SignedPoly) (i : Usize) (h : ∀ i, |coeffs a i| ≤ 4) (hi : i.val < 128) :
    key.lagged a i ⦃ r => r.val = ∑ b ∈ Finset.range 256, lagTerm a i.val b ⦄ := by
  unfold key.lagged key.lagged_loop0 key.lagged_loop1
  step as ⟨n, hn⟩
  refine spec_bind (index_loop (post := fun s : I32 => s.val = ∑ b ∈ Finset.range n.val, lagTerm a i.val b) _
    (fun k (s : I32) => s.val = ∑ b ∈ Finset.range k, lagTerm a i.val b) _ _ _ (by simp) (by simp) ?_ ?_) fun s hs => ?_
  · intro b it it' s hb e I
    simp only [key.lagged_loop0.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    refine spec_bind (Mldsa.read_spec a j (by simp; omega)) fun x hx => spec_bind (Mldsa.read_spec a b (by simp; omega)) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have t : lagTerm a i.val b.val = x.val * y.val := by
      rw [lagTerm, if_pos (by omega), Nat.mod_eq_of_lt (by omega), hx, hy, hj, one_mul]
    have l := lagTerm_le h i.val (b := b.val) (by omega)
    have m := lagSum_le h i.val (k := b.val + 1) (by omega)
    rw [core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_mul_val_eq, ← t, I]
    erw [exact32 (z := lagTerm ..) (by omega), ← Finset.sum_range_succ, exact32 (by omega)]
  · intro it it' s e I
    simp only [key.lagged_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
  step as ⟨m, hm⟩
  refine index_loop _ (fun k (s : I32) => m.val ≤ k ∧ s.val = ∑ b ∈ Finset.range k, lagTerm a i.val b) _ _ _ _ (by simp; omega)
    ⟨le_rfl, by rw [hs, hm, hn]⟩ ?_ ?_
  · intro b it it' s hb e ⟨I0, I⟩
    have hb : b.val < 256 := by simpa using hb
    simp only [key.lagged_loop1.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    refine spec_bind (Mldsa.read_spec a j' (by simp; omega)) fun x hx => spec_bind (Mldsa.read_spec a b (by simp; omega)) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    have t : x.val * y.val = -lagTerm a i.val b.val := by
      rw [lagTerm, if_neg (by omega), show (b.val + i.val) % 256 = j'.val by omega, hx, hy]; ring
    have l := lagTerm_le h i.val (b := b.val) (by omega)
    have m := lagSum_le h i.val (k := b.val + 1) (by omega)
    rw [core.num.I32.wrapping_sub_val_eq, core.num.I32.wrapping_mul_val_eq, t, I]
    erw [exact32 (z := -lagTerm ..) (by rw [abs_neg]; omega), sub_neg_eq_add, ← Finset.sum_range_succ, exact32 (by omega)]
  · intro it it' s e I
    simp only [key.lagged_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I.2⟩

/-- The sum of a a* over the first n polynomials. -/
def upTo (v : List SignedPoly) (n : ℕ) : Fin 256 → ℤ := ∑ l ∈ Finset.range n, mul (coeffs v[l]!) (conj (coeffs v[l]!))
theorem upTo_le {v : List SignedPoly} (h : ∀ a ∈ v, ∀ i, |coeffs a i| ≤ 4) {n : ℕ} (hn : n ≤ v.length) (i : Fin 256) : |upTo v n i| ≤ 4096 * n := by
  rw [upTo, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ 4096 fun j hj => ?_).trans (by simp [mul_comm]))
  have := Finset.mem_range.1 hj
  exact self_le (b := 4) (h _ (by rw [getElem!_pos v j (by omega)]; exact List.getElem_mem _)) i
theorem correlation_spec (v : Slice SignedPoly) (hl : v.val.length ≤ 5) (h : ∀ a ∈ v.val, ∀ i, |coeffs a i| ≤ 4) :
    key.correlation v ⦃ r => IsHalf r (upTo v.val v.val.length) ⦄ := by
  unfold key.correlation key.correlation_loop0
  refine index_loop _ (fun k r => IsHalf r (upTo v.val k)) _ _ _ _ (by simp) (fun i hi => ?_) ?_ ?_
  · rw [getElem!_pos _ _ (by simpa using hi)]; simp only [Array.repeat_val, List.getElem_replicate]; simp [upTo]
  · intro l it it' out hl' e I
    have hl' : l.val < v.val.length := by simpa using hl'
    simp only [key.correlation_loop0.body, e, bind_tc_ok, key.correlation_loop0_loop0]
    have ha := h _ (List.getElem_mem hl')
    refine spec_bind (fill_loop _ (fun j (x : I64) => ∀ hj : j < 256, x.val = upTo v.val (l.val + 1) ⟨j, hj⟩) _ _ _ (by simp) (by simp) ?_ ?_)
      fun r hr => (spec_ok _).2 ⟨_, rfl, fun i hi => hr.1 i (by simp) (by simpa using hi) i.2⟩
    · intro i it it' x _ hi e _ rest
      have hi : i.val < 128 := by simpa using hi
      simp only [key.correlation_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (Mldsa.read_spec x i (by simpa using hi)) fun y hy => ?_
      step as ⟨a, ea⟩
      refine spec_bind (lagged_spec a i (ea ▸ ha) hi) fun z hz => spec_bind (IScalar.cast_inBounds_spec .I64 z (by scalar_tac)) fun w hw => ?_
      simp only [Std.lift, bind_tc_ok]
      step as ⟨u, hu⟩
      refine ⟨_, fun hj => ?_, by rw [hu]⟩
      have e1 : y.val + w.val = upTo v.val (l.val + 1) ⟨i.val, hj⟩ := by
        rw [hy, rest _ (.inr le_rfl), I ⟨i.val, hj⟩ hi, hw, hz, show _ = _ from lag_sum a ⟨i.val, hj⟩, upTo, upTo, Finset.sum_range_succ, Pi.add_apply,
          getElem!_pos v.val _ hl', ← ea]
      have := upTo_le h (n := l.val + 1) hl' ⟨i.val, hj⟩
      rw [wadd64 _ _ (by rw [e1]; push_cast at this; omega), e1]
    · intro it it' x e
      simp [key.correlation_loop0_loop0.body, e]
  · intro it it' s e I
    simp only [key.correlation_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
theorem correlation_one (v : Slice SignedPoly) (a : SignedPoly) (e : v.val = [a]) (h : ∀ i, |coeffs a i| ≤ 4) :
    key.correlation v ⦃ r => IsHalf r (mul (coeffs a) (conj (coeffs a))) ⦄ :=
  spec_mono (correlation_spec v (by simp [e]) (by simpa [e] using h)) fun r hr => by simpa [e, upTo] using hr
theorem elt_flat (v : List SignedPoly) (l : Fin 5) : Common.Negacyclic.elt (flat v) l = coeffs v[l.val]! := funext fun k => by
  have := k.2
  simp only [Common.Negacyclic.elt, flat, coeffs, finProdFinEquiv_apply_val]
  rw [show (k.val + 256 * l.val) / 256 = l.val by omega, show (k.val + 256 * l.val) % 256 = k.val by omega]
theorem correlation_five (v : Slice SignedPoly) (e : v.val.length = 5) (h : ∀ a ∈ v.val, ∀ i, |coeffs a i| ≤ 4) :
    key.correlation v ⦃ r => IsHalf r (cross (flat v.val) (flat v.val)) ⦄ :=
  spec_mono (correlation_spec v e.le h) fun r hr => by
    rw [e, upTo, Finset.sum_range] at hr
    simpa only [cross, elt_flat] using hr
theorem cross_le {s : Fin (5 * 256) → ℤ} (h : ∀ i, |s i| ≤ 4) (i : Fin 256) : |cross s s i| ≤ 20480 := by
  rw [cross, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ 4096 fun j _ => ?_).trans (by simp))
  exact self_le (b := 4) (fun k => h _) i

/-- The squares of the coefficients from 1 up to k. -/
def squaresTo (a : Fin 256 → ℤ) (k : ℕ) : ℤ := ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val < k, a i ^ 2
theorem squaresTo_succ (a : Fin 256 → ℤ) (k : Fin 256) (h : 1 ≤ k.val) : squaresTo a (k.val + 1) = squaresTo a k.val + a k ^ 2 := by
  rw [squaresTo, squaresTo, add_comm _ (a k ^ 2), ← Finset.sum_insert (f := fun i => a i ^ 2) (by simp)]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
theorem squaresTo_le {a : Fin 256 → ℤ} (hb : ∀ i, |a i| ≤ 2 ^ 20) (k : ℕ) : 0 ≤ squaresTo a k ∧ squaresTo a k ≤ 2 ^ 48 := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, (Finset.sum_le_card_nsmul _ _ (2 ^ 40) fun i _ => ?_).trans ?_⟩
  · rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hb i) 2).trans (by norm_num)
  · have := Finset.card_le_univ (Finset.univ.filter fun i : Fin 256 => 1 ≤ i.val ∧ i.val < k)
    rw [Fintype.card_fin] at this
    rw [nsmul_eq_mul]; omega
theorem sideSquares_eq (a : Fin 256 → ℤ) : sideSquares a = squaresTo a 128 := by simp only [sideSquares, squaresTo, Nat.lt_succ_iff]
theorem spread_spec (r : Array I64 128#usize) (a : Fin 256 → ℤ) (h : IsHalf r a) (hb : ∀ i, |a i| ≤ 2 ^ 20) :
    key.spread r ⦃ x => x.val = sideSquares a ⦄ := by
  unfold key.spread key.spread_loop
  refine index_loop _ (fun k (s : I64) => 1 ≤ k ∧ s.val = squaresTo a k) _ _ _ _ (by simp) ⟨by simp, ?_⟩ ?_ ?_
  · exact (Finset.sum_eq_zero fun i hi => by simp at hi; omega).symm
  · intro i it it' s hi e ⟨I0, I⟩
    have hi : i.val < 128 := by simpa using hi
    simp only [key.spread_loop.body, e, bind_tc_ok]
    refine spec_bind (Mldsa.read_spec r i (by simpa using hi)) fun x hx => spec_bind (Mldsa.read_spec r i (by simpa using hi)) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
    have e1 : x.val * y.val = a ⟨i.val, by omega⟩ ^ 2 := by rw [hx, hy, h ⟨i.val, by omega⟩ hi, sq]
    have e2 := squaresTo_succ a ⟨i.val, by omega⟩ I0
    have b1 := squaresTo_le hb i.val
    have b2 := squaresTo_le hb (i.val + 1)
    dsimp only at e2
    rw [wadd64, wmul64, e1, e2, I] <;> (try rw [wmul64]) <;> rw [abs_lt] <;> omega
  · intro it it' s e I
    simp only [key.spread_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I.2, sideSquares_eq]; rfl⟩
theorem or_neg (x y : I64) : (x ||| y).val < 0 ↔ x.val < 0 ∨ y.val < 0 := by
  show (x.bv ||| y.bv).toInt < 0 ↔ x.bv.toInt < 0 ∨ y.bv.toInt < 0
  simpa only [BitVec.msb_eq_toInt, Bool.or_eq_true, decide_eq_true_eq] using
    (by rw [BitVec.msb_or] : (x.bv ||| y.bv).msb = true ↔ (x.bv.msb || y.bv.msb) = true)
theorem meets_spec (r : Array I64 128#usize) (s : Fin (5 * 256) → ℤ) (hs : ∀ i, |s i| ≤ 4) (h : IsHalf r (cross s s)) :
    key.meets r ⦃ x => (x = true ↔ KeyTest s) ⦄ := by
  unfold key.meets key.CAPS
  have hb (i) : |cross s s i| ≤ 2 ^ 20 := (cross_le hs i).trans (by norm_num)
  step as ⟨c, hc⟩
  refine spec_bind (Mldsa.read_spec r 0#usize (by simp)) fun g hg => ?_
  simp only [Std.lift, bind_tc_ok]
  step as ⟨d, hd⟩
  refine spec_bind (spread_spec r _ h hb) fun x hx => ?_
  step as ⟨z, hz⟩
  have e0 : g.val = cross s s 0 := by rw [hg]; exact h 0 (by simp)
  have b0 := abs_le.1 (hb 0)
  have b1 := squaresTo_le hb 128
  rw [← sideSquares_eq] at b1
  have hc : c.val = 9125 := by rw [hc]; rfl
  have hd : d.val = 10212485 := by rw [hd]; rfl
  have n := or_neg (core.num.I64.wrapping_sub c g) (core.num.I64.wrapping_sub d x)
  rw [wsub64 _ _ (by rw [abs_lt]; omega), wsub64 _ _ (by rw [abs_lt]; omega)] at n
  generalize core.num.I64.wrapping_sub c g ||| core.num.I64.wrapping_sub d x = o at hz n
  have : -2 ^ 63 ≤ o.val ∧ o.val < 2 ^ 63 := by scalar_tac
  rw [Int.shiftRight_eq_div_pow] at hz
  rw [decide_eq_true_iff, KeyTest, show z = 0#i64 ↔ z.val = 0 by scalar_tac]
  omega

theorem tests_holds : Tests := ⟨fun v h => ⟨fun a e => correlation_one v a e (h a (by simp [e])), fun e => correlation_five v e h⟩,
  spread_spec, meets_spec⟩

end Refine.Serac.Proof
