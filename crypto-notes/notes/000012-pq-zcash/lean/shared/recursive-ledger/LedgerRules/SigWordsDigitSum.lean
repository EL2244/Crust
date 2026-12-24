import LedgerRules.GroundSigSet
import LedgerRules.SigBytesSound
/-! The digit sum over four words; the selector on constants. -/
set_option linter.unusedSimpArgs false
namespace WordSigSet
open TowerField RowChecker Leaf CompiledCircuits LedgerRules.ChainCircuits
open ChainSigSet (fsum pop popT xs band v_pop v_add v_sc v_xs v_dot v_b v_band kmul_two kmul_pow fsum_le half xc xl)
theorem fsum_zero : ∀ n, fsum 1 n 0 = 0
  | 0 => rfl
  | n + 1 => by simp [fsum, fsum_zero n]
theorem fsum_add (n y) : ∀ m x, x < 2 ^ m → fsum 1 (m + n) (x + 2 ^ m * y) = fsum 1 m x + fsum 1 n y
  | 0, x, h => by obtain rfl : x = 0 := by simpa using h
                  simp [fsum]
  | m + 1, x, h => by
    rw [Nat.add_right_comm, fsum, fsum, Nat.add_assoc, ← fsum_add n y m _ (by omega), Nat.pow_succ 2 m, Nat.mul_right_comm]; congr 1
    · omega
    · congr 1; omega
theorem xor_add {a n} (b) (h : a < 2 ^ n) : a ^^^ 2 ^ n * b = a + 2 ^ n * b := Nat.eq_of_testBit_eq fun i => by
  rw [Nat.testBit_xor, Nat.add_comm, Nat.testBit_two_pow_mul_add _ h, Nat.testBit_two_pow_mul]
  by_cases g : i < n
  · simp [g, Nat.not_le.2 g]
  · simp [g, Nat.not_lt.1 g, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.not_lt.1 g)))]
variable {ρ : Env}
theorem v_sh (x y : Tm) (a : (x.v ρ).toNat < 2 ^ 16) (b : (y.v ρ).toNat < 2 ^ 48) : ((sh x y).v ρ).toNat = (x.v ρ).toNat + 2 ^ 16 * (y.v ρ).toNat := by
  have := kmul_pow 16 (y.v ρ).toNat (by omega) (by decide)
  rw [show n64 (y.v ρ).toNat = y.v ρ from (BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _)] at this
  rw [sh, v_x2, v_sc, show (0x10000 : K) = n64 (2 ^ 16) from rfl, this, BitVec.toNat_xor, n64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), xor_add _ a]
theorem pop_sh (x y : Tm) (a : (x.v ρ).toNat < 2 ^ 16) (b : (y.v ρ).toNat < 2 ^ 16) : pop ((sh x (sh y y)).v ρ) = pop (x.v ρ) + 2 * pop (y.v ρ) := by
  have u := v_sh y y b (by omega)
  have z : ∀ n w, w < 2 ^ 16 → fsum 1 (16 + n) w = fsum 1 16 w := fun n w h => by simpa [fsum_zero] using fsum_add n 0 16 w h
  rw [pop, pop, pop, v_sh _ _ a (by omega), u, fsum_add 48 _ 16 _ a, fsum_add 32 _ 16 _ b, z 48 _ a, z 48 _ b, z 16 _ b]; omega
/-- the two upper words are short -/
def Low (n : Nat) (y : Dg) : Prop := y.c.toNat < 2 ^ n ∧ y.d.toNat < 2 ^ n
theorem cut_low (v y) : Low (v - 65) (cut v y) := by
  have : ∀ x : K, (x &&& mk v).toNat < 2 ^ (v - 65) := fun x => by
    have := @Nat.and_le_right x.toNat (mk v).toNat
    have := Nat.two_pow_pos (v - 65); have := Nat.mod_le (2 ^ (v - 65) - 1) (2 ^ 64)
    simp only [BitVec.toNat_and, mk, n64, BitVec.toNat_ofNat] at *; omega
  exact ⟨this _, this _⟩
theorem put_nat {n} (h : n ≤ 15) {x : K} (l : x.toNat < 2 ^ n) (s : Bool) : let y := x ^^^ if s then BitVec.twoPow 64 n else 0
    y.toNat < 2 ^ (n + 1) ∧ pop y = pop x + s.toNat := by
  cases s
  · simp [Nat.pow_succ]; omega
  · have e := xor_add 1 l; have p := fsum_add (63 - n + 1) 1 n _ l; have q := fsum_add (63 - n + 1) 0 n _ l
    simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero, show n + (63 - n + 1) = 64 by omega] at e p q
    simp only [ite_true, pop, BitVec.toNat_xor, BitVec.toNat_twoPow_of_lt (show n < 64 by omega), e, p, q, Nat.pow_succ]
    simp [fsum, fsum_zero]; omega
theorem put_ok {v} (h : v ≤ 80) {y} (l : Low (v - 65) y) (s t) : Low (v - 65 + 1) (put v s t y) ∧ tot (put v s t y) = tot y + (s.toNat + 2 * t.toNat) := by
  have a := put_nat (by omega) l.1 s; have b := put_nat (by omega) l.2 t
  exact ⟨⟨a.1, b.1⟩, by simp only [tot, put, a.2, b.2]; omega⟩
theorem Low.le {n m y} (l : Low n y) (h : n ≤ m) : Low m y := have := Nat.pow_le_pow_right (by decide : 0 < 2) h; ⟨Nat.lt_of_lt_of_le l.1 this, Nat.lt_of_lt_of_le l.2 this⟩
/-- the sum fixes the last digit -/
theorem put_slack {v d} (h : v ≤ 80) {y} (l : Low (v - 65) y) {s t} (e : sumOk d (put v s t y)) : put v s t y = slack v d y := by
  rw [sumOk, beq_iff_eq, (put_ok h l s t).2] at e
  rw [slack, ← e, Nat.add_sub_cancel_left]; cases s <;> cases t <;> rfl
theorem inv_ok : ∀ e < 16, kmul (n64 (2 ^ e)) (inv e) = 1#64 := by decide +kernel
theorem v_cut {v} (h : v ≤ 80) (y) : V4 ρ (cutT v y) = cut v (V4 ρ y) := by
  have l := ((cut_low v (V4 ρ y)).le (show v - 65 ≤ 16 by omega)).2
  simp only [V4, mapD, cutT, cut, v_band, v_cs, v_sc] at l ⊢
  have p : 2 ^ (v - 65) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
  have q := Nat.mul_le_mul p (Nat.le_of_lt l)
  have e : y.c.v ρ &&& mk v <<< (v - 65) = (y.c.v ρ >>> (v - 65) &&& mk v) <<< (v - 65) := BitVec.eq_of_getLsbD_eq fun i _ => by
    by_cases g : i < v - 65 <;> simp [g, BitVec.getLsbD_shiftLeft, Nat.add_sub_cancel' (Nat.le_of_not_lt _), *]
  generalize y.c.v ρ >>> (v - 65) &&& mk v = x at *
  have u := kmul_pow (v - 65) x.toNat (by omega) (by omega)
  rw [show n64 x.toNat = x from (BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _)] at u
  rw [e, show x <<< (v - 65) = n64 (2 ^ (v - 65) * x.toNat) from BitVec.eq_of_toNat_eq (by simp [n64, Nat.shiftLeft_eq, Nat.mul_comm]), ← u, kmul_assoc, inv_ok _ (by omega), kmul_one]
theorem v_put (v i y) : V4 ρ (putT v i y) = put v (ρ.v i = 1) (ρ.v (i + 1) = 1) (V4 ρ y) := by simp [V4, mapD, putT, put, v_ap, sem]
theorem v_sum (y : D Tm) (d) (hd : d < 2 ^ 64) (l : Low 16 (V4 ρ y)) :
    (x2 (plus (plus (popT y.a) (ap (.sc 2) [popT y.b])) (popT (sh y.c (sh y.d y.d)))) (cs (n64 d))).v ρ = 0 ↔ sumOk d (V4 ρ y) := by
  have p : pop (y.a.v ρ) ≤ 64 := fsum_le ..
  have q : pop (y.b.v ρ) ≤ 64 := fsum_le ..
  have r : pop ((sh y.c (sh y.d y.d)).v ρ) ≤ 64 := fsum_le ..
  have s := pop_sh y.c y.d l.1 l.2
  rw [v_x2, plus, plus, v_add, v_add, v_sc, v_cs, show (2 : K) = 2#64 from rfl, kmul_two _ (by rw [v_pop]; omega), v_pop, sumOk, tot, beq_iff_eq]
  refine BitVec.xor_eq_zero_iff.trans (BitVec.toNat_inj.symm.trans ?_)
  simp only [BitVec.toNat_add, v_pop, n64, BitVec.toNat_ofNat, mapD]; omega
theorem v_pickC (r : ChainSigSet.Rw) (o z y) : (pickC r o z y).v ρ = y.v ρ ^^^ if r.n ρ = 15 then z.v ρ else o (r.n ρ) := by
  simp only [pickC, v_xs, v_dot, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, dotK, v_x2, v_gt, ChainSigSet.Rw.m7, v_b, v_cs, ChainSigSet.Rw.n, v_sc, ChainSigSet.Rw.al, alu, v_out, sem, List.getD_cons_succ, List.getD_cons_zero]
  by_cases a : ρ.v r.i = 1#64 <;> by_cases b : ρ.v (r.i + 1) = 1#64 <;> by_cases c : ρ.v (r.i + 2) = 1#64 <;> by_cases d : ρ.v (r.i + 3) = 1#64 <;>
    simp [a, b, c, d, half, bitK, ofBits, BitVec.xor_assoc, xc, xl _ (Tm.v ρ y)] <;> rw [BitVec.xor_comm, BitVec.xor_assoc] <;> simp
end WordSigSet
