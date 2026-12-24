import RecursiveVerifier.ClosedClaims
import RecursiveVerifier.BuiltFieldVerifier
/-! Pads as a list of operations, kap by index, and the sizes and constants of the built shapes. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.HiddenFolds
section
variable {K α : Type} [Field K] [Fintype K] [CharP K 2]
theorem kap_of {k r : List K} (l : k.length = r.length) (h : ∀ i < r.length, k.getD i 0 * r.getD i 0 = 1 + r.getD i 0) : Kap k r :=
  List.forall₂_iff_get.2 ⟨l, fun i a b => by simpa [a, b] using h i b⟩
theorem io_of {k r : List K} (l : k.length = r.length) (h : ∀ i < r.length, k.getD i 0 * (1 + r.getD i 0) = 1) : List.Forall₂ (fun q r => q * (1 + r) = 1) k r :=
  List.forall₂_iff_get.2 ⟨l, fun i a b => by simpa [a, b] using h i b⟩
/-- (true, r) scales all weights so far, (false, w) adds the next pad -/
theorem pdot_ops (v : α → K) (e : ℕ → K) : ∀ (P : List (Bool × α)) (l : List K), let L := P.foldl (fun l x => if x.1 then l.map (· * v x.2) else l ++ [v x.2]) l
    (pdot L e, L.length) = P.foldl (fun s x => if x.1 then (s.1 * v x.2, s.2) else (s.1 + v x.2 * e s.2, s.2 + 1)) (pdot l e, l.length) ∧ L.length = l.length + (P.filter (!·.1)).length
  | [], _ => ⟨rfl, rfl⟩
  | (true, x) :: P, l => by simpa [pdot_map, mul_comm (v x)] using pdot_ops v e P (l.map (· * v x))
  | (false, x) :: P, l => by simpa [pdot_snoc, add_assoc, add_comm 1] using pdot_ops v e P (l ++ [v x])
/-- the sums over a in closing: v vanishes from n on -/
theorem mle_str (r : List K) {μ n b} (m : 0 < μ) (l : n ≤ μ * 2 ^ r.length) {v : ℕ → K} (z : ∀ i, n ≤ i → v i = 0) : mle r (fun a => v (b + μ * a)) = ∑ a ∈ range ((n - b + μ - 1) / μ), v (b + μ * a) * eqT r a := by
  rw [mle_sup r (n := (n - b + μ - 1) / μ) (Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by rw [Nat.mul_succ]; omega))) fun a h => z _ (by
    have := Nat.lt_mul_div_succ (n - b + μ - 1) m; have := Nat.mul_le_mul_left μ h; rw [Nat.mul_succ] at *; omega)]
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem not_fold (a : K) : ∀ r : List K, r.foldl (fun a x => a * x + a) a = a * (r.map (1 + ·)).prod := fun r => by
  induction r generalizing a with
  | nil => simp
  | cons x r ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]; ring
/-- the points of a query: a constant from the stratum, and the bits below d -/
theorem om_cut (cb : ℕ → K) (X s) {d} (l : d ≤ 32) : TowerProofs.om cb (X / 2 ^ s) = TowerProofs.om cb (X / 2 ^ d * 2 ^ d / 2 ^ s) + ∑ i ∈ range (d - s), if X.testBit (s + i) then cb i else 0 := by
  have := sum_trunc (show d - s ≤ 32 by omega) (fun i => if X.testBit (s + i) then cb i else 0) 1
  simp only [Pi.one_apply, mul_one] at this
  rw [← this, TowerProofs.om, TowerProofs.om, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
  simp only [trunc, Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, add_comm i s]
  by_cases c : i < d - s
  · simp [c, show ¬ d ≤ s + i by omega]
  · simp [c, show d ≤ s + i by omega]
theorem bind_bind {Msg Cell α β γ : Type} (p : IP Msg Cell α) (f : α → IP Msg Cell β) (g : β → IP Msg Cell γ) : (p.bind f).bind g = p.bind fun a => (f a).bind g := by induction p <;> simp only [IP.bind, *]
theorem bind_ret {Msg Cell α : Type} (p : IP Msg Cell α) : p.bind .ret = p := by induction p <;> simp only [IP.bind, *]
/-- two blocks of rounds S are one -/
theorem sr_add {Msg Cell : Type} (dE : Msg → ℕ → K) (ch : Cell → Option K) (b) : ∀ a c l, sr dE ch (a + b) c l = (sr dE ch a c l).bind fun o => (sr dE ch b o.2.1 o.2.2).bind fun p => .ret (o.1 ++ p.1, p.2)
  | 0, c, l => by rw [zero_add]; exact (bind_ret _).symm
  | a + 1, c, l => by
    rw [add_right_comm]; simp only [sr, IP.chal, IP.bind]; congr 1; funext e; congr 1; funext _; congr 1; funext y
    cases ch y; rfl
    simp only [sr_add dE ch b a, bind_bind, IP.bind, List.cons_append]
variable {F Q Q' Msg Cell S : Type} [Field F] [Algebra F K] [Fintype F] [CharP F 2] [Fintype Q] [Fintype Q'] [Fintype Cell]
/-- one conjugate from the list f of factors 1 + cv_b + rw_b, in both kinds of shape -/
def rgF (n : ℕ) (f : List K) (y zh l ih : K) : K := (l * ih + (y * zh + (f.drop (n + 3)).prod) * ((f.drop n).take 3).prod) * (f.take n).prod
theorem Fr.rg_uni (N : Fr K Cell) (u rw : List K) {l2} (z : N.zk = false → l2 = 0) (j) : let zh := eqT (rw.drop (N.n5 + 3)) 0
    N.rg u l2 rw j = rgF N.n5 (List.zipWith (fun x y => 1 + x + y) (u.map (· ^ 2 ^ j)) rw) ((if N.zk then eqT (u.drop (N.n5 + 3)) 0 else 0) ^ 2 ^ j) zh (l2 ^ 2 ^ j) (eqT ((rw.drop N.n5).take 3) 2 * zh) := by
  simp only [Fr.rg, rgF, List.drop_zipWith, List.take_zipWith, ← eqp_zip]
  cases k : N.zk; swap; simp only [if_true]; ring
  rw [z k, if_neg (by simp), if_neg (by simp), zero_pow (by positivity), eqp_cut N.n5 _ rw, eqp_cut 3 (List.drop _ _), List.drop_drop, List.drop_drop]; ring
/-- the weight in one form for both kinds of shape; l3 is free -/
theorem NarrowIop.wt_uni {Z : NarrowIop F K Q Q' Msg Cell S} {N : Fr K Cell} (μ a : K) {t w l rp rr : List K} {l2 ρs} (l3 sg) (f : Z.Fit N t w l2 1 l ρs) (e : rp.length = Z.lo + N.nb) (b : rr.length = Z.k0) :
    let q := Z.rw rp rr; let zh := eqT (q.drop (Z.k0 + 8)) 0
    mle rp (fun i => l3 * mle rr (fun ρ => N.tab μ a t w l2 sg (Z.ix i ρ)) + if Z.N.zk then push (range l.length) (l.getD · 0) (fun j => some (Z.pos j)) i else 0) =
      (l2 * eqT rr ρs * eqT (rp.take 8) 96 * zh + ((Fr.eqp (t.take 3) (q.take 3) * eqT (q.drop 3) (32 * N.zb + 21) * a ^ 8 + N.v2 μ a t q) * w.prod + ∑ j ∈ range 64, N.rg (w ++ t.drop 8) l2 q j * sg j ^ 2 ^ j)) * l3 +
      if N.zk then pdot l (fun i => eqT (rp.take 8) (Z.pos i)) * zh else 0 := by
  have z := f.z
  cases k : N.zk
  · have := NarrowIop.wt_eq μ a sg f e b
    simp only [k, Bool.false_eq_true, if_false] at z
    simp only [NarrowIop.wt, ← f.zk, k, Bool.false_eq_true, if_false, add_zero, one_mul] at this ⊢
    rw [mle_m, this, z.2.1]; ring
  · intro q zh; rw [NarrowIop.wt_eq (l3 := l3) μ a sg ⟨f.zk, f.sz, by simpa only [k, if_true] using z⟩ e b]; simp only [NarrowIop.wt, k, if_true, add_comm 8 Z.k0, q, zh]; ring
end
theorem pos_skip {i} (h : i < 63) : pos i = 128 + i := if_pos h
theorem pos_next {i} (h : 63 ≤ i) : pos 63 = 97 ∧ pos (i + 1) = if pos i = 127 then 191 else pos i + 1 := by unfold pos; split_ifs <;> omega
theorem pos_lt {i} (h : i < 159) : pos i < 256 := by unfold pos; split_ifs <;> omega
open TowerField
theorem Shp.fit {s : Shp} (mb Mg) (k : s.k0 = 6) (n : 7 ≤ s.nb) {t w l : List FF} {l2 l3} (a : t.length = s.nb + 8) (b : w.length = 8) (z : if s.zk then l.length ≤ 159 else l2 = 0 ∧ l3 = 1) :
    (s.builtIop mb).Fit { s.fr mb with Mg := Mg } t w l2 l3 l 42 := by
  have : 2 ^ 7 ≤ 2 ^ s.nb := Nat.pow_le_pow_right two_pos n
  refine ⟨rfl, ⟨by dsimp only; omega, rfl, by dsimp only; rw [k]; split <;> omega, ⟨n, by dsimp only; omega⟩, a, b⟩, ?_⟩
  dsimp only [NarrowIop.ix]; rw [k]; split at z <;> simp only [*, if_true, Bool.false_eq_true, if_false, true_and]
  exact ⟨by decide, by decide, by decide, fun i h => pos_lt (by omega)⟩
theorem be_eq {b} (h : b < 64) : ek (.twoPow 64 b) = be b := by
  rw [ek_sum, sum_eq_single b (fun c _ n => by rw [cd_ek]; simp [n.symm]) fun m => (m (mem_range.2 h)).elim, cd_ek]; simp [h]
/-- the dual table of the ring switch -/
theorem dual_pow {j b} (h : j < 64) (k : b < 64) : ek (ksq ((64 - j) % 64) (.twoPow 64 b)) ^ 2 ^ j = be b := by
  rw [ek_sq, ← be_eq k, ← pow_mul, ← pow_add]
  by_cases z : j = 0; simp [z]
  rw [show (64 - j) % 64 + j = 32 + 32 by omega, pow_add, pow_mul, ek_64]
/-- a word f with f (x + 1) = x, x = X^(2^b), is entry b of the fixed point -/
theorem r6_at {b f} (h : b < 6) (e : kmul f (.twoPow 64 (2 ^ b) ^^^ 1#64) = .twoPow 64 (2 ^ b)) : ek f = be (2 ^ b) * (1 + be (2 ^ b))⁻¹ := by
  have l : 2 ^ b < 64 := Nat.pow_lt_pow_right one_lt_two h
  have := congrArg ek e; rw [ek_mul, ek_xor, ek_1, be_eq l, add_comm] at this
  exact (eq_mul_inv_iff_mul_eq₀ (be_ne l (by positivity)).2).2 this
theorem s6_ptE (u : FF) : ∏ j ∈ range 64, (u + ptE j) = u ^ 2 ^ 6 + u ^ 2 ^ 4 + (u ^ 2 ^ 2 + u) := (om_prod cantor 6 (by omega) u).trans ((σ6 u).trans (add_assoc _ _ _))
theorem lag_ptE (s : Shp) (mb) {u l : FF} {i} (h : i < 64) (n : (s.fr mb).s6 u ≠ 0) (e : l * (u + ptE i) = (s.fr mb).s6 u) : l = (s.fr mb).lag u i := lag_div cantor (fun _ _ => rfl) h n e
theorem σ_ptE (b) {x} (h : x < 2 ^ 32) : σ^[b] (ptE x) = ptE (x / 2 ^ b) := σ_om cantor b x h
#print axioms Shp.fit
#print axioms dual_pow
#print axioms pdot_ops
#print axioms sr_add
#print axioms om_cut
#print axioms NarrowIop.wt_uni
#print axioms Fr.rg_uni
end RecursiveVerifier
