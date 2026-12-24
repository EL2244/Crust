import RecursiveVerifier.WideShapes
/-! The wide front. Block = instance, d & 1, i (2 bits), d >> 1 (7 bits), tile. Gate = bit and low column bit (6), high column bit, step (3), group (4).
The cubic rounds bind tile, instance, then the gate from its top bit. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP
open TowerProofs.HiddenFolds (xw)
open TowerProofs.OracleLayers (kr)
/-- gr reverses the 14 gate bits; c0 = the first coin (kappa, theta, rho') -/
structure Wf (F K Cell : Type) where
  N : Fr K Cell
  C : LC K
  lt : ℕ
  gr : ℕ → ℕ
  c0 : Cell → Option ((Fin 8 → F) × K × K)
variable {F K Msg Cell : Type} [Field F] [Fintype F] [Field K] [Algebra F K] [Fintype K] [CharP K 2]
local notation "ι" => algebraMap F K
def bk (i d n T : ℕ) : ℕ := n + 2 * (d % 2 + 2 * (i + 4 * (d / 2 + 128 * T)))
theorem ar {G H n m T U : ℕ} (a : G < 16384) (b : H < 16384) (c : n < 2) (d : m < 2) (e : G % 64 = H % 64) (q : G / 64 % 2 + 2 * (n + 2 * (G / 1024 + 16 * T)) = H / 64 % 2 + 2 * (m + 2 * (H / 1024 + 16 * U)))
    (r : G / 128 % 8 = H / 128 % 8) : G = H ∧ n = m ∧ T = U := by omega
/-- three of the eight small coins must all fail, or theta does -/
theorem small {n} (c : ℕ → ℕ → ℕ → ℕ → K) {g : Fin 3 → Fin 8} (g1 : Function.Injective g) {i d} (hi : i < 2 ^ 2) (hd : d < 256) (g2 : ∀ j, ∃ e < 2 ^ n, c (g j) i d e ≠ 0) : (pr fun u : (Fin 8 → F) × K × K =>
    mle (kr u.2.1 (3 + (2 + 8))) (fun I => mle (kr (ι (u.1 (.ofNat _ (I % 2 ^ 3)))) n) (c (I % 2 ^ 3) (I / 2 ^ 3 % 2 ^ 2) (I / 2 ^ 3 / 2 ^ 2))) = 0) ≤ (2 ^ n / Fintype.card F) ^ 3 + 2 ^ 31 / Fintype.card K := by
  have a := pr_all 3 (fun j (κ : F) => mle (kr (ι κ) n) (c (g j) i d) = 0) fun j => pr_sub (p := fun x => mle (kr x n) (c (g j) i d) = 0) (kr1 (g2 j))
  have b := HiddenFolds.pr_comp g1 fun κ : Fin 3 → F => ∀ j, mle (kr (ι (κ j)) n) (c (g j) i d) = 0
  refine (pr_prod2 (b := fun κ : Fin 8 → F => ∀ j, mle (kr (ι (κ (g j))) n) (c (g j) i d) = 0) (by positivity) fun κ z => ?_).trans (add_le_add (b.trans_le a) le_rfl)
  obtain ⟨j, z⟩ := not_forall.1 z
  have k := kr1 (n := 3 + (2 + 8)) (f := fun I => mle (kr (ι (κ (.ofNat _ (I % 2 ^ 3)))) n) (c (I % 2 ^ 3) (I / 2 ^ 3 % 2 ^ 2) (I / 2 ^ 3 / 2 ^ 2))) ⟨g j + 2 ^ 3 * (i + 2 ^ 2 * d), by omega, by
    rwa [(dm (show (g j).1 < 2 ^ 3 from (g j).2) _).1, (dm (show (g j).1 < 2 ^ 3 from (g j).2) _).2, (dm hi _).1, (dm hi _).2, Fin.ofNat_val_eq_self]⟩
  dsimp only; generalize (fun I => mle (kr (ι (κ (.ofNat _ (I % 2 ^ 3)))) n) (c (I % 2 ^ 3) (I / 2 ^ 3 % 2 ^ 2) (I / 2 ^ 3 / 2 ^ 2))) = f at k ⊢
  replace k := k.trans (show _ ≤ (2 ^ 31 / Fintype.card K : ℝ) by gcongr <;> norm_num)
  generalize 3 + (2 + 8) = m at k ⊢
  rw [pr_swap]; exact pr_prod (by positivity) fun _ => k
theorem kr13 (S : ℕ → ℕ → ℕ → K) (θ) : mle (kr θ (3 + (2 + 8))) (fun I => S (I % 2 ^ 3) (I / 2 ^ 3 % 2 ^ 2) (I / 2 ^ 3 / 2 ^ 2)) =
    ∑ d ∈ range (2 ^ 8), eqT (kr ((θ ^ 2 ^ 3) ^ 2 ^ 2) 8) d * ∑ i ∈ range (2 ^ 2), eqT (kr (θ ^ 2 ^ 3) 2) i * ∑ a ∈ range (2 ^ 3), eqT (kr θ 3) a * S a i d := by
  rw [OracleLayers.kr_add, OracleLayers.kr_add, OracleLayers.mle_app, OracleLayers.mle_app]; simp only [mle_eq, ip, OracleLayers.kr_len]
  exact sum_congr rfl fun d _ => congrArg _ (sum_congr rfl fun i u => congrArg _ (sum_congr rfl fun a v => by rw [(dm (mem_range.1 v) _).1, (dm (mem_range.1 v) _).2, (dm (mem_range.1 u) _).1, (dm (mem_range.1 u) _).2]))
namespace Wf
variable (P : Wf F K Cell) (dE : Msg → ℕ → K) (x W : ℕ → K)
def gt (y : ℕ) : ℕ := P.gr (y / 2 ^ (P.lt + 1))
def bo (i d y : ℕ) : ℕ := bk i d (y / 2 ^ P.lt) (y % 2 ^ P.lt)
def X (q i d y : ℕ) : K := P.N.bl W q (P.gt y) (P.bo i d (y % 2 ^ (P.lt + 1)))
/-- the place under the small coins: high column bit, instance, group, tile -/
def ey (y : ℕ) : ℕ := P.gt y / 64 % 2 + 2 * (y % 2 ^ (P.lt + 1) / 2 ^ P.lt + 2 * (P.gt y / 1024 + 16 * (y % 2 ^ (P.lt + 1) % 2 ^ P.lt)))
def Wt (κ : Fin 8 → F) (θ : K) (y : ℕ) : K := ∑ a ∈ range 8, eqT (kr θ 3) a * (cm P.N.be a (P.gt y / 128 % 8) * P.N.be (P.gt y % 64) * eqT (kr (ι (κ (.ofNat _ a))) (P.lt + 6)) (P.ey y))
def G (κ : Fin 8 → F) (θ : K) := Gw P.C (eqT (kr (θ ^ 2 ^ 3) 2)) (eqT (kr ((θ ^ 2 ^ 3) ^ 2 ^ 2) 8)) (P.Wt κ θ)
def cf (μ a : K) (t : List K) (q : ℕ) : K := (if q = 2 ∨ q = 8 then a ^ 9 else 1) * P.N.cf μ a t q
/-- the table under v1 -/
def M (a : K) (s : List K) (y : ℕ) : K := ∑ q ∈ range 3, [a, a ^ 2, 1].getD q 0 * mle (s.drop (P.lt + 1)) fun R => P.N.Mb q (P.gr R) y
/-- the table under v2, and the public words -/
def Ag (μ a : K) (t : List K) (y : ℕ) : K := ∑ q ∈ range 32, P.cf μ a t q * mle (t.drop 6) (P.N.Mg q · y) + a ^ 8 * ∑ j ∈ range 8, if y = 168 + j then eqT (t.take 3) j else 0
/-- block weights -/
noncomputable def ω (z : K) (s : List K) : ℕ → K := push (range 256 ×ˢ range 4 ×ˢ range (2 ^ (P.lt + 1))) (fun u => P.C.lag 8 z u.1 * (P.C.RV u.2.1 * eqT (s.take (P.lt + 1)) u.2.2)) fun u => some (P.bo u.2.1 u.1 u.2.2)
def ex (i : ℕ) : ℕ := [1, 2, 0, 3, 4, 6, 7].getD i 0
/-- the last steps; t = the glue rounds, r = the skip -/
noncomputable def last (κ : Fin 8 → F) (θ μ : K) (t : List K × K × List K) (r : K × K × List K × K) : IP Msg Cell ((ℕ → K) × K × List K) := send 21 fun v =>
  check (r.2.2.2 = mle r.2.2.1 (P.G κ θ r.1 r.2.1) * (dE v 0 * dE v 1 + dE v 2)) <| chal P.N.ch fun a => P.N.tail dE (P.M a r.2.2.1) (P.ω r.2.1 r.2.2.1) (P.Ag μ a (t.1.take 3 ++ t.1))
    (∑ i ∈ range 7, a ^ ex i * dE v i + a ^ 9 * (t.2.1 + μ * dE v 3 * dE v 4 + μ ^ 2 * dE v 5 * dE v 6) + a ^ 8 * mle (t.1.take 3) x)
noncomputable def frontW : IP Msg Cell ((ℕ → K) × K × List K) := chal P.c0 fun c => (er dE P.N.ch (P.N.r6.drop 3 ++ kr c.2.2 (P.N.nb + 2)) 0 []).bind fun t =>
  (core dE P.N.ch (P.lt + 15)).bind (P.last dE x c.1 c.2.1 (c.2.2 ^ 2 ^ (P.N.nb + 2)) t)
def tb : ℕ → ℕ → K
  | 0 => fun Y => P.N.gl W 0 (Y / 2 ^ 3) | 1 => fun Y => P.N.gl W 1 (Y / 2 ^ 3) | 2 => fun Y => P.N.o (Y % 2 ^ 3) * P.N.gl W (16 + Y % 2 ^ 3) (Y / 2 ^ 3) | _ => fun Y => P.N.gl W (24 + Y % 2 ^ 3) (Y / 2 ^ 3)
def tc (μ : K) (Y : ℕ) : K := μ * P.N.gl W 2 (Y / 2 ^ 3) + μ ^ 2 * if Y % 2 ^ 3 = 0 then P.N.o 0 * P.N.gl W 8 (Y / 2 ^ 3) else 0
def cc (E : T3 K) (a i d e : ℕ) : K := ∑ b ∈ range 8, cm P.N.be a b * ∑ y ∈ range (2 ^ (P.lt + 15)), if P.ey y = e ∧ P.gt y / 128 % 8 = b then P.N.be (P.gt y % 64) * E i d y else 0
variable [Fintype Cell]
structure OK (δ : ℝ) : Prop where
  N : P.N.OK δ
  C : P.C.OK
  sz : P.N.zb = 0 ∧ P.N.nb = P.lt + 11
  sm : ∀ i < 766, ∑ d ∈ range 256, xw (P.C.om d) i = if i = 255 then 1 else 0
  gr : ∀ R < 16384, P.gr R < 16384 ∧ P.gr (P.gr R) = R
  mb : ∀ q r y, 6 ≤ r / 128 % 8 → P.N.Mb q r y = 0
  c0 : Draw δ ((2 ^ (P.lt + 6) / Fintype.card F) ^ 3 + 2 ^ 31 / Fintype.card K) P.c0
variable {P W} {δ : ℝ}
theorem m3 {t : List K} (l : 3 ≤ t.length) (A : ℕ → ℕ → K) : mle t (fun Y => A (Y % 2 ^ 3) (Y / 2 ^ 3)) = ∑ i ∈ range 8, eqT (t.take 3) i * mle (t.drop 3) (A i) := by
  rw [mle2 t l A, ← mle_sw, mle_eq, ip, show (t.take 3).length = 3 by simp [l]]; rfl
variable (h : P.OK δ)
include h
theorem X_mle {s : List K} (l : s.length = P.lt + 15) (z q) : mle s (skp P.C z (P.X W q)) = ∑ y ∈ range 16384, mle (s.drop (P.lt + 1)) (fun R => P.N.Mb q (P.gr R) y) * dot (2 ^ P.N.nb) (P.ω z s) (P.N.z W · y) := by
  have e : ∀ y, dot (2 ^ P.N.nb) (P.ω z s) (P.N.z W · y) = ∑ d ∈ range 256, P.C.lag 8 z d * ∑ i ∈ range 4, P.C.RV i * mle (s.take (P.lt + 1)) fun u => P.N.z W (P.bo i d u) y := fun y => by
    rw [ω, dot_push, sum_product]; refine sum_congr rfl fun d a => ?_
    rw [sum_product, mul_sum]; refine sum_congr rfl fun i b => ?_
    rw [mle_eq, ip, show (s.take (P.lt + 1)).length = P.lt + 1 by simp [l], mul_sum, mul_sum]; refine sum_congr rfl fun u c => ?_
    have := mem_range.1 a; have := mem_range.1 b; have := Nat.mod_lt u (Nat.two_pow_pos P.lt); have : u / 2 ^ P.lt < 2 := Nat.div_lt_of_lt_mul (pow_succ 2 _ ▸ mem_range.1 c)
    rw [Option.elim_some, trunc, if_pos (by rw [h.sz.2, pow_add, bo, bk]; dsimp only; omega)]; ring
  have f : ∀ i d, mle s (P.X W q i d) = ∑ y ∈ range 16384, mle (s.drop (P.lt + 1)) (fun R => P.N.Mb q (P.gr R) y) * mle (s.take (P.lt + 1)) fun u => P.N.z W (P.bo i d u) y := fun i d => by
    refine (mle2 s (by omega) fun u R => P.N.bl W q (P.gr R) (P.bo i d u)).trans ?_
    unfold Fr.bl dot; generalize range 16384 = s; simp only [mle_s', mle_s]
  unfold skp; simp only [mle_s, e, f]; generalize range 16384 = a, range 256 = b, range 4 = c
  simp only [mul_sum]; rw [sum_comm (s := a)]; exact sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
theorem lin {s t : List K} (l : s.length = P.lt + 15) (k : 3 ≤ t.length) (z μ a) : ip (P.N.nb + 8) (P.Ag μ a (t.take 3 ++ t)) W +
    ∑ b ∈ range 64, ip 8 (fun j => P.M a s (j + 256 * b)) (fun j => dot (2 ^ P.N.nb) (P.ω z s) fun k => P.N.cd (W (j + 256 * k)) b) =
    a * mle s (skp P.C z (P.X W 0)) + a ^ 2 * mle s (skp P.C z (P.X W 1)) + mle s (skp P.C z (P.X W 2)) + ∑ i ∈ range 4, a ^ ex (3 + i) * mle t (P.tb W i) +
      a ^ 5 * mle t (fun Y => P.N.gl W 3 (Y / 2 ^ 3)) + a ^ 9 * mle t (P.tc W μ) + a ^ 8 * mle (t.take 3) fun j => W (168 + j) := by
  have l3 : (t.take 3).length = 3 := by simp [k]
  have e1 : ∑ b ∈ range 64, ip 8 (fun j => P.M a s (j + 256 * b)) (fun j => dot (2 ^ P.N.nb) (P.ω z s) fun k => P.N.cd (W (j + 256 * k)) b) =
      a * mle s (skp P.C z (P.X W 0)) + a ^ 2 * mle s (skp P.C z (P.X W 1)) + mle s (skp P.C z (P.X W 2)) := by
    refine Eq.trans (sum_congr rfl fun b _ => sum_congr rfl fun j m => ?_) ((sum_split 256 64 fun y => P.M a s y * dot (2 ^ P.N.nb) (P.ω z s) (P.N.z W · y)).symm.trans ?_)
    · simp only [Fr.z, h.sz.1, Nat.not_lt_zero, if_false, dm (show j < 256 from mem_range.1 m)]
    simp only [X_mle h l, M]; rw [show 256 * 64 = 16384 from rfl]; generalize range 16384 = s
    simp only [sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have e2 : ip (P.N.nb + 8) (P.Ag μ a (t.take 3 ++ t)) W = ∑ q ∈ range 32, P.cf μ a (t.take 3 ++ t) q * mle (t.drop 3) (P.N.gl W q) + a ^ 8 * mle (t.take 3) fun j => W (168 + j) := by
    unfold Fr.gl; simp only [ip, Ag, add_mul, sum_add_distrib, mle_s', List.take_left' l3, show (t.take 3 ++ t).drop 6 = t.drop 3 by rw [← List.drop_drop (i := 3) (j := 3), List.drop_left' l3]]
    refine congrArg₂ _ ?_ ?_
    · simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
    · rw [mle_eq, ip, l3]; simp only [mul_assoc, ← mul_sum, sum_mul]; rw [sum_comm]
      refine congrArg _ (sum_congr rfl fun j m => ?_)
      have := mem_range.1 m; have := Nat.two_pow_pos P.N.nb
      simp only [ite_mul, zero_mul, sum_ite_eq', mem_range]; rw [if_pos (by rw [pow_add]; omega)]
  rw [e1, e2]; unfold tc
  simp only [sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, tb, mle_a, mle_m, mle_hi t k]
  rw [m3 k fun i y => if i = 0 then P.N.o 0 * P.N.gl W 8 y else 0, m3 k fun i y => P.N.o i * P.N.gl W (16 + i) y, m3 k fun i y => P.N.gl W (24 + i) y]
  simp [sum_range_succ, cf, Fr.cf, List.drop_left' l3, ex, Fr.o, mle_m, mle_c]; ring
theorem last_safe (hW : ∀ y, W y = ∑ b ∈ range 64, P.N.be b * P.N.cd (W y) b) {κ θ μ t r} (k : 3 ≤ t.1.length) (l : r.2.2.1.length = P.lt + 15)
    (y : r.2.2.2 ≠ mle r.2.2.1 (P.G κ θ r.1 r.2.1) * (mle r.2.2.1 (skp P.C r.2.1 (P.X W 0)) * mle r.2.2.1 (skp P.C r.2.1 (P.X W 1)) + mle r.2.2.1 (skp P.C r.2.1 (P.X W 2))) ∨
      t.2.1 ≠ ∑ i ∈ range 2, μ ^ (i + 1) * mle t.1 (P.tb W (2 * i)) * mle t.1 (P.tb W (2 * i + 1)) + mle t.1 (P.tc W μ) ∨ mle t.1 (fun Y => P.N.gl W 3 (Y / 2 ^ 3)) ≠ 0 ∨ mle t.1 (fun Y => W (168 + Y % 2 ^ 3) + x (Y % 2 ^ 3)) ≠ 0) :
    Safe δ (fun o => o.2.2 = [] ∧ o.2.1 ≠ ip (P.N.nb + 8) o.1 W) (P.last dE x κ θ μ t r) := fun v => safe_check fun c => by
  refine safe_chal (Fr.dr h.N (a := (9 : ℕ)) (by norm_num)) _ ?_ fun a z => Fr.tail_safe dE h.N hW z
  simp only [lin h l k]
  rw [mle_lo t.1 k fun j => W (168 + j) + x j, mle_a] at y
  generalize mle (t.1.take 3) x = x0, mle (t.1.take 3) (fun j => W (168 + j)) = w0, mle t.1 (P.tc W μ) = C, mle r.2.2.1 (skp P.C r.2.1 (P.X W 0)) = A0, mle r.2.2.1 (skp P.C r.2.1 (P.X W 1)) = A1,
    mle r.2.2.1 (skp P.C r.2.1 (P.X W 2)) = A2, mle t.1 (fun Y => P.N.gl W 3 (Y / 2 ^ 3)) = L at y ⊢
  refine le_trans (pr_mono fun a e => ?_) (pow_pr 9 ([dE v 2 - A2, dE v 0 - A0, dE v 1 - A1, dE v 3 - mle t.1 (P.tb W 0), dE v 4 - mle t.1 (P.tb W 1), -L, dE v 5 - mle t.1 (P.tb W 2), dE v 6 - mle t.1 (P.tb W 3), x0 - w0,
    t.2.1 + μ * dE v 3 * dE v 4 + μ ^ 2 * dE v 5 * dE v 6 - C].getD · 0) ?_)
  · simp only [sum_range_succ, sum_range_zero, ex, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero] at e ⊢; linear_combination e
  · by_contra g; push Not at g
    have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega); have g4 := g 4 (by omega); have g5 := g 5 (by omega); have g6 := g 6 (by omega); have g7 := g 7 (by omega); have g8 := g 8 (by omega); have g9 := g 9 (by omega)
    simp only [List.getD_cons_succ, List.getD_cons_zero, sub_eq_zero, neg_eq_zero] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9
    refine y.elim (fun y => y (g0 ▸ g1 ▸ g2 ▸ c)) fun y => y.elim (fun y => y ?_) fun y => y.elim (· g5) fun y => y (g8 ▸ CharTwo.add_self_eq_zero _)
    simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, mul_zero, zero_add, mul_one, ← g3, ← g4, ← g6, ← g7]
    linear_combination g9 - (μ * dE v 3 * dE v 4 + μ ^ 2 * dE v 5 * dE v 6) * two0 (K := K)
omit h in
theorem gl {y} (u : y < 2 ^ (P.lt + 15)) : y / 2 ^ (P.lt + 1) < 16384 := Nat.div_lt_of_lt_mul (by rwa [show 16384 = 2 ^ 14 from rfl, ← pow_add])
omit h in
theorem bd (y) : y % 2 ^ (P.lt + 1) / 2 ^ P.lt < 2 ∧ y % 2 ^ (P.lt + 1) % 2 ^ P.lt < 2 ^ P.lt := ⟨Nat.div_lt_of_lt_mul (pow_succ 2 P.lt ▸ Nat.mod_lt _ (by positivity)), Nat.mod_lt _ (by positivity)⟩
theorem el {y} (u : y < 2 ^ (P.lt + 15)) : P.ey y < 2 ^ (P.lt + 6) := by have := (h.gr _ (gl u)).1; have := P.bd y; rw [ey, gt, pow_add _ _ 6]; omega
theorem yinj {a b} (u : a < 2 ^ (P.lt + 15)) (v : b < 2 ^ (P.lt + 15)) (e : P.gt a % 64 = P.gt b % 64) (q : P.ey a = P.ey b) (q' : P.gt a / 128 % 8 = P.gt b / 128 % 8) : a = b := by
  have a1 := h.gr _ (gl u); have b1 := h.gr _ (gl v); have a2 := P.bd a; have b2 := P.bd b
  have g := ar a1.1 b1.1 a2.1 b2.1 e q q'
  exact Nat.ext_div_mod (a1.2.symm.trans (g.1 ▸ b1.2)) (Nat.ext_div_mod g.2.1 g.2.2)
theorem ysur {blk r} (l : blk < 2 ^ P.N.nb) (m : r < 16384) : ∃ i < 4, ∃ d < 256, ∃ y < 2 ^ (P.lt + 15), P.gt y = r ∧ P.bo i d (y % 2 ^ (P.lt + 1)) = blk := by
  rw [h.sz.2, pow_add] at l
  have a : blk / 2048 < 2 ^ P.lt := by omega
  have b : blk / 2048 + 2 ^ P.lt * (blk % 2) < 2 ^ (P.lt + 1) := by have := Nat.mul_le_mul_left (2 ^ P.lt) (show blk % 2 ≤ 1 by omega); omega
  have g := h.gr r m
  refine ⟨blk / 4 % 4, by omega, blk / 2 % 2 + 2 * (blk / 16 % 128), by omega, blk / 2048 + 2 ^ P.lt * (blk % 2) + 2 ^ (P.lt + 1) * P.gr r, ?_, by rw [gt, (dm b _).2, g.2], by rw [bo, (dm b _).1, (dm a _).1, (dm a _).2, bk]; omega⟩
  have := Nat.mul_le_mul_left (2 ^ (P.lt + 1)) g.1
  rw [show P.lt + 15 = P.lt + 1 + 14 from rfl, pow_add _ _ 14]; rw [Nat.mul_succ] at this; omega
theorem pack {E : ℕ → K} (bE : ∀ y, Bit (E y)) {y} (hy : y < 2 ^ (P.lt + 15)) (n : E y ≠ 0) : ∑ z ∈ range (2 ^ (P.lt + 15)), (if P.ey z = P.ey y ∧ P.gt z / 128 % 8 = P.gt y / 128 % 8 then P.N.be (P.gt z % 64) * E z else 0) ≠ 0 := fun z => by
  generalize hs : range (2 ^ (P.lt + 15)) = s at z
  have := h.N.be (a₁ := ({z ∈ s | (P.ey z = P.ey y ∧ P.gt z / 128 % 8 = P.gt y / 128 % 8) ∧ E z = 1}).image fun z => .ofNat _ (P.gt z)) (a₂ := ∅) (by
    beta_reduce; rw [sum_empty, ← z, sum_image fun a u b v e => ?_, sum_filter]
    · exact sum_congr rfl fun z _ => by rcases bE z with e | e <;> simp [e]
    · obtain ⟨u, u', -⟩ := mem_filter.1 u; obtain ⟨v, v', -⟩ := mem_filter.1 v
      exact yinj h (mem_range.1 (hs ▸ u)) (mem_range.1 (hs ▸ v)) (congrArg Fin.val e) (u'.1.trans v'.1.symm) (u'.2.trans v'.2.symm))
  exact filter_eq_empty_iff.1 (image_eq_empty.1 this) (hs ▸ mem_range.2 hy) ⟨⟨rfl, rfl⟩, (bE y).resolve_left n⟩
theorem cc_eq (κ : K) (E a i d) : mle (kr κ (P.lt + 6)) (P.cc E a i d) = ∑ y ∈ range (2 ^ (P.lt + 15)), cm P.N.be a (P.gt y / 128 % 8) * P.N.be (P.gt y % 64) * eqT (kr κ (P.lt + 6)) (P.ey y) * E i d y := by
  rw [mle_eq, ip, OracleLayers.kr_len]; simp only [cc, mul_sum]; rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]; refine sum_congr rfl fun y w => ?_
  rw [sum_eq_single (P.ey y) (fun e _ n => by simp [n.symm]) (by simp [el h (mem_range.1 w)]), sum_eq_single (P.gt y / 128 % 8) (fun e _ n => by simp [n.symm]) (by simp; omega), if_pos ⟨rfl, rfl⟩]; ring
theorem CF_eq (κ : Fin 8 → F) (θ E) : mle (kr θ (3 + (2 + 8))) (fun I => mle (kr (ι (κ (.ofNat _ (I % 2 ^ 3)))) (P.lt + 6)) (P.cc E (I % 2 ^ 3) (I / 2 ^ 3 % 2 ^ 2) (I / 2 ^ 3 / 2 ^ 2))) =
    CF (P.lt + 15) (eqT (kr (θ ^ 2 ^ 3) 2)) (eqT (kr ((θ ^ 2 ^ 3) ^ 2 ^ 2) 8)) (P.Wt κ θ) E := by
  rw [kr13 fun a i d => mle (kr (ι (κ (.ofNat _ a))) (P.lt + 6)) (P.cc E a i d)]; simp only [cc_eq h]
  refine sum_congr rfl fun d _ => congrArg _ (sum_congr rfl fun i _ => congrArg _ ?_)
  unfold ip Wt; rw [show 2 ^ 3 = 8 from rfl]; generalize range 8 = s, range (2 ^ (P.lt + 15)) = t
  simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
/-- the bit rows -/
theorem bit_rows_bound {blk r} (l : blk < 2 ^ P.N.nb) (m : r < 16384) (n : P.N.bl W 0 r blk * P.N.bl W 1 r blk ≠ P.N.bl W 2 r blk) : (pr fun c : (Fin 8 → F) × K × K => CF (P.lt + 15) (eqT (kr (c.2.1 ^ 2 ^ 3) 2)) (eqT (kr ((c.2.1 ^ 2 ^ 3) ^ 2 ^ 2) 8)) (P.Wt c.1 c.2.1)
    (fun i d y => P.X W 0 i d y * P.X W 1 i d y + P.X W 2 i d y) = 0) ≤ (2 ^ (P.lt + 6) / Fintype.card F) ^ 3 + 2 ^ 31 / Fintype.card K := by
  generalize hE : (fun i d y => P.X W 0 i d y * P.X W 1 i d y + P.X W 2 i d y) = E
  have bE : ∀ i d y, Bit (E i d y) := fun i d y => hE ▸ ((Fr.bl_bit h.N ..).mul (Fr.bl_bit h.N ..)).add (Fr.bl_bit h.N ..)
  obtain ⟨i, hi, d, hd, y, hy, rfl, rfl⟩ := ysur h l m
  have b6 : P.gt y / 128 % 8 < 6 := not_le.1 fun z => n (by simp only [Fr.bl, dot, h.mb _ _ _ z, zero_mul, sum_const_zero])
  replace n : E i d y ≠ 0 := hE ▸ fun z => n (CharTwo.add_eq_zero.1 z)
  have bi : ∀ i < 64, ∀ T : Finset (Fin 64), ∑ j ∈ T, P.N.be j = P.N.be i → T = {.ofNat _ i} := fun i u T e => h.N.be (by simpa [Nat.mod_eq_of_lt u] using e)
  obtain ⟨g, g1, g2⟩ := mds (x := P.N.be) (E := fun b => ∑ z ∈ range (2 ^ (P.lt + 15)), if P.ey z = P.ey y ∧ P.gt z / 128 % 8 = b then P.N.be (P.gt z % 64) * E i d z else 0)
    (fun i u e => singleton_ne_empty _ (bi i (by omega) ∅ e.symm).symm) (fun i u j v e => by simpa [Fin.ext_iff, Nat.mod_eq_of_lt (show j < 64 by omega)] using bi j (by omega) {⟨i, by omega⟩} (by simpa using e)) b6 (pack h (bE i d) hy n)
  simp only [← CF_eq h]; exact small (P.cc E) g1 hi hd fun j => ⟨_, el h hy, g2 j⟩
/-- The wide front: a table that breaks a row ends in a false claim -/
theorem frontW_safe (hW : ∀ y, W y = ∑ b ∈ range 64, P.N.be b * P.N.cd (W y) b) (n : ¬ P.N.Rel x W) : Safe δ (fun o => o.2.2 = [] ∧ o.2.1 ≠ ip (P.N.nb + 8) o.1 W) (P.frontW dE x) := by
  have d2 := Fr.dr h.N (a := 2) (by norm_num); have e0 := h.N.e0
  have l3 : (P.N.r6.drop 3).length = 3 := by simp [h.N.r6.1]
  have rl : ∀ p, (P.N.r6.drop 3 ++ kr p (P.N.nb + 2)).length = 3 + (P.N.nb + 2) := fun p => by rw [List.length_append, l3, OracleLayers.kr_len]
  have nz := fun p f (z : ∃ i < 2 ^ (3 + (P.N.nb + 2)), f i ≠ 0) => er_nz dE d2 (P.N.r6.drop 3 ++ kr p (P.N.nb + 2)) f 0 [] ((rl p).symm ▸ z)
  by_cases b : ∀ blk < 2 ^ P.N.nb, ∀ r < 16384, P.N.bl W 0 r blk * P.N.bl W 1 r blk = P.N.bl W 2 r blk; swap
  · push Not at b; obtain ⟨blk, l, r, m, b⟩ := b
    exact safe_chal h.c0 _ (bit_rows_bound h l m b) fun c z => (nz _ 1 ⟨0, by positivity, one_ne_zero⟩).bind fun t y => (core_safe dE h.C h.sm h.N.ch (fun _ _ _ => Fr.bl_bit h.N ..) (fun _ _ _ => Fr.bl_bit h.N ..)
      (fun _ _ _ => Fr.bl_bit h.N ..) z).bind fun r u => last_safe dE x h hW (by rw [y.1, rl]; omega) u.1 (.inl u.2)
  by_cases a : ∃ r < 2 ^ (P.N.nb + 2), P.N.gl W 3 r ≠ 0
  · obtain ⟨r, m, a⟩ := a
    exact safe_chal0 e0 fun c => (nz _ (fun Y => P.N.gl W 3 (Y / 2 ^ 3)) ⟨2 ^ 3 * r, by rw [pow_add]; omega, by rwa [Nat.mul_div_cancel_left _ (by omega)]⟩).bind fun t y => (core_len dE e0 _).bind fun r u =>
      last_safe dE x h hW (by rw [y.1, rl]; omega) u (.inr (.inr (.inl y.2)))
  by_cases p : ∃ j < 8, W (168 + j) + x j ≠ 0
  · obtain ⟨j, m, p⟩ := p
    exact safe_chal0 e0 fun c => (nz _ (fun Y => W (168 + Y % 2 ^ 3) + x (Y % 2 ^ 3)) ⟨j, by have := Nat.two_pow_pos (P.N.nb + 2); rw [pow_add]; omega, by rwa [Nat.mod_eq_of_lt (show j < 2 ^ 3 from m)]⟩).bind fun t y => (core_len dE e0 _).bind fun r u =>
      last_safe dE x h hW (by rw [y.1, rl]; omega) u (.inr (.inr (.inr y.2)))
  push Not at a p
  let e : ℕ → ℕ → K := fun j y => if j = 0 then 0 else if j = 1 then P.N.gl W 0 y * P.N.gl W 1 y + P.N.gl W 2 y else ∑ k ∈ range 8, P.N.gl W (16 + k) y * P.N.gl W (24 + k) y + P.N.gl W 8 y
  have q : ∃ j < 3, ∃ y < 2 ^ (P.N.nb + 2), e j y ≠ 0 := by
    by_contra z; push Not at z
    exact n ⟨b, fun r m => ⟨CharTwo.add_eq_zero.1 (z 1 (by omega) r m), a r m, CharTwo.add_eq_zero.1 (z 2 (by omega) r m)⟩, fun j m => by rw [h.sz.1]; exact CharTwo.add_eq_zero.1 (p j m)⟩
  refine safe_chal h.c0 (fun c => ∑ j ∈ range 3, (c.2.2 ^ 2 ^ (P.N.nb + 2)) ^ j * mle (kr c.2.2 (P.N.nb + 2)) (e j) = 0) (pr_prod (by positivity) fun _ => pr_prod (by positivity) fun _ => (OracleLayers.kron q).trans (le_add_of_nonneg_of_le (by positivity) ?_))
    fun c z => (er_safe dE d2 (range 2) (fun i => (c.2.2 ^ 2 ^ (P.N.nb + 2)) ^ (i + 1)) 0 _ (fun i => P.tb W (2 * i)) (fun i => P.tb W (2 * i + 1)) (P.tc W _) 0 [] fun u => z ?_).bind fun t y => (core_len dE e0 _).bind fun r u =>
      last_safe dE x h hW (by rw [y.1, rl]; omega) u (.inr (.inl (by simpa only [pdot_zero, zero_add] using y.2)))
  · gcongr; have := Nat.pow_le_pow_right two_pos h.N.nb.1; exact_mod_cast (by rw [pow_add]; omega : 2 ^ (P.N.nb + 2) * 3 ≤ 2 ^ 31)
  rw [pdot_nil, zero_add, OracleLayers.mle_app, l3] at u; rw [← mle_s]; refine Eq.trans (congrArg _ (funext fun y => ?_)) u.symm
  generalize c.2.2 ^ 2 ^ (P.N.nb + 2) = μ
  have : mle (P.N.r6.drop 3) (fun k => P.N.o k * P.N.gl W (16 + k) y * P.N.gl W (24 + k) y + if k = 0 then P.N.o 0 * P.N.gl W 8 y else 0) = ∑ k ∈ range 8, P.N.gl W (16 + k) y * P.N.gl W (24 + k) y + P.N.gl W 8 y := by
    rw [mle_eq, ip, l3, sum_congr rfl (g := fun k => P.N.gl W (16 + k) y * P.N.gl W (24 + k) y + if k = 0 then P.N.gl W 8 y else 0) fun k m => by
      have := h.N.r6.2.1 k (mem_range.1 m); unfold Fr.o; split
      · next q => subst q; field_simp
      · field_simp; ring, sum_add_distrib, sum_ite_eq', if_pos (by simp)]; rfl
  simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, e, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ← this, mul_zero, zero_add]
  rw [← mle_c (P.N.gl W 0 y * P.N.gl W 1 y + P.N.gl W 2 y) (P.N.r6.drop 3), ← mle_m, ← mle_m, ← mle_a]
  refine mle_cg fun x m => ?_
  rw [l3] at m; simp only [tb, tc, dm m]; ring
#print axioms frontW_safe
end Wf
end RecursiveVerifier
