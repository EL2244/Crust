import RecursiveVerifier.PaddedRounds
/-! The narrow front (one lane, no region). Words y = word + 256 block; W holds elements of the subfield. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP
section
variable {K Msg Cell ι : Type} [Field K] [Fintype K] [CharP K 2]
theorem mle_cg {r : List K} {f g : ℕ → K} (h : ∀ i < 2 ^ r.length, f i = g i) : mle r f = mle r g := by
  rw [mle_eq, mle_eq]; exact sum_congr rfl fun i m => by rw [h i (mem_range.1 m)]
theorem mle_c (c : K) : ∀ r : List K, mle r (fun _ => c) = c
  | [] => rfl
  | x :: r => by rw [mle, folds_cons, show fold x (fun _ => c) = fun _ => c from funext fun _ => by simp [TowerProofs.fold]]; exact mle_c c r
theorem mle_s (s : Finset ι) (c : ι → K) (f : ι → ℕ → K) (r) : mle r (fun i => ∑ k ∈ s, c k * f k i) = ∑ k ∈ s, c k * mle r (f k) := folds_sum s c f r 0
theorem mle_s' (s : Finset ι) (c : ι → K) (f : ι → ℕ → K) (r) : mle r (fun i => ∑ k ∈ s, f k i * c k) = ∑ k ∈ s, mle r (f k) * c k := by simp only [mul_comm _ (c _), mle_s]
theorem mle_a (r) (f g : ℕ → K) : mle r (fun i => f i + g i) = mle r f + mle r g := mle_add r f g
theorem mle_m (r : List K) (a : K) (f) : mle r (fun i => a * f i) = a * mle r f := by simpa using mle_lin r f 0 a 0
theorem mle_sw (a b : List K) (G : ℕ → ℕ → K) : mle a (fun x => mle b (G x)) = mle b fun y => mle a (G · y) := by
  rw [mle_eq a]; simp only [mle_eq a, ip, mle_s]
theorem mle2 (t : List K) {k} (h : k ≤ t.length) (G : ℕ → ℕ → K) : mle t (fun X => G (X % 2 ^ k) (X / 2 ^ k)) = mle (t.drop k) fun y => mle (t.take k) (G · y) := by
  have l : (t.take k).length = k := by simp [h]
  conv_lhs => rw [← List.take_append_drop k t, OracleLayers.mle_app, l]
  exact congrArg _ (funext fun y => mle_cg fun i m => by rw [l] at m; rw [(dm m y).1, (dm m y).2])
theorem mle_hi (t : List K) {k} (h : k ≤ t.length) (g : ℕ → K) : mle t (fun X => g (X / 2 ^ k)) = mle (t.drop k) g := by rw [mle2 t h fun _ y => g y]; simp only [mle_c]
theorem mle_lo (t : List K) {k} (h : k ≤ t.length) (g : ℕ → K) : mle t (fun X => g (X % 2 ^ k)) = mle (t.take k) g := by rw [mle2 t h fun x _ => g x, mle_c]
theorem mle_mid (t : List K) (h : 6 ≤ t.length) (G : ℕ → ℕ → K) : mle t (fun X => G (X / 8 % 8) (X / 64)) = ∑ i ∈ range 8, eqT ((t.drop 3).take 3) i * mle (t.drop 6) (G i) := by
  have l : ((t.drop 3).take 3).length = 3 := by simp; omega
  rw [show (fun X => G (X / 8 % 8) (X / 64)) = fun X => (fun Y => G (Y % 2 ^ 3) (Y / 2 ^ 3)) (X / 2 ^ 3) from funext fun X => by simp [Nat.div_div_eq_div_mul],
    mle_hi t (k := 3) (by omega) fun Y => G (Y % 2 ^ 3) (Y / 2 ^ 3), mle2 _ (by simp; omega), List.drop_drop, ← mle_sw, mle_eq, ip, l]; rfl
theorem mle_deg {d} (r : List K) {f : K → ℕ → K} (h : ∀ i, Deg d (f · i)) : Deg d fun y => mle r (f y) := by simp only [mle_eq, ip]; exact Deg.sum _ fun i _ => (h i).cmul _
variable (dE : Msg → ℕ → K) {ch : Cell → Option K} [Fintype Cell] {ε : ℝ}
theorem er_safe (d : Draw ε (2 / Fintype.card K) ch) (s : Finset ι) (w : ι → K) (p : ℕ → K) : ∀ (r : List K) (A B : ι → ℕ → K) (C : ℕ → K) c l, c ≠ pdot l p + mle r (fun X => ∑ k ∈ s, w k * A k X * B k X + C X) →
    Safe ε (fun o => o.1.length = r.length ∧ o.2.1 ≠ pdot o.2.2 p + (∑ k ∈ s, w k * mle o.1 (A k) * mle o.1 (B k) + mle o.1 C)) (er dE ch r c l)
  | [], _, _, _, _, _, i => ⟨rfl, i⟩
  | r :: t, A, B, C, c, l, i => fun e => by
    refine safe_chal d _ ?_ fun y z => (er_safe d s w p t (fun k => fold y (A k)) (fun k => fold y (B k)) (fold y C) _ _ z).bind fun o x => ⟨congrArg (· + 1) x.1, x.2⟩
    have y2 : Deg 2 fun y : K => r + y * y := (Deg.const _).add (Deg.id.mul Deg.id)
    have y1 : Deg 2 fun y : K => r + y := (Deg.const _).add (Deg.id.le one_le_two)
    simp only [pdot_two]
    refine le_trans (Deg.pr (d := 2) ((Deg.const _).add ((y1.mulc _).add (y2.mulc _))) ((((Deg.const _).add (y1.mulc _)).add (y2.mulc _)).add (mle_deg t fun X =>
      (Deg.sum _ fun k _ => ((fold_deg _ _).cmul _).mul (fold_deg _ _)).add ((fold_deg _ _).le one_le_two))) fun q => i ?_) (by simp)
    have e0 := congrFun q 0; have e1 := congrFun q 1
    simp only [fold_zero, fold_one] at e0 e1
    rw [show ∀ F : ℕ → K, mle (r :: t) F = mle t fun X => (1 - r) * F (2 * X) + r * F (2 * X + 1) from fun F => congrArg (mle t) (funext fun X => by simp only [TowerProofs.fold]; ring), mle_lin]
    linear_combination (1 - r) * e0 + r * e1 + r * (p l.length + p (l.length + 1) - dE e 0 - dE e 1) * two0 (K := K)
theorem er_nz (d : Draw ε (2 / Fintype.card K) ch) : ∀ (r : List K) (f : ℕ → K) c l, (∃ i < 2 ^ r.length, f i ≠ 0) → Safe ε (fun o => o.1.length = r.length ∧ mle o.1 f ≠ 0) (er dE ch r c l)
  | [], f, _, _, ⟨i, a, b⟩ => ⟨rfl, by obtain rfl : i = 0 := by simpa using a
                                       exact b⟩
  | r :: t, f, c, l, i => fun _ => safe_chal d _ ((fold_nz (N := 2 ^ t.length) (by rwa [List.length_cons, pow_succ'] at i)).trans (by gcongr; norm_num)) fun _ z =>
      (er_nz d t _ _ _ (not_not.1 z)).bind fun _ x => ⟨congrArg (· + 1) x.1, x.2⟩
theorem moore64 {b : ℕ → K} (h : Function.Injective fun T : Finset (Fin 64) => ∑ i ∈ T, b i) {e : ℕ → K} (n : ∃ c < 64, e c ≠ 0) : ∃ j < 64, ∑ c ∈ range 64, b c * e c ^ 2 ^ j ≠ 0 := by
  by_contra x; push Not at x
  obtain ⟨c, hc, n⟩ := n
  choose γ hγ using fun (j i : Fin 64) => (Finite.surjective_of_injective (LeafProofGame.frob_inj (F := K) j)) (b i)
  refine n (congrFun (LeafProofGame.moore_inj 63 (fun i => b i) h γ hγ (fun i => e i) fun j => ?_) ⟨c, hc⟩)
  apply LeafProofGame.frob_inj (j : ℕ)
  have := x j j.2
  rw [← Fin.sum_univ_eq_sum_range (fun c => b c * e c ^ 2 ^ (j : ℕ))] at this
  simp only at hγ
  simp only [fr_sum, mul_pow, hγ, this]; exact (zero_pow (by positivity)).symm
theorem lin_pr (c : K) {D : ℕ → K} (h : ∃ j < 32, D j ≠ 0) : (pr fun x : K => c + ∑ j ∈ range 32, x ^ 2 ^ j * D j = 0) ≤ 2 ^ 31 / Fintype.card K := by
  obtain ⟨j, j1, j2⟩ := h
  refine le_trans (pr_mono fun x e => ?_) ((poly_pr (d := 2 ^ 31) (P := Polynomial.C c + ∑ j ∈ range 32, Polynomial.monomial (2 ^ j) (D j)) ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j u => (Polynomial.natDegree_monomial_le _).trans (Nat.pow_le_pow_right two_pos (by have := mem_range.1 u; omega))))) fun e => j2 ?_).trans (by norm_num))
  · simpa only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finset_sum, Polynomial.eval_monomial, mul_comm (D _)] using e
  · simpa [Polynomial.coeff_monomial, Polynomial.coeff_C, j1] using congrArg (Polynomial.coeff · (2 ^ j)) e
/-- the two coins of the ring switch -/
theorem ring_pr (c : K) {D : ℕ → K} (h : c ≠ 0 ∨ ∃ j < 64, D j ≠ 0) : (pr fun g : K × K => c + ∑ j ∈ range 64, (if j < 32 then g.1 else g.2) ^ 2 ^ j * D j = 0) ≤ 2 ^ 31 / Fintype.card K := by
  have sp : ∀ g : K × K, ∑ j ∈ range 64, (if j < 32 then g.1 else g.2) ^ 2 ^ j * D j = ∑ j ∈ range 32, g.1 ^ 2 ^ j * D j + ∑ j ∈ range 32, (g.2 ^ 2 ^ 32) ^ 2 ^ j * D (32 + j) := fun g => by
    rw [show 64 = 32 + 32 from rfl, sum_range_add]
    exact congrArg₂ _ (sum_congr rfl fun j m => by rw [if_pos (mem_range.1 m)]) (sum_congr rfl fun j _ => by rw [if_neg (by omega), ← pow_mul, ← pow_add])
  simp only [sp]
  by_cases a : ∃ j < 32, D j ≠ 0
  · rw [pr_swap]; exact pr_prod (by positivity) fun y => le_trans (pr_mono fun x e => by rw [← e]; ring) (lin_pr (c + ∑ j ∈ range 32, (y ^ 2 ^ 32) ^ 2 ^ j * D (32 + j)) a)
  by_cases b : ∃ j < 32, D (32 + j) ≠ 0
  · refine pr_prod (by positivity) fun y => le_trans (le_of_eq ?_) (lin_pr (c + ∑ j ∈ range 32, y ^ 2 ^ j * D j) b)
    rw [← pr_equiv (Equiv.ofBijective (fun z : K => z ^ 2 ^ 32) (Finite.injective_iff_bijective.1 (LeafProofGame.frob_inj 32))) fun x => c + _ + ∑ j ∈ range 32, x ^ 2 ^ j * D (32 + j) = 0]
    simp only [add_assoc]; rfl
  push Not at a b
  rw [pr_false fun g e => ?_]; · positivity
  rw [sum_eq_zero fun j m => by rw [a j (mem_range.1 m), mul_zero], sum_eq_zero fun j m => by rw [b j (mem_range.1 m), mul_zero], add_zero, add_zero] at e
  exact h.elim (· e) fun ⟨j, l, n⟩ => n (by by_cases q : j < 32; exacts [a j q, by have := b (j - 32) (by omega); rwa [show 32 + (j - 32) = j by omega] at this])
end
/-- Mb q row (word + 256 bit) = block matrices; Mg slot row column = glue; zb = blocks of the zone; n5 = k0 + 5; om = skip points; r6 = the fixed point; be, cd = basis and bits of words -/
structure Fr (K Cell : Type) where
  (nb zb n5 star : ℕ)
  zk : Bool
  (Mb Mg : ℕ → ℕ → ℕ → K)
  (om be : ℕ → K)
  r6 : List K
  cd : K → ℕ → K
  ch : Cell → Option K
  c2 : Cell → Option (K × K)
variable {K Msg Cell : Type} [Field K] [Fintype K] [CharP K 2]
namespace Fr
variable (N : Fr K Cell) (dE : Msg → ℕ → K) (x W : ℕ → K)
def z (blk y : ℕ) : K := if blk < N.zb then 0 else N.cd (W (y % 256 + 256 * blk)) (y / 256)
def bl (q r blk : ℕ) : K := dot 16384 (N.Mb q r) (N.z W blk)
def gl (q r : ℕ) : K := ip (N.nb + 8) (N.Mg q r) W
/-- the rows: bits, mul, lin, dot, pub -/
def Rel : Prop := (∀ blk < 2 ^ N.nb, ∀ r < 16384, N.bl W 0 r blk * N.bl W 1 r blk = N.bl W 2 r blk) ∧
  (∀ r < 2 ^ (N.nb + 2), N.gl W 0 r * N.gl W 1 r = N.gl W 2 r ∧ N.gl W 3 r = 0 ∧ ∑ i ∈ range 8, N.gl W (16 + i) r * N.gl W (24 + i) r = N.gl W 8 r) ∧ ∀ j < 8, W (256 * N.zb + 168 + j) = x j
def s6 (u : K) : K := ∏ j ∈ range 64, (u + N.om j)
def lag (u : K) (i : ℕ) : K := ∏ j ∈ (range 64).erase i, (u + N.om j) * (N.om j + N.om i)⁻¹
/-- slot coefficients -/
def cf (μ a : K) (t : List K) (q : ℕ) : K := let e := eqT ((t.drop 3).take 3); let o := fun i => (eqT (N.r6.drop 3) i)⁻¹
  if q < 4 then [a ^ 3, a ^ 4, μ, a ^ 5].getD q 0 else if q = 8 then μ ^ 2 * e 0 * o 0 else if q < 16 then 0 else if q < 24 then a ^ 6 * e (q - 16) * o (q - 16) else a ^ 7 * e (q - 24)
/-- the table under v1 -/
def M (u a : K) (t : List K) (y : ℕ) : K := ∑ i ∈ range 64, N.lag u i * ∑ q ∈ range 3, [a, a ^ 2, 1].getD q 0 * mle (t.take 8) fun j => N.Mb q (256 * i + j) y
/-- the table under v2, and the public words -/
def Ag (μ a : K) (t : List K) (y : ℕ) : K := ∑ q ∈ range 32, N.cf μ a t q * mle (t.drop 6) (N.Mg q · y) + a ^ 8 * ∑ j ∈ range 8, if y = 256 * N.zb + 168 + j then eqT (t.take 3) j else 0
def wt (u : List K) (l2 : K) (y : ℕ) : K := (if y < 256 * N.zb then 0 else eqT u y) + l2 * if y / 2 ^ N.n5 = 2 then eqT (u.take N.n5) (y % 2 ^ N.n5) else 0
/-- a round of the hiding shape alone: n elements at the powers 1..n of the coin; else the coin is 0 -/
def zr (n : ℕ) (c : K) (l : List K) : IP Msg Cell (K × K × List K) := if N.zk then
  send (3 * n) fun m => chal N.ch fun y => .ret (y, c + ∑ i ∈ range n, y ^ (i + 1) * dE m i, l ++ (List.range n).map fun i => y ^ (i + 1)) else .ret (0, c, l)
def ex (i : ℕ) : ℕ := [1, 2, 3, 4, 6, 7].getD i 0
/-- the ring rounds; w = the word rounds -/
noncomputable def ring (μ u a : K) (t : List K) (w : List K × K × List K) : IP Msg Cell ((ℕ → K) × K × List K) :=
  (N.zr dE 1 w.2.1 w.2.2).bind fun l2 => send 192 fun s => chal N.c2 fun g => let sg := fun j => if j < 32 then g.1 else g.2
  .ret (fun y => w.1.prod * N.Ag μ a t y + ∑ j ∈ range 64, (sg j * N.wt (w.1 ++ t.drop 8) l2.1 y) ^ 2 ^ j + if y = N.star then l2.1 else 0,
    l2.2.1 + ∑ b ∈ range 64, mle w.1 (fun j => N.M u a t (j + 256 * b)) * dE s b + ∑ j ∈ range 64, sg j ^ 2 ^ j * ∑ b ∈ range 64, N.be b * dE s b ^ 2 ^ j, l2.2.2)
/-- the middle rounds; t = the rounds of er -/
noncomputable def mid (μ u : K) (t : List K × K × List K) : IP Msg Cell ((ℕ → K) × K × List K) :=
  (N.zr dE 2 t.2.1 t.2.2).bind fun n3 => send 18 fun v => chal N.ch fun a =>
  (sr dE N.ch 8 (n3.2.1 + ∑ l ∈ range 3, μ ^ l * dE v (2 * l) * dE v (2 * l + 1) + ∑ i ∈ range 6, a ^ ex i * dE v i + a ^ 8 * mle (t.1.take 3) x) (n3.2.2 ++ (List.range 6).map fun i => n3.1 * a ^ ex i)).bind (N.ring dE μ u a t.1)
/-- ends in the claim c = pads + <A, W>; returns A, c and the pad weights -/
noncomputable def front : IP Msg Cell ((ℕ → K) × K × List K) := chal N.ch fun p => send 189 fun R => chal N.ch fun u =>
  (er dE N.ch (N.r6 ++ OracleLayers.kr p (N.nb + 2)) (∑ j ∈ range 63, u ^ j * N.s6 u * dE R j) ((List.range 63).map fun j => u ^ j * N.s6 u)).bind (N.mid dE x (p ^ 2 ^ (N.nb + 2)) u)
variable [Fintype Cell]
structure OK (δ : ℝ) : Prop where
  ch : Draw δ (2 ^ 31 / Fintype.card K) N.ch
  c2 : Draw δ (2 ^ 31 / Fintype.card K) N.c2
  e0 : 0 ≤ δ
  nb : N.nb ≤ 20 ∧ N.zb < 2 ^ N.nb
  om : Set.InjOn N.om (range 64)
  r6 : N.r6.length = 6 ∧ (∀ i < 8, eqT (N.r6.drop 3) i ≠ 0) ∧ ∀ e : ℕ → K, (∀ j, Bit (e j)) → mle N.r6 e = 0 → ∀ j < 64, e j = 0
  mb : ∀ q r y, Bit (N.Mb q r y)
  cd : ∀ a b, Bit (N.cd a b)
  be : Function.Injective fun T : Finset (Fin 64) => ∑ i ∈ T, N.be i
variable {N W} {δ : ℝ}
variable (N W)
def T0 (u : K) (q X : ℕ) : K := ∑ i ∈ range 64, N.lag u i * N.bl W q (256 * i + X % 2 ^ 8) (X / 2 ^ 8)
def o (i : ℕ) : K := (eqT (N.r6.drop 3) i)⁻¹
def tb (u : K) : ℕ → ℕ → K
  | 0 => N.T0 W u 0 | 1 => N.T0 W u 1 | 2 => fun X => N.gl W 0 (X / 2 ^ 6) | 3 => fun X => N.gl W 1 (X / 2 ^ 6)
  | 4 => fun X => N.o (X / 8 % 8) * N.gl W (16 + X / 8 % 8) (X / 64) | _ => fun X => N.gl W (24 + X / 8 % 8) (X / 64)
def tc (μ u : K) (X : ℕ) : K := N.T0 W u 2 X + μ * N.gl W 2 (X / 2 ^ 6) + μ ^ 2 * if X / 8 % 8 = 0 then N.o 0 * N.gl W 8 (X / 64) else 0
def E (p u : K) : K := mle (N.r6 ++ OracleLayers.kr p (N.nb + 2)) fun X => ∑ l ∈ range 3, (p ^ 2 ^ (N.nb + 2)) ^ l * N.tb W u (2 * l) X * N.tb W u (2 * l + 1) X + N.tc W (p ^ 2 ^ (N.nb + 2)) u X
def zx (t : List K) (b j : ℕ) : K := mle (t.drop 8) (N.z W · (j + 256 * b))
def S (u : List K) (y : K) (b : ℕ) : K := ip (N.nb + 8) (N.wt u y) fun Y => N.cd (W Y) b
def st (y : K) : K := ip (N.nb + 8) (fun Y => if Y = N.star then y else 0) W
variable {N W}
theorem lag_deg (i) (m : i ∈ range 64) : Deg 63 (N.lag · i) := by
  have := Deg.prod ((range 64).erase i) (f := fun j u => (u + N.om j) * (N.om j + N.om i)⁻¹) fun j _ => (Deg.id.add (Deg.const _)).mulc _
  rwa [card_erase_of_mem m, card_range] at this
theorem T0_deg (q X) : Deg 63 (N.T0 W · q X) := Deg.sum _ fun i m => (lag_deg i m).mulc _
theorem E_deg (p) : Deg 126 (N.E W p) := mle_deg _ fun X => by
  simp only [sum_range_succ, sum_range_zero, tb, tc]
  exact ((((Deg.const _).add (((T0_deg 0 X).cmul _).mul (T0_deg 1 X))).add (Deg.const _)).add (Deg.const _)).add ((((T0_deg 2 X).le (by norm_num)).add (Deg.const _)).add (Deg.const _))
theorem T0_mle {t : List K} (l : 8 ≤ t.length) (u q) : mle t (N.T0 W u q) = ∑ i ∈ range 64, N.lag u i * ∑ y ∈ range 16384, mle (t.take 8) (fun j => N.Mb q (256 * i + j) y) * mle (t.drop 8) (N.z W · y) := by
  unfold T0; rw [mle_s]; refine sum_congr rfl fun i _ => congrArg _ ?_
  rw [mle2 t l fun j b => N.bl W q (256 * i + j) b]; unfold bl dot; generalize range 16384 = s; simp only [mle_s', mle_s]
theorem M_eq {t : List K} (l : 8 ≤ t.length) (u a) : ∑ b ∈ range 64, ip (0 + 8) (fun j => N.M u a t (j + 256 * b)) (N.zx W t b) = a * mle t (N.T0 W u 0) + a ^ 2 * mle t (N.T0 W u 1) + mle t (N.T0 W u 2) := by
  have := sum_split 256 64 fun y => N.M u a t y * mle (t.drop 8) (N.z W · y)
  refine Eq.trans this.symm ?_
  simp only [T0_mle l, M]; rw [show 256 * 64 = 16384 from rfl]; generalize range 16384 = s, range 64 = s'
  simp only [sum_range_succ, sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, sum_mul, mul_sum, ← sum_add_distrib]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem Ag_eq (z : N.zb < 2 ^ N.nb) {t : List K} (l : 3 ≤ t.length) (μ a) : ip (N.nb + 8) (N.Ag μ a t) W = ∑ q ∈ range 32, N.cf μ a t q * mle (t.drop 6) (N.gl W q) + a ^ 8 * mle (t.take 3) fun j => W (256 * N.zb + 168 + j) := by
  unfold gl; simp only [ip, Ag, add_mul, sum_add_distrib, mle_s']
  refine congrArg₂ _ ?_ ?_
  · simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
  · rw [mle_eq, ip, show (t.take 3).length = 3 by simp [l]]; simp only [mul_assoc, ← mul_sum, sum_mul]; rw [sum_comm]
    refine congrArg _ (sum_congr rfl fun j m => ?_)
    have := mem_range.1 m
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_range]; rw [if_pos (by rw [pow_add]; omega)]
theorem lin (z : N.zb < 2 ^ N.nb) {t : List K} (l : 8 ≤ t.length) (μ u a) : ip (N.nb + 8) (N.Ag μ a t) W + ∑ b ∈ range 64, ip (0 + 8) (fun j => N.M u a t (j + 256 * b)) (N.zx W t b) =
    mle t (N.tc W μ u) + ∑ i ∈ range 6, a ^ ex i * mle t (N.tb W u i) + a ^ 5 * mle t (fun X => N.gl W 3 (X / 2 ^ 6)) + a ^ 8 * mle (t.take 3) fun j => W (256 * N.zb + 168 + j) := by
  rw [M_eq l, Ag_eq z (by omega)]; unfold tc
  simp only [sum_range_succ _ 5, sum_range_succ _ 4, sum_range_succ _ 3, sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, tb, mle_a, mle_m, mle_hi t (show 6 ≤ t.length by omega)]
  rw [mle_mid t (by omega) fun i y => if i = 0 then N.o 0 * N.gl W 8 y else 0, mle_mid t (by omega) fun i y => N.o i * N.gl W (16 + i) y, mle_mid t (by omega) fun i y => N.gl W (24 + i) y]
  simp [sum_range_succ, cf, ex, o, mle_m, mle_c]; ring
theorem S_zero {w t : List K} (a : w.length = 8) (l : t.length = N.nb + 8) {b} : N.S W (w ++ t.drop 8) 0 b = mle w (N.zx W t b) := by
  unfold zx; rw [mle_sw, show (fun y => mle w fun x => N.z W y (x + 256 * b)) = fun y => mle w fun x => (fun Y => if Y < 256 * N.zb then 0 else N.cd (W Y) b) (x + 2 ^ w.length * y) from
    funext fun y => mle_cg fun x m => by
      rw [a] at m ⊢; simp only [z]; rw [show (x + 256 * b) % 256 = x by omega, show (x + 256 * b) / 256 = b by omega]; exact if_congr (by omega) rfl rfl, ← OracleLayers.mle_app w (t.drop 8) fun Y => if Y < 256 * N.zb then 0 else N.cd (W Y) b, mle_eq]
  rw [show (w ++ t.drop 8).length = N.nb + 8 by simp [a, l]; omega]
  unfold S ip wt; exact sum_congr rfl fun Y _ => by by_cases q : Y < 256 * N.zb <;> simp [q]
theorem S_deg (u b) : Deg 1 (N.S W u · b) := by unfold S ip wt; exact Deg.sum _ fun Y _ => (Deg.lin _ _).mulc _
theorem st_deg : Deg 1 (N.st W) := by unfold st ip; exact Deg.sum _ fun Y _ => Deg.mulc _ (by dsimp only; split; exacts [Deg.id, Deg.const _])
theorem ip_ring (c y : K) (A w : ℕ → K) (g : ℕ → K) : ip (N.nb + 8) (fun Y => c * A Y + ∑ j ∈ range 64, (g j * w Y) ^ 2 ^ j + if Y = N.star then y else 0) W =
    c * ip (N.nb + 8) A W + ∑ j ∈ range 64, g j ^ 2 ^ j * ∑ Y ∈ range (2 ^ (N.nb + 8)), w Y ^ 2 ^ j * W Y + N.st W y := by
  unfold st ip; generalize range 64 = s, range (2 ^ (N.nb + 8)) = s'
  simp only [add_mul, sum_add_distrib, sum_mul, mul_sum, mul_pow, mul_assoc]; rw [sum_comm]
variable (h : N.OK δ)
include h
theorem dr {a : ℝ} (l : a ≤ 2 ^ 31) : Draw δ (a / Fintype.card K) N.ch := h.ch.le (by gcongr)
theorem zr_safe {n} (m : n ≤ 2) {t : K → K} (d : Deg n t) {c l} {p : ℕ → K} (i : c ≠ pdot l p + t 0) :
    Safe δ (fun o => o.2.1 ≠ pdot o.2.2 p + t o.1 ∧ o.2.2.length = l.length + if N.zk then n else 0) (N.zr dE n c l) := by
  unfold zr; split
  · refine fun e => safe_chal (dr h (a := n) (le_trans (Nat.cast_le.2 m) (by norm_num))) _ ?_ fun y z => ⟨z, by simp⟩
    simp only [pdot_app]
    exact Deg.pr ((Deg.const _).add (Deg.sum _ fun i u => ((Deg.pow _).le (mem_range.1 u)).mulc _)) (((Deg.const _).add (Deg.sum _ fun i u => ((Deg.pow _).le (mem_range.1 u)).mulc _)).add d)
      fun q => i (by simpa using congrFun q 0)
  · exact ⟨i, rfl⟩
theorem lag_om {i j} (a : i < 64) (b : j < 64) : N.lag (N.om i) j = if j = i then 1 else 0 := by
  unfold lag; split
  · next e => subst e; exact prod_eq_one fun k m => by rw [add_comm]; exact mul_inv_cancel₀ fun z => (mem_erase.1 m).1 (h.om (mem_coe.2 (mem_erase.1 m).2) (mem_coe.2 (mem_range.2 a)) (CharTwo.add_eq_zero.1 z))
  · next e => exact prod_eq_zero (mem_erase.2 ⟨Ne.symm e, mem_range.2 a⟩) (by rw [CharTwo.add_self_eq_zero, zero_mul])
theorem T0_om {i} (a : i < 64) (q X) : N.T0 W (N.om i) q X = N.bl W q (256 * i + X % 2 ^ 8) (X / 2 ^ 8) := by
  rw [T0, sum_congr rfl fun j m => by rw [lag_om h a (mem_range.1 m)]]; simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, a, if_true]
theorem bl_bit (q r b) : Bit (N.bl W q r b) := by
  unfold bl dot; generalize range 16384 = s; exact Bit.sum _ fun y _ => (h.mb _ _ _).mul (by unfold z; split; exacts [.inl rfl, h.cd _ _])
/-- the first coin -/
theorem E_pr (n : ¬ ((∀ blk < 2 ^ N.nb, ∀ r < 16384, N.bl W 0 r blk * N.bl W 1 r blk = N.bl W 2 r blk) ∧ ∀ r < 2 ^ (N.nb + 2), N.gl W 0 r * N.gl W 1 r = N.gl W 2 r ∧ ∑ i ∈ range 8, N.gl W (16 + i) r * N.gl W (24 + i) r = N.gl W 8 r)) :
    (pr fun p => ¬ ∃ i < 64, N.E W p (N.om i) ≠ 0) ≤ 2 ^ 31 / Fintype.card K := by
  let er := fun i X => N.bl W 0 (256 * i + X % 2 ^ 8) (X / 2 ^ 8) * N.bl W 1 (256 * i + X % 2 ^ 8) (X / 2 ^ 8) + N.bl W 2 (256 * i + X % 2 ^ 8) (X / 2 ^ 8)
  let e : ℕ → ℕ → ℕ → K := fun i j y => if j = 0 then mle N.r6 fun x => er i (x + 2 ^ 6 * y) else if j = 1 then N.gl W 0 y * N.gl W 1 y + N.gl W 2 y else ∑ k ∈ range 8, N.gl W (16 + k) y * N.gl W (24 + k) y + N.gl W 8 y
  obtain ⟨i, hi, x⟩ : ∃ i < 64, ∃ j < 3, ∃ y < 2 ^ (N.nb + 2), e i j y ≠ 0 := by
    by_contra z; push Not at z
    refine n ⟨fun b l r m => ?_, fun r m => ⟨CharTwo.add_eq_zero.1 (z 0 (by omega) 1 (by omega) r m), CharTwo.add_eq_zero.1 (z 0 (by omega) 2 (by omega) r m)⟩⟩
    have := h.r6.2.2 _ (fun _ => ((bl_bit h ..).mul (bl_bit h ..)).add (bl_bit h ..)) (z (r / 256) (by omega) 0 (by omega) (r % 256 / 64 + 4 * b) (by rw [pow_add]; omega)) (r % 64) (by omega)
    rw [show 256 * (r / 256) + (r % 64 + 2 ^ 6 * (r % 256 / 64 + 4 * b)) % 2 ^ 8 = r by omega, show (r % 64 + 2 ^ 6 * (r % 256 / 64 + 4 * b)) / 2 ^ 8 = b by omega] at this
    exact CharTwo.add_eq_zero.1 this
  refine le_trans (pr_mono fun p z => ?_) ((OracleLayers.kron x).trans ?_)
  · push Not at z; rw [← z i hi, E, OracleLayers.mle_app, ← mle_s, h.r6.1]
    refine congrArg _ (funext fun y => ?_)
    generalize p ^ 2 ^ (N.nb + 2) = μ
    have := mle_mid N.r6 h.r6.1.ge fun k _ => N.o k * N.gl W (16 + k) y * N.gl W (24 + k) y + if k = 0 then N.o 0 * N.gl W 8 y else 0
    rw [List.take_of_length_le (by simp [h.r6.1]), sum_congr rfl (g := fun k => N.gl W (16 + k) y * N.gl W (24 + k) y + if k = 0 then N.gl W 8 y else 0) fun k m => by
      have := h.r6.2.1 k (mem_range.1 m); rw [mle_c]; unfold o; split
      · next q => subst q; field_simp
      · field_simp; ring, sum_add_distrib, sum_ite_eq', if_pos (by simp)] at this
    simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, e, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ← this]
    rw [← mle_c (N.gl W 0 y * N.gl W 1 y + N.gl W 2 y) N.r6, ← mle_m, ← mle_m, ← mle_m, ← mle_a, ← mle_a]
    refine mle_cg fun x m => ?_
    rw [h.r6.1] at m
    simp only [tb, tc, T0_om h hi, er, show (x + 2 ^ 6 * y) / 2 ^ 6 = y by omega, show (x + 2 ^ 6 * y) / 64 = y by omega, show (x + 2 ^ 6 * y) / 8 % 8 = x / 8 % 8 by omega]; ring
  · gcongr; have := Nat.pow_le_pow_right two_pos h.nb.1; exact_mod_cast (by rw [pow_add]; omega : 2 ^ (N.nb + 2) * 3 ≤ 2 ^ 31)
theorem ring_safe (hW : ∀ y, W y = ∑ b ∈ range 64, N.be b * N.cd (W y) b) (pd : ℕ → K) {μ u a t w} (tl : t.length = N.nb + 8) (wl : w.1.length = 8)
    (x3 : w.2.1 ≠ pdot w.2.2 pd + (w.1.prod * ip (N.nb + 8) (N.Ag μ a t) W + ∑ b ∈ range 64, ip 0 (folds w.1 fun j => N.M u a t (j + 256 * b)) (folds w.1 (N.zx W t b)))) :
    Safe δ (fun o => o.2.1 ≠ pdot o.2.2 pd + ip (N.nb + 8) o.1 W) (N.ring dE μ u a t w) := by
  have fr : ∀ uu y j, ∑ b ∈ range 64, N.be b * N.S W uu y b ^ 2 ^ j = ∑ Y ∈ range (2 ^ (N.nb + 8)), N.wt uu y Y ^ 2 ^ j * W Y := fun uu y j => by
    unfold S ip; generalize range 64 = s, range (2 ^ (N.nb + 8)) = s' at hW ⊢
    simp only [fr_sum, mul_pow, (h.cd _ _).pow, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    have := hW Y; generalize N.cd (W Y) = c at this ⊢; rw [this, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have i0 : ∀ f g : ℕ → K, ip 0 (folds w.1 f) (folds w.1 g) = mle w.1 f * mle w.1 g := fun f g => by simp [ip, mle]
  have s0 : N.st W 0 = 0 := by simp [st, ip]
  simp only [i0, ← S_zero wl tl] at x3
  refine (zr_safe dE h one_le_two (p := pd) (t := fun y => w.1.prod * ip (N.nb + 8) (N.Ag μ a t) W + ∑ b ∈ range 64, mle w.1 (fun j => N.M u a t (j + 256 * b)) * N.S W (w.1 ++ t.drop 8) y b + N.st W y)
    (((Deg.const _).add (Deg.sum _ fun b _ => (S_deg _ b).cmul _)).add st_deg) (by rw [s0, add_zero]; exact x3)).bind fun l2 x4 s => ?_
  replace x4 := x4.1
  refine safe_chal h.c2 _ (ring_pr (l2.2.1 + ∑ b ∈ range 64, mle w.1 (fun j => N.M u a t (j + 256 * b)) * dE s b - (pdot l2.2.2 pd + w.1.prod * ip (N.nb + 8) (N.Ag μ a t) W + N.st W l2.1))
    (D := fun j => ∑ b ∈ range 64, N.be b * (dE s b - N.S W (w.1 ++ t.drop 8) l2.1 b) ^ 2 ^ j) ?_) fun g z => ?_
  · by_cases e : ∃ b < 64, dE s b - N.S W (w.1 ++ t.drop 8) l2.1 b ≠ 0
    · exact .inr (moore64 h.be e)
    push Not at e
    refine .inl fun z => x4 ?_
    rw [sum_congr rfl fun b m => by rw [sub_eq_zero.1 (e b (mem_range.1 m))]] at z
    generalize ∑ b ∈ range 64, mle w.1 (fun j => N.M u a t (j + 256 * b)) * N.S W (w.1 ++ t.drop 8) l2.1 b = q at z ⊢
    linear_combination z - q * two0 (K := K)
  · simp only [Safe]; rw [ip_ring]; refine fun e => z ?_
    simp only [sub_pow_char_pow, mul_sub, sum_sub_distrib, fr]
    linear_combination e
theorem mid_safe (hW : ∀ y, W y = ∑ b ∈ range 64, N.be b * N.cd (W y) b) (pd : ℕ → K) {μ u t} {L P : ℕ → K} (hL : L = fun X => N.gl W 3 (X / 2 ^ 6)) (hP : P = fun X => W (256 * N.zb + 168 + X % 2 ^ 3) + x (X % 2 ^ 3)) (tl : t.1.length = N.nb + 8)
    (x1 : t.2.1 ≠ pdot t.2.2 pd + (∑ l ∈ range 3, μ ^ l * mle t.1 (N.tb W u (2 * l)) * mle t.1 (N.tb W u (2 * l + 1)) + mle t.1 (N.tc W μ u)) ∨ mle t.1 L ≠ 0 ∨ mle t.1 P ≠ 0) :
    Safe δ (fun o => o.2.1 ≠ pdot o.2.2 pd + ip (N.nb + 8) o.1 W) (N.mid dE x μ u t) := by
  have d2 := dr h (a := 2) (by norm_num)
  unfold mid
  refine Safe.bind (φ := fun o => o.2.1 ≠ pdot o.2.2 pd + (∑ l ∈ range 3, μ ^ l * (mle t.1 (N.tb W u (2 * l)) + o.1 * pd (o.2.2.length + 2 * l)) * (mle t.1 (N.tb W u (2 * l + 1)) + o.1 * pd (o.2.2.length + (2 * l + 1))) + mle t.1 (N.tc W μ u)) ∨ mle t.1 L ≠ 0 ∨ mle t.1 P ≠ 0) ?_ fun n3 x2 v => ?_
  · refine x1.elim (fun x1 => ?_) fun x1 => safe_true h.e0 _ fun _ => .inr x1
    generalize hk : (t.2.2.length + if N.zk then 2 else 0) = k
    exact (zr_safe dE h le_rfl (t := fun y => ∑ l ∈ range 3, μ ^ l * (mle t.1 (N.tb W u (2 * l)) + y * pd (k + 2 * l)) * (mle t.1 (N.tb W u (2 * l + 1)) + y * pd (k + (2 * l + 1))) + mle t.1 (N.tc W μ u))
      ((Deg.sum _ fun _ _ => ((Deg.lin _ _).cmul _).mul (Deg.lin _ _)).add (Deg.const _)) (by simpa only [zero_mul, add_zero] using x1)).mono fun o a => .inl (by rw [a.2, hk]; exact a.1)
  refine safe_chal (dr h (a := (8 : ℕ)) (by norm_num)) _ ?_ fun a z => (sr_safe dE d2 (range 64) pd 0 8 (fun b j => N.M u a t.1 (j + 256 * b)) (N.zx W t.1) (ip (N.nb + 8) (N.Ag μ a t.1) W) _ _ z).bind fun w y => ring_safe dE h hW pd tl y.1 y.2
  · simp only [lin h.nb.2 (show 8 ≤ t.1.length by omega), pdot_app, ← hL]
    have pe : mle t.1 P = mle (t.1.take 3) (fun j => W (256 * N.zb + 168 + j)) + mle (t.1.take 3) x := by rw [← mle_a, hP]; exact mle_lo t.1 (by omega) fun j => W (256 * N.zb + 168 + j) + x j
    rw [pe] at x2
    generalize mle (t.1.take 3) x = x0, mle (t.1.take 3) (fun j => W (256 * N.zb + 168 + j)) = w0, mle t.1 (N.tc W μ u) = C, pdot n3.2.2 pd = q, n3.2.2.length = k at x2 ⊢
    let d := fun i => dE v i - (mle t.1 (N.tb W u i) + n3.1 * pd (k + i))
    refine le_trans (pr_mono fun a e => ?_) (pow_pr 8 ([n3.2.1 + ∑ l ∈ range 3, μ ^ l * dE v (2 * l) * dE v (2 * l + 1) - (q + C), d 0, d 1, d 2, d 3, -mle t.1 L, d 4, d 5, x0 - w0].getD · 0) ?_)
    · simp only [sum_range_succ, sum_range_zero, ex, List.getD_cons_succ, List.getD_cons_zero, d] at e ⊢; linear_combination e
    · by_contra g; push Not at g
      have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega); have g4 := g 4 (by omega); have g5 := g 5 (by omega); have g6 := g 6 (by omega); have g7 := g 7 (by omega); have g8 := g 8 (by omega)
      simp only [List.getD_cons_succ, List.getD_cons_zero, d, sub_eq_zero, neg_eq_zero] at g0 g1 g2 g3 g4 g5 g6 g7 g8
      refine x2.elim (fun y => y ?_) fun y => y.elim (· g5) fun y => y (g8 ▸ CharTwo.add_self_eq_zero _)
      simp only [sum_range_succ, sum_range_zero, Nat.reduceMul, Nat.reduceAdd, mul_zero, zero_add, mul_one, ← g1, ← g2, ← g3, ← g4, ← g6, ← g7] at g0 ⊢
      linear_combination g0 - (μ ^ 0 * dE v 0 * dE v 1 + μ ^ 1 * dE v 2 * dE v 3 + μ ^ 2 * dE v 4 * dE v 5) * two0 (K := K)
/-- The front: a table that breaks a row ends in a false claim, whatever the pads are -/
theorem front_safe (hW : ∀ y, W y = ∑ b ∈ range 64, N.be b * N.cd (W y) b) (pd : ℕ → K) (n : ¬ N.Rel x W) :
    Safe δ (fun o => o.2.1 ≠ pdot o.2.2 pd + ip (N.nb + 8) o.1 W) (N.front dE x) := by
  let L := fun X => N.gl W 3 (X / 2 ^ 6)
  let P := fun X => W (256 * N.zb + 168 + X % 2 ^ 3) + x (X % 2 ^ 3)
  let B := (∃ X < 2 ^ (N.nb + 8), L X ≠ 0) ∨ ∃ X < 2 ^ (N.nb + 8), P X ≠ 0
  have d2 := dr h (a := 2) (by norm_num)
  unfold front
  refine safe_chal h.ch (fun p => ¬ B ∧ ¬ ∃ i < 64, N.E W p (N.om i) ≠ 0) ?_ fun p y R => safe_chal (dr h (a := (126 : ℕ)) (by norm_num))
    (fun u => ¬ B ∧ ∑ j ∈ range 63, u ^ j * N.s6 u * dE R j = pdot ((List.range 63).map fun j => u ^ j * N.s6 u) pd + N.E W p u) ?_ fun u z => ?_
  · by_cases b : B
    · rw [pr_false fun _ z => z.1 b]; positivity
    simp only [B, L, P, not_or, not_exists, not_and, not_not] at b
    refine (pr_mono fun _ z => z.2).trans (E_pr h fun q => n ⟨q.1, fun r m => ⟨(q.2 r m).1, ?_, (q.2 r m).2⟩, fun j m => ?_⟩)
    · have := b.1 (64 * r) (by rw [pow_add] at m ⊢; omega); rwa [show 64 * r / 2 ^ 6 = r by omega] at this
    · have := b.2 j (by have := Nat.two_pow_pos N.nb; rw [pow_add]; omega); rw [show j % 2 ^ 3 = j by omega] at this; exact CharTwo.add_eq_zero.1 this
  · by_cases b : B
    · rw [pr_false fun _ z => z.1 b]; positivity
    obtain ⟨i, hi, q⟩ := not_not.1 fun q => y ⟨b, q⟩
    have pa : ∀ c : ℕ → K, pdot ((List.range 63).map c) pd = ∑ j ∈ range 63, c j * pd j := fun c => by simpa [pdot_nil] using pdot_app [] 63 c pd
    have s : Deg 64 N.s6 := by have := Deg.prod (range 64) (f := fun j u => u + N.om j) fun j _ => Deg.id.add (Deg.const _); rwa [card_range] at this
    have ds : ∀ c : ℕ → K, Deg 126 fun u => ∑ j ∈ range 63, u ^ j * N.s6 u * c j := fun c => Deg.sum _ fun j m => (((Deg.pow j).mul s).le (by have := mem_range.1 m; omega)).mulc _
    simp only [pa]
    refine (pr_mono fun _ z => z.2).trans ((ds _).pr ((ds _).add (E_deg p)) fun e => q ?_)
    have := congrFun e (N.om i)
    simp only [show N.s6 (N.om i) = 0 from prod_eq_zero (mem_range.2 hi) (CharTwo.add_self_eq_zero _), mul_zero, zero_mul, sum_const_zero, zero_add] at this
    exact this.symm
  unfold E at z
  generalize p ^ 2 ^ (N.nb + 2) = μ at z ⊢
  have rl : (N.r6 ++ OracleLayers.kr p (N.nb + 2)).length = N.nb + 8 := by rw [List.length_append, h.r6.1, OracleLayers.kr_len]; omega
  refine Safe.bind (φ := fun t => t.1.length = N.nb + 8 ∧ (t.2.1 ≠ pdot t.2.2 pd + (∑ l ∈ range 3, μ ^ l * mle t.1 (N.tb W u (2 * l)) * mle t.1 (N.tb W u (2 * l + 1)) + mle t.1 (N.tc W μ u)) ∨ mle t.1 L ≠ 0 ∨ mle t.1 P ≠ 0)) ?_ fun t y => mid_safe dE x h hW pd rfl rfl y.1 y.2
  · rcases not_and_or.1 z with z | z
    · rcases not_not.1 z with z | z
      exacts [(er_nz dE d2 _ L _ _ (rl ▸ z)).mono fun _ a => ⟨a.1.trans rl, .inr (.inl a.2)⟩, (er_nz dE d2 _ P _ _ (rl ▸ z)).mono fun _ a => ⟨a.1.trans rl, .inr (.inr a.2)⟩]
    · exact (er_safe dE d2 _ _ pd _ (fun l => N.tb W u (2 * l)) (fun l => N.tb W u (2 * l + 1)) _ _ _ z).mono fun _ a => ⟨a.1.trans rl, .inl a.2⟩
#print axioms front_safe
omit h
/-! Closed forms of the weight at the end point Q. -/
def eqp : List K → List K → K
  | a :: s, b :: t => (1 + a + b) * eqp s t
  | _, _ => 1
theorem mle_eqT : ∀ a Q : List K, a.length = Q.length → mle Q (eqT a) = eqp a Q
  | [], [], _ => rfl
  | a :: s, b :: t, l => by
    rw [eqp, ← mle_eqT s t (Nat.succ.inj l), ← mle_m]
    refine congrArg (mle t) (funext fun i => ?_)
    simp only [TowerProofs.fold, eqT, Nat.mul_mod_right, Nat.mul_add_mod, Nat.mul_div_cancel_left _ two_pos, show (2 * i + 1) / 2 = i by omega, if_true, Nat.reduceMod, one_ne_zero, if_false]
    linear_combination (a * b - a - b) * eqT s i * two0 (K := K)
theorem eqT_fr (j) : ∀ (a : List K) i, eqT a i ^ 2 ^ j = eqT (a.map (· ^ 2 ^ j)) i
  | [], i => by simp [eqT]
  | x :: a, i => by rw [List.map_cons, eqT, eqT, mul_pow, eqT_fr j a]; split <;> simp [sub_pow_char_pow]
theorem mle_pt (Q : List K) {i} (l : i < 2 ^ Q.length) (c : K) : mle Q (fun y => if y = i then c else 0) = c * eqT Q i := by simp [mle_eq, ip, l, mul_comm]
theorem mle_blk (Q a : List K) {k i} (e : a.length = k) (l : k ≤ Q.length) (m : i < 2 ^ (Q.length - k)) : mle Q (fun y => if y / 2 ^ k = i then eqT a (y % 2 ^ k) else 0) = eqp a (Q.take k) * eqT (Q.drop k) i := by
  rw [mle2 Q l fun x y => if y = i then eqT a x else 0, ← mle_pt _ (by simpa using m), ← mle_eqT _ _ (by simp [e, l])]
  exact congrArg _ (funext fun y => by split; exacts [rfl, mle_c 0 _])
/-- one conjugate of the ring weight; the zone is 2^k words, or empty -/
theorem wt_end {u Q : List K} (e : u.length = Q.length) {k} (z : N.zb = 0 ∨ 256 * N.zb = 2 ^ k) (l : k ≤ Q.length ∧ N.n5 + 2 ≤ Q.length) (g y : K) (j) : let v := u.map (· ^ 2 ^ j)
    mle Q (fun Y => (g * N.wt u y Y) ^ 2 ^ j) = g ^ 2 ^ j * (eqp v Q + (if N.zb = 0 then 0 else eqT (v.drop k) 0 * (eqp (v.take k) (Q.take k) * eqT (Q.drop k) 0)) +
      y ^ 2 ^ j * (eqp (v.take N.n5) (Q.take N.n5) * eqT (Q.drop N.n5) 2)) := by
  intro v
  have lv : v.length = Q.length := by simp [v, e]
  rw [← mle_eqT v Q lv, ← mle_blk Q _ (by simp; omega) l.1 (Nat.two_pow_pos _), ← mle_blk Q _ (by simp; omega) (by omega) (lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right two_pos (by omega))), ← mle_m, ← mle_m,
    show ∀ f : ℕ → K, (if N.zb = 0 then 0 else mle Q f) = mle Q fun Y => if N.zb = 0 then 0 else f Y from fun f => by split; exacts [(mle_c 0 _).symm, rfl], ← mle_a, ← mle_a, ← mle_m]
  refine congrArg _ (funext fun Y => ?_)
  have z0 : (0 : K) ^ 2 ^ j = 0 := zero_pow (by positivity)
  simp only [wt, mul_pow, add_pow_char_pow, ite_pow, z0, eqT_fr, List.map_take]
  refine congrArg _ (congrArg (· + _) ?_)
  by_cases a : N.zb = 0
  · simp [a, v]
  rw [if_neg a, z.resolve_left a]
  by_cases b : Y < 2 ^ k
  · have := eqT_add (v.take k) (v.drop k) (by simp; omega) b 0
    rw [List.take_append_drop, mul_zero, add_zero] at this
    rw [if_pos b, if_pos (Nat.div_eq_of_lt b), Nat.mod_eq_of_lt b, this, mul_comm, CharTwo.add_self_eq_zero]
  · rw [if_neg b, if_neg (by rw [Nat.div_eq_zero_iff]; have := Nat.two_pow_pos k; omega), mul_zero, add_zero]
/-- v2 and the public words -/
theorem Ag_end {t Q : List K} (z : N.zb < 2 ^ N.nb) (l : 3 ≤ t.length) (e : Q.length = N.nb + 8) (μ a : K) :
    mle Q (N.Ag μ a t) = ∑ q ∈ range 32, N.cf μ a t q * mle (t.drop 6) (fun r => mle Q (N.Mg q r)) + a ^ 8 * (eqp (t.take 3) (Q.take 3) * eqT (Q.drop 3) (32 * N.zb + 21)) := by
  unfold Ag
  rw [mle_a, mle_s, mle_m, ← mle_blk Q _ (by simp [l]) (by omega) (by rw [e, show N.nb + 8 - 3 = N.nb + 5 from rfl, pow_add]; omega)]
  refine congrArg₂ _ (sum_congr rfl fun q _ => congrArg _ (mle_sw _ _ _).symm) (congrArg _ (congrArg _ (funext fun Y => ?_)))
  split
  · rw [sum_eq_single (Y % 2 ^ 3) (fun j m n => if_neg (by have := mem_range.1 m; omega)) fun n => absurd (mem_range.2 (by omega)) n, if_pos (by omega)]
  · exact sum_eq_zero fun j m => if_neg (by have := mem_range.1 m; omega)
#print axioms wt_end
#print axioms Ag_end
end Fr
end RecursiveVerifier
