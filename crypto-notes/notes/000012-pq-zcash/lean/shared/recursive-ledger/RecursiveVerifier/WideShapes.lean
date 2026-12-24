import RecursiveVerifier.NarrowFront
import RecursiveVerifier.FoldGadget
import TowerProofs.NlLeafSoundness
import TowerProofs.UniformCellCoins
/-! Wide shapes: the embedded skip over 256 points, the small coins, and the end of the front for any block weights. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP
open TowerProofs.HiddenFolds (xw)
variable {F K Msg Cell : Type} [Field F] [Fintype F] [Field K] [Algebra F K] [Fintype K] [CharP K 2]
theorem kr1 {n} {f : ℕ → K} (h : ∃ i < 2 ^ n, f i ≠ 0) : (pr fun p : K => mle (OracleLayers.kr p n) f = 0) ≤ 2 ^ n / Fintype.card K := by
  obtain ⟨g, a, b⟩ := OracleLayers.kr_poly n f
  refine (pr_mono fun p x => ?_).trans (pow_ne (n := 2 ^ n) (a := g) (b := 0) (by by_contra y; push Not at y; obtain ⟨i, u, z⟩ := h; exact z (b y i u)) (by simp))
  simpa [a] using x
theorem pr_sub {p : K → Prop} {a : ℝ} (h : pr p ≤ a / Fintype.card K) : (pr fun x : F => p (algebraMap F K x)) ≤ a / Fintype.card F := by
  rw [le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos), ← @card_pr _ _ _ (fun _ => propDecidable _)] at h
  exact @pr_card _ _ _ (fun _ => propDecidable _) _ (le_trans (Nat.cast_le.2 (card_le_card_of_injOn (algebraMap F K) (fun x m => by simpa using m) (algebraMap F K).injective.injOn)) h)
theorem pr_all {η : ℝ} : ∀ n (P : Fin n → F → Prop), (∀ j, pr (P j) ≤ η) → (pr fun c : Fin n → F => ∀ j, P j (c j)) ≤ η ^ n
  | 0, _, _ => (pr_le_one _).trans_eq (pow_zero _).symm
  | n + 1, P, h => by
    have a := pr_all n (fun j => P j.succ) fun j => h j.succ
    have b := pr_and (P 0) fun c : Fin n → F => ∀ j : Fin n, P j.succ (c j)
    rw [← pr_equiv (Fin.consEquiv fun _ => F), pow_succ']
    refine le_trans (le_of_eq (Eq.trans ?_ b)) (mul_le_mul (h 0) (by convert a) (pr_nonneg _) ((pr_nonneg _).trans (h 0)))
    simp [Fin.consEquiv, Fin.forall_fin_succ]
/-- an [8, 6, 3] code -/
def cm (x : ℕ → K) (a b : ℕ) : K := if b < 6 then (if a < 6 then (if a = b then 1 else 0) else if a = 6 then 1 else x (5 - b)) else 0
theorem mds {x E : ℕ → K} (x0 : ∀ i < 6, x i ≠ 0) (x1 : ∀ i < 6, ∀ j < 6, x i = x j → i = j) {b} (l : b < 6) (n : E b ≠ 0) : ∃ g : Fin 3 → Fin 8, Function.Injective g ∧ ∀ j, ∑ b ∈ range 8, cm x (g j) b * E b ≠ 0 := by
  have k : ∀ a < 8, ∀ a' < 8, b ≠ a → b ≠ a' → a ≠ a' → ∑ b ∈ range 8, cm x a b * E b ≠ 0 → ∑ b ∈ range 8, cm x a' b * E b ≠ 0 → (∑ c ∈ range 8, cm x b c * E c = E b) →
      ∃ g : Fin 3 → Fin 8, Function.Injective g ∧ ∀ j, ∑ b ∈ range 8, cm x (g j) b * E b ≠ 0 := fun a u a' u' _ _ _ p q r =>
    ⟨![⟨b, by omega⟩, ⟨a, u⟩, ⟨a', u'⟩], fun i j => by fin_cases i <;> fin_cases j <;> simp <;> omega, fun j => by fin_cases j; exacts [r ▸ n, p, q]⟩
  have s : ∀ a < 6, ∑ c ∈ range 8, cm x a c * E c = E a := fun a u => by rw [sum_eq_single a (fun c _ e => by simp [cm, u, e.symm]) (by simp; omega)]; simp [cm, u]
  by_cases h : ∃ c < 6, c ≠ b ∧ E c ≠ 0; swap
  · push Not at h
    have t : ∀ a, ∑ c ∈ range 8, cm x a c * E c = cm x a b * E b := fun a => sum_eq_single b (fun c _ e => by by_cases u : c < 6; rw [h c u e, mul_zero]; simp [cm, u]) (by simp; omega)
    exact k 6 (by omega) 7 (by omega) (by omega) (by omega) (by omega) (by rw [t]; simp [cm, l, n]) (by rw [t]; simp [cm, l, n, x0 (5 - b) (by omega)]) (s b l)
  obtain ⟨c, u, v, w⟩ := h
  by_cases h : ∃ d < 6, d ≠ b ∧ d ≠ c ∧ E d ≠ 0
  · obtain ⟨d, u', v', e, w'⟩ := h; exact k c (by omega) d (by omega) (by omega) (by omega) (by omega) (by rwa [s c u]) (by rwa [s d u']) (s b l)
  push Not at h
  have t : ∀ a, ∑ d ∈ range 8, cm x a d * E d = cm x a b * E b + cm x a c * E c := fun a => sum_eq_add b c v.symm (fun d _ e => by by_cases u : d < 6; rw [h d u e.1 e.2, mul_zero]; simp [cm, u]) (by simp; omega) (by simp; omega)
  by_cases e : E b = E c
  · refine k c (by omega) 7 (by omega) (by omega) (by omega) (by omega) (by rwa [s c u]) ?_ (s b l)
    rw [t, e, ← add_mul]; exact mul_ne_zero (fun z => by have := x1 _ (by omega) _ (by omega) (by simpa [cm, l, u] using CharTwo.add_eq_zero.1 z : x (5 - b) = x (5 - c)); omega) w
  · exact k c (by omega) 6 (by omega) (by omega) (by omega) (by omega) (by rwa [s c u]) (by rw [t]; simpa [cm, l, u, CharTwo.add_eq_zero] using e) (s b l)
variable (C : LC K) (dE : Msg → ℕ → K) (ch : Cell → Option K)
def skp (z : K) (X : T3 K) (y : ℕ) : K := ∑ d ∈ range 256, C.lag 8 z d * ∑ i ∈ range 4, C.RV i * X i d y
def CF (n : ℕ) (τ o Wt : ℕ → K) (X : T3 K) : K := ∑ d ∈ range 256, o d * ∑ i ∈ range 4, τ i * ip n Wt (X i d)
/-- the weight of the cubic rounds -/
def Gw (τ o Wt : ℕ → K) (γ z : K) (y : ℕ) : K := ∑ j ∈ range 8, γ ^ j * ((∑ i ∈ range 4, τ i ^ 2 ^ j * C.TH i) * ∑ d ∈ range 256, C.lag 8 z d * o d ^ 2 ^ j) * Wt y ^ 2 ^ j
/-- gamma, z, the coins, the claim -/
noncomputable def core (n : ℕ) : IP Msg Cell (K × K × List K × K) := send 21 fun m => chal ch fun γ => send 2295 fun h => chal ch fun z =>
  (rounds ch 9 (fun _ v m r => cub v (dE m) r) n [] (∑ i ∈ range 766, (if i < 255 then dE h i else if i = 255 then ∑ j ∈ range 8, γ ^ j * (if j < 7 then dE m j else ∑ j ∈ range 7, dE m j ^ 2 ^ (7 - j)) else dE h (i - 1)) * xw z i)).bind
    fun r => .ret (γ, z, r)
variable [Fintype Cell] {δ : ℝ} {C ch}
theorem core_len (e0 : 0 ≤ δ) (n) : Safe δ (fun a => a.2.2.1.length = n) (core dE ch n) := fun _ => safe_chal0 e0 fun _ _ => safe_chal0 e0 fun _ => (safe_rounds0 e0 n [] _).bind fun r w => by simpa [Safe] using w
theorem core_safe (hC : C.OK) (sm : ∀ i < 766, ∑ d ∈ range 256, xw (C.om d) i = if i = 255 then 1 else 0) (dr : Draw δ (2 ^ 31 / Fintype.card K) ch) {A B D : T3 K} (hA : ∀ i d y, Bit (A i d y)) (hB : ∀ i d y, Bit (B i d y)) (hD : ∀ i d y, Bit (D i d y))
    {n τ o Wt} (h : CF n τ o Wt (fun i d y => A i d y * B i d y + D i d y) ≠ 0) : Safe δ (fun a => a.2.2.1.length = n ∧
      a.2.2.2 ≠ mle a.2.2.1 (Gw C τ o Wt a.1 a.2.1) * (mle a.2.2.1 (skp C a.2.1 A) * mle a.2.2.1 (skp C a.2.1 B) + mle a.2.2.1 (skp C a.2.1 D))) (core dE ch n) := by
  have ls := fun {d} (l : d < 256) => C.lag_sum (m := 8) l (hC.n8 d l)
  have ld : ∀ f : ℕ → K, Deg 255 fun z => ∑ d ∈ range 256, C.lag 8 z d * f d := fun f => Deg.sum _ fun d m => (C.lag_deg 8 d (mem_range.1 m)).mulc _
  have so : ∀ {d}, d < 256 → ∀ X y, skp C (C.om d) X y = ∑ i ∈ range 4, C.RV i * X i d y := fun l _ _ => ls l _
  let M := fun j z => ∑ y ∈ range (2 ^ n), Wt y ^ 2 ^ j * (skp C z A y * skp C z B y + skp C z D y)
  let Y := fun j => ∑ d ∈ range 256, (∑ i ∈ range 4, τ i ^ 2 ^ j * C.TH i) * o d ^ 2 ^ j * M j (C.om d)
  have key : ∑ j ∈ range 8, Y j ^ 2 ^ (7 - j) = (CF n τ o Wt fun i d y => A i d y * B i d y + D i d y) ^ 2 ^ 7 := by
    simp only [Y, M, CF, ip, sum_mul, mul_sum, fr_sum]
    rw [sum_comm]; refine sum_congr rfl fun d hd => ?_
    rw [sum_comm, sum_comm (s := range 4)]; refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
    have hd := mem_range.mp hd; have hi := mem_range.mp hi
    rw [mul_pow, mul_pow, mul_pow, (((hA i d y).mul (hB i d y)).add (hD i d y)).pow, ← LC.trace hC (hA · d y) (hB · d y) hi, ← LC.trace1 hC (hD · d y) hi, ← sum_add_distrib, ← sum_range_reflect _ 8]
    simp only [so hd, mul_sum (range 8)]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    have p : ∀ x : K, (x ^ 2 ^ (8 - 1 - j)) ^ 2 ^ j = x ^ 2 ^ 7 := fun x => by rw [← pow_mul, ← pow_add]; congr 2; omega
    rw [show 7 - (8 - 1 - j) = j by omega, ← add_pow_char_pow, ← mul_add]
    simp only [mul_pow, p]; ring
  intro m
  refine safe_chal dr _ (pow_ne (n := 8) (a := fun j => if j < 7 then dE m j else ∑ j ∈ range 7, dE m j ^ 2 ^ (7 - j)) (b := Y)
    (ex_ne (F := fun j x => x ^ 2 ^ (7 - j)) fun e => h (pow_eq_zero_iff (n := 2 ^ 7) (by norm_num) |>.1 ?_)) (by norm_num)) fun γ x H => ?_
  · rw [key, sum_range_succ, sum_congr rfl fun j hj => by rw [if_pos (mem_range.mp hj)]] at e
    simp only [lt_irrefl, if_false, Nat.sub_self, pow_zero, pow_one] at e
    rw [← e, CharTwo.add_self_eq_zero]
  generalize ∑ j ∈ range 8, γ ^ j * (if j < 7 then dE m j else ∑ j ∈ range 7, dE m j ^ 2 ^ (7 - j)) = v at x ⊢
  refine safe_chal (dr.le (δ' := (765 : ℕ) / Fintype.card K) (by gcongr; norm_num)) _ (Deg.pr (f := fun z => ∑ i ∈ range 766, (if i < 255 then dE H i else if i = 255 then v else dE H (i - 1)) * xw z i)
    (g := fun z => ∑ j ∈ range 8, γ ^ j * ((∑ i ∈ range 4, τ i ^ 2 ^ j * C.TH i) * ∑ d ∈ range 256, C.lag 8 z d * o d ^ 2 ^ j) * M j z)
    (Deg.sum _ fun i u => Deg.cmul _ ⟨XP i, (XP_mon i).2.trans_le (Nat.lt_succ_iff.1 (mem_range.1 u)), fun _ => rfl⟩)
    (Deg.sum _ fun j _ => (((ld _).cmul _).cmul _).mul (e := 510) (Deg.sum _ fun y _ => Deg.cmul _ (((ld _).mul (ld _)).add ((ld _).le (by norm_num))))) fun e => x ?_) fun z x => ?_
  · have := sum_congr (rfl : range 256 = _) fun d _ => congrFun e (C.om d)
    rw [sum_comm, sum_eq_single 255 (fun i u n => by rw [← mul_sum, sm i (mem_range.1 u), if_neg n, if_neg n, mul_zero]) (by simp), ← mul_sum, sm 255 (by omega), if_neg (by omega), if_pos rfl, if_pos rfl, mul_one, sum_comm] at this
    exact this.trans (sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun d u => by rw [show ∑ e ∈ range 256, C.lag 8 (C.om d) e * o e ^ 2 ^ j = _ from ls (mem_range.1 u) _, mul_assoc])
  refine (safe_rounds (dr.le (δ' := (3 : ℕ) / Fintype.card K) (by gcongr; norm_num)) (fun k rs v => v ≠ ∑ y ∈ range (2 ^ k), folds rs (Gw C τ o Wt γ z) y *
    (folds rs (skp C z A) y * folds rs (skp C z B) y + folds rs (skp C z D) y)) (fun k rs v m i => ?_) n [] _ fun e => x (e.trans ?_)).bind fun r w => ⟨by simpa using w.2, by simpa [mle] using w.1⟩
  · simp only [folds_snoc, not_not]
    refine Deg.pr ((Deg.const _).add (Deg.id.mul ((Deg.const _).add (Deg.id.mul (Deg.lin _ _)))))
      (Deg.sum _ fun y _ => (fold_deg _ y).mul (((fold_deg _ y).mul (fold_deg _ y)).add ((fold_deg _ y).le (by norm_num)))) fun e => i ?_
    have e0 := congrFun e 0; have e1 := congrFun e 1
    simp only [fold_zero, fold_one, cub] at e0 e1
    rw [TowerProofs.sum_pow, sum_add_distrib, ← e0, ← e1]
    linear_combination -(dE m 0 + dE m 1 + dE m 2) * two0 (K := K)
  · simp only [folds_nil, Gw, M, sum_mul (range 8), mul_sum (range (2 ^ n)), mul_assoc]; rw [sum_comm]
namespace Fr
variable (N : Fr K Cell)
omit [Fintype Cell] in
/-- the tail of a plain shape: M on (word, bit), block weights ω, word weights A -/
noncomputable def tail (M ω A : ℕ → K) (c : K) : IP Msg Cell ((ℕ → K) × K × List K) := (sr dE N.ch 8 c []).bind fun w => send 192 fun s => chal N.c2 fun g => let sg := fun j => if j < 32 then g.1 else g.2
  .ret (fun y => w.1.prod * A y + ∑ j ∈ range 64, (sg j * (eqT w.1 (y % 2 ^ 8) * ω (y / 2 ^ 8))) ^ 2 ^ j,
    w.2.1 + ∑ b ∈ range 64, mle w.1 (fun j => M (j + 256 * b)) * dE s b + ∑ j ∈ range 64, sg j ^ 2 ^ j * ∑ b ∈ range 64, N.be b * dE s b ^ 2 ^ j, [])
variable {N}
theorem tail_safe (h : N.OK δ) {W} (hW : ∀ y, W y = ∑ b ∈ range 64, N.be b * N.cd (W y) b) {M ω A c}
    (x : c ≠ ip (N.nb + 8) A W + ∑ b ∈ range 64, ip 8 (fun j => M (j + 256 * b)) fun j => dot (2 ^ N.nb) ω fun k => N.cd (W (j + 256 * k)) b) :
    Safe δ (fun o => o.2.2 = [] ∧ o.2.1 ≠ ip (N.nb + 8) o.1 W) (N.tail dE M ω A c) := by
  refine (sr_safe dE (dr h (a := 2) (by norm_num)) (range 64) 0 0 8 _ _ _ c [] (by rwa [pdot_nil, zero_add])).bind fun w y s => ?_
  have i0 : ∀ f g : ℕ → K, ip 0 (folds w.1 f) (folds w.1 g) = mle w.1 f * mle w.1 g := fun f g => by simp [ip, mle]
  have sz : ∀ b, (mle w.1 fun j => dot (2 ^ N.nb) ω fun k => N.cd (W (j + 256 * k)) b) = ∑ Y ∈ range (2 ^ (N.nb + 8)), eqT w.1 (Y % 2 ^ 8) * ω (Y / 2 ^ 8) * N.cd (W Y) b := fun b => by
    rw [mle_eq, ip, y.1, pow_add, mul_comm (2 ^ N.nb), sum_split, sum_comm]; refine sum_congr rfl fun j m => ?_
    rw [dot, mul_sum]; exact sum_congr rfl fun k _ => by rw [(dm (mem_range.1 m) k).1, (dm (mem_range.1 m) k).2, mul_assoc]; rfl
  have x := y.2; simp only [i0, sz, pdot_zero, zero_add] at x
  generalize hu : (fun Y => eqT w.1 (Y % 2 ^ 8) * ω (Y / 2 ^ 8)) = u
  simp only [fun Y => congrFun hu Y] at x ⊢
  have fr : ∀ j, ∑ b ∈ range 64, N.be b * (∑ Y ∈ range (2 ^ (N.nb + 8)), u Y * N.cd (W Y) b) ^ 2 ^ j = ∑ Y ∈ range (2 ^ (N.nb + 8)), u Y ^ 2 ^ j * W Y := fun j => by
    generalize range 64 = s, range (2 ^ (N.nb + 8)) = s' at hW ⊢
    simp only [fr_sum, mul_pow, (h.cd _ _).pow, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun Y _ => ?_
    have := hW Y; generalize N.cd (W Y) = c at this ⊢; rw [this, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  refine safe_chal h.c2 _ (ring_pr (w.2.1 + ∑ b ∈ range 64, mle w.1 (fun j => M (j + 256 * b)) * dE s b - w.1.prod * ip (N.nb + 8) A W)
    (D := fun j => ∑ b ∈ range 64, N.be b * (dE s b - ∑ Y ∈ range (2 ^ (N.nb + 8)), u Y * N.cd (W Y) b) ^ 2 ^ j) ?_) fun g z => ⟨rfl, fun e => z ?_⟩
  · by_cases e : ∃ b < 64, dE s b - ∑ Y ∈ range (2 ^ (N.nb + 8)), u Y * N.cd (W Y) b ≠ 0
    · exact .inr (moore64 h.be e)
    push Not at e
    refine .inl fun z => x ?_
    rw [sum_congr rfl fun b m => by rw [sub_eq_zero.1 (e b (mem_range.1 m))]] at z
    generalize ∑ b ∈ range 64, mle w.1 (fun j => M (j + 256 * b)) * ∑ Y ∈ range (2 ^ (N.nb + 8)), u Y * N.cd (W Y) b = q at z ⊢
    linear_combination z - q * two0 (K := K)
  · have := ip_ring (N := N) (W := W) w.1.prod 0 A u fun j => if j < 32 then g.1 else g.2
    simp only [ite_self, add_zero, show N.st W 0 = 0 by simp [st, ip]] at this
    simp only [this] at e
    simp only [sub_pow_char_pow, mul_sub, sum_sub_distrib, fr]
    linear_combination e
end Fr
#print axioms core_safe
end RecursiveVerifier
