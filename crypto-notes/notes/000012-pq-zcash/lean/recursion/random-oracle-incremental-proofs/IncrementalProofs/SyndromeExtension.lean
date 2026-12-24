import IncrementalProofs.LinMixFragments
/-! Syn_mu, l_c, the extension of h. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] {a : ℕ}

/-- <y> = sum y_i g_i -/
def ang (g : Fin a → K) (y : Fin a → Bool) : K := ∑ i, bv y i * g i
/-- l_c(x) = sum x_i g_i^(2^c) -/
def lc (g : Fin a → K) (c : ℕ) (x : Fin a → K) : K := ∑ i, x i * g i ^ 2 ^ c
/-- Syn_mu for Del = 2^n -/
def SynW (g : Fin a → K) (n : ℕ) (mu : K) (x : Fin a → K) : K :=
  ∏ i ∈ Finset.range n, (1 + mu ^ 2 ^ i * lc g i x)

theorem lc_bv [CharP K 2] (g : Fin a → K) (c : ℕ) (y : Fin a → Bool) :
    lc g c (bv y) = ang g y ^ 2 ^ c := by
  rw [ang, sum_pow_char_pow 2 c]
  exact Finset.sum_congr rfl fun i _ => by unfold bv; split_ifs <;> simp

theorem prod_one_add_pow (x : K) (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 + x ^ 2 ^ i) = ∑ b ∈ Finset.range (2 ^ n), x ^ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, pow_succ, mul_two, Finset.sum_range_add, mul_add, mul_one,
      Finset.sum_mul]
    simp [pow_add, mul_comm]

theorem synW_bv [CharP K 2] (g : Fin a → K) (n : ℕ) (mu : K) (y : Fin a → Bool) :
    SynW g n mu (bv y) = ∑ b ∈ Finset.range (2 ^ n), mu ^ b * ang g y ^ b := by
  simp only [SynW, lc_bv, ← mul_pow]; exact prod_one_add_pow _ n

/-- total degree ≤ D, closed under composition -/
def TDeg {ι : Type} (D : ℕ) (W : (ι → K) → K) : Prop :=
  ∃ P : MvPolynomial ι K, P.totalDegree ≤ D ∧ ∀ x, W x = MvPolynomial.eval x P
theorem TDeg.indDeg {D : ℕ} {W : (Fin a → K) → K} : TDeg D W → IndDeg D W
  | ⟨P, h, e⟩ => by rw [funext e]; exact indDeg_of_totalDegree P h
section
variable {ι : Type} {D E : ℕ} {W W' : (ι → K) → K}
theorem TDeg.const (c : K) : TDeg D (fun _ : ι → K => c) := ⟨.C c, by simp, by simp⟩
theorem TDeg.var (i : ι) : TDeg 1 (fun x : ι → K => x i) := ⟨.X i, by simp, by simp⟩
theorem TDeg.mono (h : D ≤ E) : TDeg D W → TDeg E W | ⟨P, h', e⟩ => ⟨P, h'.trans h, e⟩
theorem TDeg.add : TDeg D W → TDeg D W' → TDeg D (fun x => W x + W' x)
  | ⟨P, h, e⟩, ⟨Q, h', e'⟩ =>
    ⟨P + Q, (MvPolynomial.totalDegree_add P Q).trans (max_le h h'), by simp [e, e']⟩
theorem TDeg.mul : TDeg D W → TDeg E W' → TDeg (D+E) (fun x => W x * W' x)
  | ⟨P, h, e⟩, ⟨Q, h', e'⟩ =>
    ⟨P * Q, (MvPolynomial.totalDegree_mul P Q).trans (add_le_add h h'), by simp [e, e']⟩
theorem TDeg.cmul (c : K) (h : TDeg D W) : TDeg D (fun x => c * W x) := by
  simpa using (TDeg.const (D := 0) c).mul h
theorem TDeg.sum {κ : Type} (s : Finset κ) {W : κ → (ι → K) → K} (h : ∀ b ∈ s, TDeg D (W b)) :
    TDeg D (fun x => ∑ b ∈ s, W b x) := by
  induction s using Finset.induction_on with
  | empty => simpa using TDeg.const (0 : K)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem TDeg.prod {κ : Type} (s : Finset κ) {W : κ → (ι → K) → K} (d : κ → ℕ)
    (h : ∀ b ∈ s, TDeg (d b) (W b)) : TDeg (∑ b ∈ s, d b) (fun x => ∏ b ∈ s, W b x) := by
  induction s using Finset.induction_on with
  | empty => simpa using TDeg.const (1 : K)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem TDeg.pow (h : TDeg D W) (n : ℕ) : TDeg (n * D) (fun x => W x ^ n) := by
  simpa using TDeg.prod (Finset.range n) (W := fun _ => W) (fun _ => D) fun _ _ => h
/-- composition multiplies degrees -/
theorem TDeg.comp {κ : Type} [Fintype ι] (hW : TDeg D W) {ph : (κ → K) → ι → K}
    (h : ∀ i, TDeg E (fun x => ph x i)) : TDeg (D * E) (fun x => W (ph x)) := by
  obtain ⟨P, hP, e⟩ := hW
  simp only [e, MvPolynomial.eval_eq']
  refine TDeg.sum _ fun s hs => TDeg.cmul _ ?_
  refine (TDeg.prod Finset.univ (fun i => s i * E) fun i _ => (h i).pow (s i)).mono ?_
  rw [← Finset.sum_mul]
  refine Nat.mul_le_mul_right _ (le_trans ?_ ((MvPolynomial.le_totalDegree hs).trans hP))
  rw [Finsupp.sum_fintype _ _ (by simp)]
end

theorem tdeg_lc (g : Fin a → K) (c : ℕ) : TDeg 1 (lc g c) :=
  TDeg.sum _ fun i _ => (TDeg.var i).mul (TDeg.const (D := 0) _)
theorem tdeg_synW (g : Fin a → K) (n : ℕ) (mu : K) : TDeg n (SynW g n mu) := by
  unfold SynW
  simpa using TDeg.prod (Finset.range n) (fun _ => 1)
    (W := fun i x => 1 + mu ^ 2 ^ i * lc g i x) fun i _ => (TDeg.const 1).add ((tdeg_lc g i).cmul _)

/-- <.> is injective when the g_i are independent over GF(2) -/
theorem ang_injective [Algebra (ZMod 2) K] {g : Fin a → K} (hg : LinearIndependent (ZMod 2) g) :
    Function.Injective (ang g) := by
  intro y y' h
  have := Fintype.linearIndependent_iffₛ.1 hg (fun i => if y i then 1 else 0)
    (fun i => if y' i then 1 else 0) (by simpa [ang, bv] using h)
  funext i
  have := this i
  cases hy : y i <;> cases hy' : y' i <;> simp_all

/-- Tr(x) = sum_(c<M) x^(2^c) -/
def trc (M : ℕ) (x : K) : K := ∑ c ∈ Finset.range M, x ^ 2 ^ c
/-- the extension h^_i, gi = g_i, P_n (n < t) the coin -/
def hext (g : Fin a → K) (M t : ℕ) (gi : K) (P : ℕ → K) (w : Fin a → K) : K :=
  ∑ c ∈ Finset.range M, gi ^ 2 ^ c * ∑ n ∈ Finset.range t, P n ^ 2 ^ c *
    ∏ b ∈ n.bitIndices.toFinset, lc g ((c + b) % M) w

theorem hext_bv [CharP K 2] [Fintype K] {M : ℕ} (hM : Fintype.card K = 2 ^ M) (g : Fin a → K) (t : ℕ)
    (gi : K) (P : ℕ → K) (y : Fin a → Bool) :
    hext g M t gi P (bv y) = trc M (gi * ∑ n ∈ Finset.range t, P n * ang g y ^ n) := by
  have per : ∀ (x : K) (e : ℕ), x ^ 2 ^ (e % M) = x ^ 2 ^ e := by
    intro x e
    conv_rhs => rw [← Nat.mod_add_div e M, pow_add, pow_mul, pow_mul, ← hM, FiniteField.pow_card_pow]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_pow, sum_pow_char_pow 2 c]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow]; congr 1
  simp only [lc_bv, per, Finset.prod_pow_eq_pow_sum, pow_add, ← Finset.mul_sum,
    Finset.twoPowSum_toFinset_bitIndices, ← pow_mul, mul_comm]

theorem card_bits_le {n d : ℕ} (h : n + 1 < 2 ^ (d+1)) : n.bitIndices.toFinset.card ≤ d := by
  by_contra hc
  have h1 : ∑ i ∈ n.bitIndices.toFinset, 2 ^ i = n := Finset.twoPowSum_toFinset_bitIndices n
  have key : ∀ (k : ℕ) (s : Finset ℕ), s.card = k → 2 ^ k ≤ ∑ i ∈ s, 2 ^ i + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro s hs
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      have hm := s.max'_mem hne
      have h2 := ih (s.erase (s.max' hne)) (by rw [Finset.card_erase_of_mem hm]; omega)
      have h3 : s ⊆ Finset.range (s.max' hne + 1) := fun x hx =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (s.le_max' x hx))
      have h4 := Finset.card_le_card h3
      rw [Finset.card_range] at h4
      have h5 : 2 ^ k ≤ 2 ^ s.max' hne := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [← Finset.add_sum_erase _ _ hm, pow_succ]; omega
  have := key _ _ (rfl : n.bitIndices.toFinset.card = _)
  have h6 : 2 ^ (d+1) ≤ 2 ^ n.bitIndices.toFinset.card := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- degree of h^ is at most floor(lg t), t = 4k -/
theorem tdeg_hext (g : Fin a → K) (M t : ℕ) (gi : K) (P : ℕ → K) :
    TDeg (Nat.log 2 t) (hext g M t gi P) := by
  refine TDeg.sum _ fun c _ => TDeg.cmul _ (TDeg.sum _ fun n hn => TDeg.cmul _ ?_)
  refine (TDeg.prod _ (fun _ => 1) fun b _ => tdeg_lc g _).mono ?_
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t
  have := Finset.mem_range.1 hn
  simpa using card_bits_le (by omega)

example : CharP (GaloisField 2 6) 2 := inferInstance

#print axioms synW_bv
#print axioms tdeg_synW
#print axioms TDeg.comp
#print axioms ang_injective
#print axioms hext_bv
#print axioms tdeg_hext
end IncrementalProofs
