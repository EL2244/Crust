import DealtWrap.Protocol.Statement.Shares
import Common.Tools.Ring
import Common.Tools.Norm
import Common.Tools.Challenge
import Common.Tools.Mean
/-! # The messages are additive, and what they add up to on true values -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Function Polynomial
open scoped ENNReal
variable {ι : Type}
instance primeM : Fact (Nat.Prime M) := ⟨by norm_num⟩
instance primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

/-! ## Pairings -/
theorem onVec_add (Δ Δ' : Vec 5 K) (a) : onVec (Δ + Δ') a = onVec Δ a + onVec Δ' a := by simp [onVec, sum_add_distrib]
theorem onVec_add' (Δ : Vec 5 K) (a a') : onVec Δ (a + a') = onVec Δ a + onVec Δ a' := by simp [onVec, add_smul, sum_add_distrib]
theorem onVec_sub' (Δ : Vec 5 K) (a a') : onVec Δ (a - a') = onVec Δ a - onVec Δ a' := by simp [onVec, sub_smul, sum_sub_distrib]
theorem onVec_zero (a) : onVec 0 a = 0 := by simp [onVec]
theorem onVec_single (i) (δ : K) (a) : onVec (Pi.single i δ) a = a i • δ := by
  rw [onVec, sum_eq_single i (fun l _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp), Pi.single_eq_same]
theorem onDig_add (m m' : Fin 27 → K) (d) : onDig (m + m') d = onDig m d + onDig m' d := by simp [onDig, sum_add_distrib]
theorem onDig_zero (d) : onDig 0 d = 0 := by simp [onDig]
theorem onDig_single (l) (δ : K) (d) : onDig (Pi.single l δ) d = words d l • δ := by
  rw [onDig, sum_eq_single l (fun i _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp), Pi.single_eq_same]
theorem star_add (Δ Δ' : Vec 5 K) (a) : star (Δ + Δ') a = star Δ a + star Δ' a := by
  funext e; simp only [star, onVec_add, Pi.add_apply]
theorem star_zero (a) : star 0 a = 0 := by funext e; simp only [star, onVec_zero, Pi.zero_apply]
theorem scale_singles {S : Type} [CommRing S] {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n S) :
    scale c v = ∑ e, c e • scale (Pi.single e 1) v := by
  have one (x : ℤ) (d : Fin 256 → ℤ) : scale (x • d) v = x • scale d v := by
    funext i; simp only [scale, ringMul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, mul_sum]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  have all (s : Finset (Fin 256)) : scale (∑ e ∈ s, c e • (Pi.single e 1 : Fin 256 → ℤ)) v = ∑ e ∈ s, c e • scale (Pi.single e 1) v := by
    induction s using Finset.induction_on with
    | empty => simp [zero_scale]
    | insert a s h ih => rw [sum_insert h, sum_insert h, add_scale, one, ih]
  rw [← all]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]
/-- `⟨c, Δ ⋆ a⟩ = ⟨Δ, c a⟩`. -/
theorem star_pair (Δ : Vec 5 K) (a) (c : Fin 256 → ℤ) : ∑ e, c e • star Δ a e = onVec Δ (scale c a) := by
  rw [scale_singles c a]
  simp only [star, onVec, smul_sum, Finset.sum_apply, Pi.smul_apply, sum_smul, smul_assoc]
  exact sum_comm

/-! ## Additivity -/
section Add
variable (A : Mat) (t : Vec 6 Fq) (D' : Vec 5 Fq) (D : Option (Vec 5 Fq)) (rq dg' : Dig) (c : Fin 256 → ℤ) (psi : Vec 5 (ZMod M))
theorem five {G : Type} [AddCommGroup G] (a a' u u' p p' d d' o o' : G) :
    a + a' + (u + u') - (p + p') - (d + d') + (o + o') = a + u - p - d + o + (a' + u' - p' - d' + o') := by abel
theorem three {G : Type} [AddCommGroup G] (a a' u u' p p' : G) : a + a' + (u + u' + (p + p')) = a + (u + p) + (a' + (u' + p')) := by
  abel
def checkHom : SetShare →+ Nine := .mk' (check A t D') fun σ σ' => by
  simp only [check, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, sum_add_distrib]; exact three ..
def responseHom : SetShare × TryShare →+ Vec 5 (ZMod M) := .mk' (fun x => response D c x.1 x.2) fun x y => by
  cases D <;> simp only [response, keyShare, Option.elim, Prod.fst_add, Prod.snd_add, neg_add, scale_add] <;> abel
theorem macShare_none (σ : SetShare) : macShare none σ = σ.2.2.2.1 := rfl
theorem macShare_some (σ : SetShare) : macShare (some D') σ = star σ.1.1 (lowered D') - σ.2.2.2.1 := rfl
theorem macShare_add (σ σ' : SetShare) : macShare D (σ + σ') = macShare D σ + macShare D σ' := by
  have e : (σ + σ').1.1 = σ.1.1 + σ'.1.1 := rfl
  have e' : (σ + σ').2.2.2.1 = σ.2.2.2.1 + σ'.2.2.2.1 := rfl
  cases D with
  | none => exact e'
  | some D => rw [macShare_some, macShare_some, macShare_some, e, e', star_add, add_sub_add_comm]
def lockHom : SetShare × TryShare →+ K := .mk' (fun x => lock D rq dg' c psi x.1 x.2) fun x y => by
  simp only [lock, Prod.fst_add, Prod.snd_add, macShare_add, onVec_add, onDig_add, Pi.add_apply, smul_add, sum_add_distrib]
  exact five ..
theorem pair_sum {X Y : Type} [AddCommMonoid X] [AddCommMonoid Y] (s : Finset ι) (f : ι → X) (g : ι → Y) :
    (∑ i ∈ s, f i, ∑ i ∈ s, g i) = ∑ i ∈ s, (f i, g i) := Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
variable (σ σ' : SetShare) (a a' : TryShare)
theorem check_add : check A t D' (σ + σ') = check A t D' σ + check A t D' σ' := (checkHom A t D').map_add σ σ'
theorem check_sub : check A t D' (σ - σ') = check A t D' σ - check A t D' σ' := (checkHom A t D').map_sub σ σ'
theorem check_sum (s : Finset ι) (σ : ι → SetShare) : check A t D' (∑ i ∈ s, σ i) = ∑ i ∈ s, check A t D' (σ i) :=
  map_sum (checkHom A t D') σ s
theorem response_add : response D c (σ + σ') (a + a') = response D c σ a + response D c σ' a' :=
  (responseHom D c).map_add (σ, a) (σ', a')
theorem response_sub : response D c (σ - σ') (a - a') = response D c σ a - response D c σ' a' :=
  (responseHom D c).map_sub (σ, a) (σ', a')
theorem response_sum (s : Finset ι) (σ : ι → SetShare) (a : ι → TryShare) :
    response D c (∑ i ∈ s, σ i) (∑ i ∈ s, a i) = ∑ i ∈ s, response D c (σ i) (a i) :=
  (congrArg (responseHom D c) (pair_sum s σ a)).trans (map_sum (responseHom D c) _ s)
theorem lock_add : lock D rq dg' c psi (σ + σ') (a + a') = lock D rq dg' c psi σ a + lock D rq dg' c psi σ' a' :=
  (lockHom D rq dg' c psi).map_add (σ, a) (σ', a')
theorem lock_sub : lock D rq dg' c psi (σ - σ') (a - a') = lock D rq dg' c psi σ a - lock D rq dg' c psi σ' a' :=
  (lockHom D rq dg' c psi).map_sub (σ, a) (σ', a')
theorem lock_sum (s : Finset ι) (σ : ι → SetShare) (a : ι → TryShare) :
    lock D rq dg' c psi (∑ i ∈ s, σ i) (∑ i ∈ s, a i) = ∑ i ∈ s, lock D rq dg' c psi (σ i) (a i) :=
  (congrArg (lockHom D rq dg' c psi) (pair_sum s σ a)).trans (map_sum (lockHom D rq dg' c psi) _ s)
/-- The lock reads of an attempt's share the part of `R` alone. -/
theorem lock_mask (x : Bits × Vec 5 (ZMod M)) (R : K) : lock D rq dg' c psi σ (x, R) = R + lock D rq dg' c psi σ (x, 0) := by
  simp only [lock, zero_add, add_sub_assoc, add_assoc]
end Add

/-! ## True values -/
/-- After a load on the true vector with all values from 8 on, `D - 4 - r` is `s₁` modulo `M`. -/
theorem lowered_sub {s₁ : Vec 5 ℤ} (hs : size s₁ ≤ 4) {D : Vec 5 Fq} (hD : ∀ i, 8 ≤ (D i).val) (i) :
    lowered D i - (((D - 4 - modq s₁ : Vec 5 Fq) i).val : ZMod M) = ((s₁ i : ℤ) : ZMod M) := by
  have b := abs_le.1 (size_le_iff_abs.1 hs i)
  have lt := ZMod.val_lt (D i)
  have h8 := hD i
  have e : ((D - 4 - modq s₁ : Vec 5 Fq) i) = (((D i).val - 4 - s₁ i : ℤ) : Fq) := by simp [modq]
  have v : ((((D - 4 - modq s₁ : Vec 5 Fq) i).val : ℕ) : ℤ) = (D i).val - 4 - s₁ i := by
    rw [e, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by push_cast at b; omega) (by push_cast at b; omega)
  rw [lowered, ← Int.cast_natCast (R := ZMod M) (ZMod.val ((D - 4 - modq s₁ : Vec 5 Fq) i)), v]
  push_cast; ring
/-- The vector that a party of a ready set holds fits the true values: none under the bit, and else the true one. -/
def Fits (holds : Bool) (s : Pair) (f : SetFree) (D : Option (Vec 5 Fq)) : Prop :=
  if holds then D = none else ∃ D', D = some D' ∧ (∀ i, 8 ≤ (D' i).val) ∧ f.2.2.1 = D' - 4 - modq s.1
section True
variable {holds : Bool} (A : Mat) {s : Pair} {f : SetFree} {D : Option (Vec 5 Fq)} (hs : size s.1 ≤ 4) (h : Fits holds s f D)
include hs h
theorem key_true : keyShare D (f, setValues holds A s f) + D.elim 0 lowered = fun i => ((s.1 i : ℤ) : ZMod M) := by
  cases holds
  · obtain ⟨D', rfl, h8, e⟩ := h
    funext i
    simp only [keyShare, setValues, Option.elim, Pi.add_apply, Pi.neg_apply, e, Bool.false_eq_true, if_false]
    rw [← lowered_sub hs h8 i]; ring
  · cases (h : D = none); funext i; simp [keyShare, setValues]
/-- The responses add up to `ψ = ξ + c s₁`, with what the coordinator adds. -/
theorem response_true (c : Fin 256 → ℤ) (a : TryShare) : response D c (f, setValues holds A s f) a + scale c (D.elim 0 lowered) =
    fun i => a.1.2 i + ((scale c s.1 i : ℤ) : ZMod M) := by
  rw [response, add_assoc, ← scale_add, key_true A hs h]
  funext i; rw [Pi.add_apply, cast_scale]
/-- The locks add up to `R + ⟨Δ, c s₁ - ψ*⟩ - ⟨Δ', dg'⟩`. -/
theorem lock_true (rq dg' : Dig) (c : Fin 256 → ℤ) (psi) (a : TryShare) : lock D rq dg' c psi (f, setValues holds A s f) a =
    a.2 + onVec f.1 ((fun i => ((scale c s.1 i : ℤ) : ZMod M)) - psi) - onDig f.2.1 dg' := by
  have e : macShare D (f, setValues holds A s f) = star f.1 fun i => ((s.1 i : ℤ) : ZMod M) := by
    rw [← key_true A hs h]
    cases D
    · simp [macShare, keyShare, setValues]
    · funext e
      simp only [macShare, keyShare, setValues, Option.elim, Pi.sub_apply, star, neg_add_eq_sub, scale_sub, onVec_sub']
  have e' : (fun i => ((scale c s.1 i : ℤ) : ZMod M)) = scale c fun i => ((s.1 i : ℤ) : ZMod M) := funext fun i => cast_scale ..
  rw [lock, e, star_pair, onVec_sub', e']
  simp only [setValues, onDig_zero]; abel
end True

/-! ## The check at loading -/
/-- The product over the nine values of a short coefficient. -/
def product (x : Fq) : Fq := ∏ b ∈ Icc (-4 : ℤ) 4, (x - b)
theorem degree_le (e : Fq) : (∏ b ∈ Icc (-4 : ℤ) 4, (C (e - b) - X : Fq[X])).natDegree < 10 := by
  refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 1 fun b _ => ?_).trans (by decide)))
  exact (natDegree_sub_le _ _).trans (by rw [natDegree_C, natDegree_X]; rfl)
theorem coef_sum (e r : Fq) : coef e 0 + ∑ a : Fin 9, coef e (a.val + 1) * r ^ (a.val + 1) = product (e - r) := by
  have := eval_eq_sum_range' (degree_le e) r
  rw [eval_prod, sum_range_succ', Finset.sum_range] at this
  simp only [eval_sub, eval_C, eval_X, pow_zero, mul_one] at this
  rw [product, add_comm]
  exact this.symm.trans (prod_congr rfl fun b _ => by ring)
theorem product_eq_zero {x : Fq} : product x = 0 ↔ x.valMinAbs.natAbs ≤ 4 := by
  rw [product, prod_eq_zero_iff]
  constructor
  · rintro ⟨b, hb, e⟩
    rw [mem_Icc] at hb
    rw [sub_eq_zero.1 e, (ZMod.valMinAbs_spec _ b).2 ⟨rfl, by simp only [q, Set.mem_Ioc]; omega⟩]
    omega
  · exact fun h => ⟨x.valMinAbs, mem_Icc.2 (by omega), by simp⟩
theorem checked_sub (A : Mat) (t : Vec 6 Fq) (a r : Vec 5 Fq) (j) : checked A t a j - checked A 0 r j = checked A t (a - r) j := by
  rcases j with j | j <;> simp [checked, app_sub]; ring
/-- The messages of step 2 add up to `κ_S + ∑ g_j ∏ (E_j - b - ϱ_j)`. -/
theorem check_true (holds A t s) (D : Vec 5 Fq) (f : SetFree) : check A t D (f, setValues holds A s f) =
    f.2.2.2.1 + ∑ j, product (checked A t (D - 4 - f.2.2.1) j) • f.2.2.2.2 j := by
  simp only [check, setValues, smul_smul, ← sum_smul, ← add_smul, coef_sum, checked_sub]
theorem checked_key (A : Mat) {s : Pair} (hs : size s.1 ≤ 4 ∧ size s.2 ≤ 4) (j) : product (checked A (image A s) (modq s.1) j) = 0 := by
  have one {n} {v : Vec n ℤ} (h : size v ≤ 4) (i) : product ((v i : ℤ) : Fq) = 0 :=
    prod_eq_zero (mem_Icc.2 (abs_le.1 (size_le_iff_abs.1 h i))) (sub_self _)
  rcases j with j | j
  · exact one hs.1 j
  · simpa [checked, Common.image, modq] using one hs.2 (j.castLE (by norm_num))
/-- `π₈ = 9 E`. -/
theorem coef_eight (e : Fq) : coef e 8 = 9 * e := by
  have h : ∏ b ∈ Icc (-4 : ℤ) 4, (C (e - b) - X : Fq[X]) = -∏ b ∈ Icc (-4 : ℤ) 4, (X - C (e - b)) := by
    simp only [← neg_sub X, prod_neg]; rw [show #(Icc (-4 : ℤ) 4) = 9 by decide]; norm_num
  have := prod_X_sub_C_coeff_card_pred (Icc (-4 : ℤ) 4) (fun b => (e - b : Fq)) (by decide)
  rw [show #(Icc (-4 : ℤ) 4) - 1 = 8 by decide] at this
  rw [coef, h, coeff_neg, this, neg_neg, sum_sub_distrib, ← Int.cast_sum, show ∑ b ∈ Icc (-4 : ℤ) 4, b = 0 by decide, sum_const,
    show #(Icc (-4 : ℤ) 4) = 9 by decide]
  simp

/-! ## Encodings and sizes -/
theorem Text.vals_of {n b : ℕ} {v : Fin n → ℕ} (h : ∀ i, v i < 2 ^ b) : (Text.of b v).vals = v := funext fun i =>
  (congrArg Fin.val ((finFunctionFinEquiv (m := 2) (n := b)).apply_symm_apply (Fin.ofNat (2 ^ b) (v i)))).trans (Nat.mod_eq_of_lt (h i))
theorem digits_eq {b n : ℕ} {u v : ℕ} (hu : u < b ^ n) (hv : v < b ^ n) (h : ∀ l < n, u / b ^ l % b = v / b ^ l % b) : u = v := by
  induction n generalizing u v with
  | zero => simp only [pow_zero] at hu hv; omega
  | succ n ih =>
    have h0 := h 0 n.succ_pos
    simp only [pow_zero, Nat.div_one] at h0
    have := ih (u := u / b) (v := v / b) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))
      fun l hl => by simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using h (l + 1) (Nat.succ_lt_succ hl)
    rw [← Nat.div_add_mod u b, ← Nat.div_add_mod v b, this, h0]
theorem words_injective : Injective words := fun d d' h => by
  have val (d : Dig) : ∑ i, (d i).val * 256 ^ i.val = (finFunctionFinEquiv d).val := (finFunctionFinEquiv_apply d).symm
  have lt (d : Dig) : (finFunctionFinEquiv d).val < (2 ^ 19) ^ 27 := (finFunctionFinEquiv d).isLt.trans (by norm_num)
  refine finFunctionFinEquiv.injective (Fin.ext (digits_eq (lt d) (lt d') fun l hl => ?_))
  have e := congrFun h ⟨l, hl⟩
  have small (n : ℕ) : n % 2 ^ 19 < M := (Nat.mod_lt _ (by norm_num)).trans (by norm_num)
  simp only [words, val] at e
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (small _), Nat.mod_eq_of_lt (small _), pow_mul] at e
theorem words_differ {d d' : Dig} (h : d ≠ d') : ∃ l, words d l - words d' l ≠ 0 := by
  by_contra n
  push Not at n
  exact h (words_injective (funext fun l => sub_eq_zero.1 (n l)))
theorem trits_differ {a b : ℤ} (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) (h : a ≠ b) :
    ((a - b : ℤ) : ZMod M) ≠ 0 := fun e => by
  have d : ((M : ℕ) : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) M).1 e
  have ne : a - b ≠ 0 := sub_ne_zero.2 h
  have le := Int.le_of_dvd (abs_pos.2 ne) ((dvd_abs _ _).2 d)
  have small : |a - b| ≤ 2 := by clear le d e; rw [abs_le]; omega
  exact absurd (le.trans small) (by norm_num)
theorem challenges_differ {c c' : Fin 256 → ℤ} (hc : ∃ o, c = sampleInBall o) (hc' : ∃ o, c' = sampleInBall o) (h : c ≠ c') :
    ∃ e, ((c e - c' e : ℤ) : ZMod M) ≠ 0 :=
  let ⟨k, hk⟩ := Function.ne_iff.1 h
  ⟨k, trits_differ (hc.elim fun o e => e ▸ sampleInBall_trit o k) (hc'.elim fun o e => e ▸ sampleInBall_trit o k) hk⟩
theorem card_K : Fintype.card K = M ^ 11 := (Fintype.card_fun ..).trans (congrArg₂ _ (ZMod.card _) (Fintype.card_fin _))
theorem card_Nine : Fintype.card Nine = q ^ 9 := (Fintype.card_fun ..).trans (congrArg₂ _ (ZMod.card _) (Fintype.card_fin _))
theorem card_Bits : Fintype.card Bits = 2 ^ 256 :=
  ((Fintype.card_fun ..).trans (congrArg₂ _ ((Fintype.card_fun ..).trans (congrArg₂ _ (ZMod.card _) (Fintype.card_fin _)))
    (Fintype.card_fin _))).trans (pow_mul ..).symm
end DealtWrap.Protocol
