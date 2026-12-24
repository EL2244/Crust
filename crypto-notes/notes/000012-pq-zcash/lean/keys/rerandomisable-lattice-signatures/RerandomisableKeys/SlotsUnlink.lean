import RerandomisableKeys.SlotsSum
import RerandomisableKeys.SlotsPsi
import RerandomisableKeys.SlotsTests
import RerandomisableKeys.TablesSigner
import RerandomisableKeys.ComposedUnlinkability
/-! Theorems 4 and 5 at the parameters of Section 7: ML-DSA's ring, Rand with its tests, the signer of Appendix B. -/
namespace EitherOrderSigning.ManyMessageSet.Slots
open DecisionTreeGames Classical Finset NegacyclicNorm Tables
open scoped ENNReal
abbrev Cl := Fin 6 × Fin 256 → Fin 16368
/-- r, e and δ t1, slot by slot -/
def ρ (r : Rr) (j : Fin 10) : Fin 256 → Fq := slotOf (rInt r j)
def ε (e : Ee) (p : Fin 6 × Fin 256) : Fq := slotOf (eInt e p.1) p.2
def del (c : Cl) (p : Fin 6 × Fin 256) : Fq := slotOf (fun i => 512 * (c (p.1, i) : ℕ)) p.2
def ok (r : Rr) (e : Ee) : Prop := ok1 r ∧ ok2 e
theorem slot_inj {a b : Fin 256 → ℤ} (h : ∀ s, slotOf a s = slotOf b s) (n : ∀ i, |a i - b i| < q) : a = b := funext fun i => by
  have := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := fun i => ((a - b) i : Fq)) ω_inj fun s => (slotOf_sub a b s).trans (sub_eq_zero.2 (h s))
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 (congrFun this i)) (n i))
theorem inj : Function.Injective fun x : Cl × Ee => del x.1 + ε x.2 := fun x y h => by
  have : ∀ p : Fin 6 × Fin 256, x.1 p = y.1 p ∧ x.2.1 p = y.2.1 p ∧ x.2.2 p = y.2.2 p := fun ⟨k, i⟩ => by
    have b := fun i => And.intro (And.intro (x.1 (k, i)).2 (y.1 (k, i)).2) (And.intro (x.2.1 (k, i)).2 (y.2.1 (k, i)).2)
    have := congrFun (slot_inj (a := (fun i => 512 * ((x.1 (k, i) : ℕ) : ℤ)) + eInt x.2 k) (b := (fun i => 512 * ((y.1 (k, i) : ℕ) : ℤ)) + eInt y.2 k)
      (fun s => by rw [slotOf_add, slotOf_add]; exact congrFun h (k, s)) fun i => by
        have := b i; simp only [Pi.add_apply, eInt, abs_lt, q]; split <;> split <;> omega) i
    have := b i
    simp only [Pi.add_apply, eInt, Fin.ext_iff] at *
    cases u : x.2.2 (k, i) <;> cases v : y.2.2 (k, i) <;> simp [u, v] at * <;> omega
  exact Prod.ext (funext fun p => (this p).1) (Prod.ext (funext fun p => (this p).2.1) (funext fun p => (this p).2.2))
theorem Pr_equiv {Ω Λ : Type} [Fintype Ω] [Fintype Λ] (e : Ω ≃ Λ) (p : Λ → Prop) : Pr (fun a => p (e a)) = Pr p := by
  simp only [Pr, avg, e.sum_comp fun b => ind (p b), Fintype.card_congr e]
theorem Pr_rows {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] (P : Ω × Ω → Prop) :
    Pr (fun p : (I → Ω) × (I → Ω) => ∀ i, P (p.1 i, p.2 i)) = Pr P ^ Fintype.card I := by
  rw [← Pr_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => Ω) fun _ => Ω), ← card_univ, ← prod_const, Pr, Pr, ← avg_pi fun _ a => ind (P a)]
  exact congrArg avg (funext fun a => ind_all fun i => P (a i))
theorem slot_shift (a b : Fin 256 → ℤ) (c : ℤ) (s) : slotOf (fun i => a i - c) s = slotOf (fun i => b i - c) s ↔ slotOf a s = slotOf b s := by
  rw [show (fun i => a i - c) = a - fun _ => c from rfl, show (fun i => b i - c) = b - fun _ => c from rfl, slotOf_sub, slotOf_sub, sub_left_inj]
theorem Pr_r (S) : Pr (fun r : Rr × Rr => S ⊆ zs (ρ r.1 - ρ r.2)) = col 384 S ^ 10 := by
  refine Eq.trans ?_ ((Pr_equiv ((Equiv.curry ..).prodCongr (Equiv.curry ..)) _).trans (Pr_rows (I := Fin 10) _))
  congr; funext r
  simp only [subset_iff, zs, mem_filter, mem_univ, true_and, Pi.sub_apply, sub_eq_zero, ρ]
  exact propext ⟨fun h j s m => (slot_shift _ _ 192 s).1 (h m j), fun h s m j => (slot_shift _ _ 192 s).2 (h j s m)⟩
def signed : Fin 256 × Bool ≃ Fin 512 where
  toFun a := if a.2 then ⟨256 + a.1, by omega⟩ else ⟨255 - a.1, by omega⟩
  invFun v := if h : v.val < 256 then (⟨255 - v, by omega⟩, false) else (⟨v - 256, by omega⟩, true)
  left_inv := by decide +kernel
  right_inv := by decide +kernel
def box : Ee ≃ (Fin 6 → Fin 256 → Fin 512) :=
  (Equiv.arrowProdEquivProdArrow _ (fun _ => Fin 256) fun _ => Bool).symm.trans (((Equiv.refl _).arrowCongr signed).trans (Equiv.curry ..))
theorem box_eq (e k) : eInt e k = fun i => ((box e k i : ℕ) : ℤ) - 256 := funext fun i => by
  have := (e.1 (k, i)).2
  show _ = ((signed (e.1 (k, i), e.2 (k, i)) : ℕ) : ℤ) - 256
  unfold eInt; cases e.2 (k, i) <;> simp [signed] <;> omega
theorem Pr_e (S) : Pr (fun e : Ee × Ee => ∀ p, p.2 ∈ S → ε e.1 p = ε e.2 p) = col 512 S ^ 6 := by
  refine Eq.trans ?_ ((Pr_equiv (box.prodCongr box) _).trans (Pr_rows (I := Fin 6) _))
  congr; funext e
  simp only [ε, box_eq, slot_shift, Prod.forall, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd]
theorem col_univ {N : ℕ} [NeZero N] (h : N ≤ 512) : col N univ ≤ 1 / (N : ℝ) ^ 256 := by
  refine (Pr_mono (q := fun p => p.2 = p.1) fun p e => funext fun i => Fin.ext ?_).trans_eq ?_
  · have := congrFun (slot_inj (fun s => e s (mem_univ _)) fun i => by have := (p.1 i).2; have := (p.2 i).2; simp only [abs_lt, q]; omega) i
    omega
  · simp only [Pr, avg_prod, avg_eq, avg_const]; simp
def fam : Finset (Finset (Fin 256)) := univ.filter fun S => S.card = 1 ∨ (2 ≤ S.card ∧ S.card ≤ 140) ∨ S = univ
noncomputable def cc (S : Finset (Fin 256)) : ℝ := if S.card = 1 then 6.01 / 2 ^ 229 else ((q : ℝ) ^ S.card * col 512 S) ^ 6
theorem mem_zs {F σ ι : Type} [Field F] [Fintype σ] [Fintype ι] (d : ι → σ → F) (s) : s ∈ zs d ↔ ∀ j, d j s = 0 := by simp [zs]
theorem in_fam (r r') (h : (zs (ρ r - ρ r')).Nonempty) : zs (ρ r - ρ r') ∈ fam := by
  have := h.card_pos
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases le_or_gt (zs (ρ r - ρ r')).card 140 with c | c
  · exact (Nat.lt_or_ge 1 _).elim (fun a => .inr (.inl ⟨a, c⟩)) fun a => .inl (le_antisymm a this)
  suffices ∀ s j, (ρ r - ρ r') j s = 0 from .inr (.inr (eq_univ_iff_forall.2 fun s => (mem_zs (ρ r - ρ r') s).2 (this s)))
  intro s j
  have := many_slots (rInt r j - rInt r' j) (fun i => by have := (r (j, i)).2; have := (r' (j, i)).2; simp only [Pi.sub_apply, rInt, abs_le]; omega) (zs (ρ r - ρ r'))
    (fun s m => (slotOf_sub ..).trans ((mem_zs (ρ r - ρ r') s).1 m j)) c
  exact (slotOf_sub ..).symm.trans (by rw [this]; simp [slotOf])
theorem cov_le (S) : 0 ≤ cc S ∧ ∀ r r', cov ε S (fun e => ind (ok r e)) (fun e => ind (ok r' e)) ≤ cc S := by
  have n : 0 ≤ col 512 S := col_nonneg
  unfold cc; split_ifs with h
  · obtain ⟨s, rfl⟩ := card_eq_one.1 h
    refine ⟨by positivity, fun r r' => ?_⟩
    by_cases o : ok1 r ∧ ok1 r'
    · have two : (2 : Fq) ≠ 0 := by decide +kernel
      have k := (cov_one ψ (ZMod.isPrimitive_stdAddChar q) (fun j (m : Fin 256) => (2 * m.val + 1) / 2 * ω s ^ j.val) (-∑ j : Fin 256, ω s ^ j.val / 2) ε s okM
        fun e i => by
          simp only [ε, slotOf, eInt, ← sum_neg_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          split <;> push_cast <;> field_simp <;> ring).2
      rw [show (fun e => ind (ok r e)) = fun e : Ee => ind (okM e.1) from funext fun e => by rw [ok, and_iff_right o.1, ok2_iff],
        show (fun e => ind (ok r' e)) = fun e : Ee => ind (okM e.1) from funext fun e => by rw [ok, and_iff_right o.2, ok2_iff]]
      rw [Fintype.card_fin] at k
      refine le_trans (by convert k) (le_trans (sub_le_sub_right (pow_le_pow_left₀ (add_nonneg zero_le_one (sum_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _))
        (add_le_add_right (psi s) 1) 6) 1) (by norm_num))
    · refine le_trans (le_of_eq ?_) (by positivity)
      rcases not_and_or.1 o with o | o <;> simp only [cov, ok, o, false_and, ind_neg not_false, zero_mul, mul_zero, avg_const]
  · refine ⟨pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) n) _, fun r r' => le_trans (by convert cov_plain ε S (ok r) (ok r')) (le_of_eq ?_)⟩
    rw [mul_pow, ← Pr_e, ZMod.card, Fintype.card_fin]
/-- X < 2 ^ (-444.8) -/
theorem X_le : XX ρ fam cc ≤ 36100 / (q : ℝ) ^ 20 := by
  have nn : ∀ S, 0 ≤ col 384 S ^ 10 * cc S := fun S => mul_nonneg (pow_nonneg col_nonneg _) (cov_le S).1
  simp only [XX, Pr_r, fam, filter_or]
  refine (sum_union_le_add_of_nonneg nn).trans ((add_le_add (sum_le_card_nsmul _ _ (((1 + 1 / 2 ^ 20) / q : ℝ) ^ 10 * (6.01 / 2 ^ 229)) fun S m => ?_)
    ((sum_union_le_add_of_nonneg nn).trans (add_le_add (le_of_eq_of_le (sum_congr rfl fun S m => ?_) col_sum)
      (?_ : _ ≤ (1 / (384 : ℝ) ^ 256) ^ 10 * (q ^ 256 * (1 / 512 ^ 256)) ^ 6)))).trans ?_)
  · obtain ⟨s, rfl⟩ := card_eq_one.1 (mem_filter.1 m).2
    rw [cc, if_pos (card_singleton s)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ col_nonneg (col_one s) _) (by positivity)
  · rw [cc, if_neg (by have := (mem_filter.1 m).2; omega)]
  · rw [filter_eq', if_pos (mem_univ _), sum_singleton, cc, card_univ, Fintype.card_fin, if_neg (by norm_num)]
    have a := col_univ (N := 384) (by norm_num); have b := col_univ (N := 512) le_rfl
    rw [Nat.cast_ofNat] at a b
    exact mul_le_mul (pow_le_pow_left₀ col_nonneg a 10) (pow_le_pow_left₀ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) col_nonneg)
      (mul_le_mul_of_nonneg_left b (pow_nonneg (Nat.cast_nonneg _) _)) 6) (pow_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) col_nonneg) _)
      (pow_nonneg (one_div_nonneg.2 (pow_nonneg (by norm_num) _)) _)
  · rw [show (univ.filter fun S : Finset (Fin 256) => S.card = 1) = powersetCard 1 univ from (powersetCard_eq_filter.trans (by rw [powerset_univ])).symm,
      card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_one_right]
    have : (1 / (384 : ℝ) ^ 256) ^ 10 * (q ^ 256 * (1 / 512 ^ 256)) ^ 6 ≤ 1 / q ^ 20 := by
      have : q ^ 20 * (q ^ 256) ^ 6 ≤ (384 ^ 256) ^ 10 * (512 ^ 256) ^ 6 := by decide +kernel
      rw [mul_one_div, div_pow, div_pow, one_pow, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
      have := (Nat.cast_le (α := ℝ)).2 this
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this; exact this
    refine (add_le_add_right (add_le_add_right this _) _).trans (by norm_num [q])
  where sum_union_le_add_of_nonneg {f : Finset (Fin 256) → ℝ} (h : ∀ S, 0 ≤ f S) {s t : Finset (Finset (Fin 256))} : ∑ S ∈ s ∪ t, f S ≤ ∑ S ∈ s, f S + ∑ S ∈ t, f S :=

    (le_add_of_nonneg_right (sum_nonneg fun S _ => h S)).trans_eq (sum_union_inter (s₁ := s) (s₂ := t))

variable {K : Type} [CommRing K] [Algebra ℝ K] (N : Neg 256 K)
/-- a ring element in slot s -/
noncomputable def nt (s : Fin 256) : N.R →+ Fq := .mk' (fun z => slotOf (cf N z) s) fun y z => by
  rw [← slotOf_add]; congr 1; funext i; exact Int.cast_injective (α := ℝ) (by simp [cf_cast])
theorem nt_ofCf (s a) : nt N s (ofCf N a) = slotOf a s := congrArg (slotOf · s) (cf_ofCf N a)
theorem nt_X (s) (i : ℕ) (z : N.R) : nt N s ((⟨N.X, Algebra.self_mem_adjoin_singleton ℤ _⟩ : N.R) ^ i * z) = ω s ^ i * nt N s z := by
  set X : N.R := ⟨N.X, Algebra.self_mem_adjoin_singleton ℤ _⟩
  have p : ∀ k, nt N s (X ^ k) = ω s ^ k := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases lt_or_ge k 256 with h | h
      · rw [show X ^ k = ofCf N (Pi.single ⟨k, h⟩ 1) by simp [ofCf, Pi.single_apply, X], nt_ofCf]; simp [slotOf, Pi.single_apply]
      · rw [← Nat.sub_add_cancel h, pow_add, pow_add, ω_256, show X ^ 256 = -1 from Subtype.ext N.hX, mul_neg_one, mul_neg_one, map_neg, ih _ (by omega)]
  rw [← ofCf_cf N z, nt_ofCf, ofCf, slotOf, mul_sum, mul_sum, map_sum]
  exact sum_congr rfl fun j _ => by rw [mul_smul_comm, ← pow_add, map_zsmul, p, pow_add, zsmul_eq_mul]; ring
abbrev Params := (Fin 6 × Fin 256 → Fin 10 → Fq) × (Fin 6 × Fin 256 → Fq)
abbrev Secret := Fin 10 ⊕ Fin 6 → Fin 256 → ℤ
def slots (s : Secret) : (Fin 10 → Fin 256 → Fq) × (Fin 6 × Fin 256 → Fq) := (fun j => slotOf (s (.inl j)), fun p => slotOf (s (.inr p.1)) p.2)
/-- Φ(y) = A y1 + y2 - y0 (δ t1 - b0) -/
noncomputable def Φ (A : Params) (t1 : Cl) (y : Y N) (p : Fin 6 × Fin 256) : Fq :=
  ∑ j, A.1 p j * nt N p.2 (y.2 (.inl j)) + nt N p.2 (y.2 (.inr p.1)) - nt N p.2 y.1 * (del t1 p - A.2 p)
theorem nv_ofCf (a : Secret) : nv N (fun j => ofCf N (a j)) = √((∑ p : (Fin 10 ⊕ Fin 6) × Fin 256, a p.1 p.2 ^ 2 : ℤ) : ℝ) := by simp [nv, ofCf_repr]
variable {Ky : Type} (A : Params) (sk : Ky → Secret)
/-- x = (s1 + r, s2 - e) for a try that passed -/
noncomputable def secretOf (x : Try ρ ε del ok A fun i => slots (sk i)) (j : Fin 10 ⊕ Fin 6) : N.R :=
  ofCf N (sk x.1.1 j + j.elim (rInt x.1.2.1) fun k => -eInt x.2.choose k)
theorem odd (e : ℤ) : -22425 ≤ 75 * (2 * e + 1) ^ 2 - 299 * e ^ 2 ∧ 70 * (2 * e + 1) ^ 2 - 281 * e ^ 2 ≤ 19670 :=
  ⟨by nlinarith [sq_nonneg (e + 150)], by nlinarith [sq_nonneg (e - 140)]⟩
theorem secret_range (hs : ∀ i, ∑ p : (Fin 10 ⊕ Fin 6) × Fin 256, sk i p.1 p.2 ^ 2 ≤ 128 ^ 2) (x) :
    √59694655 - 128 ≤ nv N (secretOf N A sk x) ∧ nv N (secretOf N A sk x) ≤ √66370634 + 128 := by
  obtain ⟨⟨a, b⟩, -⟩ := x.2.choose_spec
  let s := fun j => ofCf N (sk x.1.1 j)
  let o := fun j : Fin 10 ⊕ Fin 6 => ofCf N (j.elim (rInt x.1.2.1) fun k => -eInt x.2.choose k)
  have e : secretOf N A sk x = s + o := funext fun j => by simp [secretOf, s, o, ofCf, add_smul, sum_add_distrib]
  have n : nv N s ≤ 128 := by rw [nv_ofCf]; exact Real.sqrt_le_iff.2 ⟨by norm_num, by exact_mod_cast hs _⟩
  have w : √59694655 ≤ nv N o ∧ nv N o ≤ √66370634 := by
    rw [nv_ofCf, Fintype.sum_prod_type, Fintype.sum_sum_type, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_sq]
    generalize x.2.choose = e at *
    have u := sum_le_sum fun (p : Fin 6 × Fin 256) (_ : p ∈ univ) => (odd (eInt e p.1 p.2)).1
    have l := sum_le_sum fun (p : Fin 6 × Fin 256) (_ : p ∈ univ) => (odd (eInt e p.1 p.2)).2
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, show #(univ : Finset (Fin 6 × Fin 256)) = 1536 by simp, nsmul_eq_mul] at u l
    unfold ok1 at a; unfold ok2 at b
    exact ⟨Real.sqrt_le_sqrt (by exact_mod_cast (by omega)), Real.sqrt_le_sqrt (by exact_mod_cast (by omega))⟩
  have := nv_add N s o; have := nv_sub N (s + o) s; rw [add_sub_cancel_left] at this
  rw [e]; constructor <;> linarith [w.1, w.2]
theorem Φ_line (x) (i y) (j : ℤ) : Φ N A x.1.2.2.1 (y + j • dir (secretOf N A sk x) i) = Φ N A x.1.2.2.1 y := funext fun p => by
  obtain ⟨E, hE⟩ : ∃ E, E = x.2.choose := ⟨_, rfl⟩
  have e := congrFun x.2.choose_spec.2 p
  rw [← hE] at e
  simp only [mv, slots, ρ, ε, Pi.add_apply] at e
  have o : nt N p.2 1 = 1 := by
    rw [show (1 : N.R) = ofCf N (Pi.single 0 1) by simp [ofCf, Pi.single_apply], nt_ofCf]; simp [slotOf, Pi.single_apply]
  have d0 : nt N p.2 (dir (secretOf N A sk x) i).1 = ω p.2 ^ i.val := (nt_X N p.2 i 1).trans (by rw [o, mul_one])
  have d : ∀ k, nt N p.2 ((dir (secretOf N A sk x) i).2 k) = ω p.2 ^ i.val * slotOf (sk x.1.1 k + k.elim (rInt x.1.2.1) fun k => -eInt E k) p.2 :=
    fun k => hE ▸ (nt_X N p.2 i _).trans (congrArg _ (nt_ofCf N ..))
  simp only [Φ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, map_add, map_zsmul, d0, d]
  simp only [slotOf_add, Sum.elim_inl, Sum.elim_inr, show ∀ a s, slotOf (-a) s = -slotOf a s from fun a s => by simp [slotOf], zsmul_eq_mul, mul_add,
    sum_add_distrib, mul_left_comm (A.1 p _), ← mul_sum]
  simp only [mul_add, sum_add_distrib] at e
  linear_combination (j * ω p.2 ^ i.val) * e
/-- Theorem 5 without links. At most 2 ^ 30 keys of norm at most 128, of any joint law (coins k) free of (A, b0); H is any function of the request, t1 and Φ(y);
    the final test is any one within 33 / 2 ^ 173 of w / W0; the viewer sees nq shifted keys and the z of n trials. -/
theorem unlink_tables {Kc Rq : Type} [Fintype Ky] [Fintype Kc] [Nonempty Kc] (hK : Fintype.card Ky ≤ 2 ^ 30) (sk : Kc → Ky → Secret)
    (hs : ∀ k i, ∑ p : (Fin 10 ⊕ Fin 6) × Fin 256, sk k i p.1 p.2 ^ 2 ≤ 128 ^ 2) :
    ∃ Δ : Params → Kc → ℝ, (∀ A k, 0 ≤ Δ A k) ∧ Pr (fun A => 0.992 / 2 ^ 140 < avg (Δ A)) ≤ 1 / 2 ^ 128 ∧
      ∀ A k (H : Rq → Cl → (Fin 6 × Fin 256 → Fq) → Fin 256 → Bool)
        (acc : _ → Rq → Y N → Y N → ℝ≥0∞ → ℝ≥0∞) (acc1 : ∀ x m y z w, acc x m y z w ≤ w ∧ (w ≤ 1 → w ≤ acc x m y z w + 33 / 2 ^ 173)) cap (V : Vw Ky (Option (Cl × ℕ)) Rq (Y N)) (nq n : ℕ), V.Le nq n →
        let G := world ρ ε del ok A (fun i => slots (sk k i)) (P := fun _ => pub N)
          (fun x m => wit N (secretOf N A (sk k) x) (secret_range N A _ (hs k) x).1 (secret_range N A _ (hs k) x).2 (acc x m) (acc1 x m))
          (fun t1 m y => H m t1 (Φ N A t1 y)) cap V
        G false ≤ G true + (nq * (2 * .ofReal (Δ A k)) + n * .ofReal (17 / 16 / 2 ^ 168)) := by
  have p : 0.0945 ≤ Pr fun t : Rr × Ee => ok t.1 t.2 := p_ok
  obtain ⟨Δ, z, a, b⟩ := unlink (Rq := Rq) (Y := Y N) (I := Fin 256) ρ ε del ok inj fam in_fam cc (fun S _ => cov_le S) (fun k i => slots (sk k i))
    (f := 1 / 2 ^ 128) (X := 2 ^ 30 * (36100 / (q : ℝ) ^ 20)) rfl (lt_of_lt_of_le (by norm_num) p) (by positivity) (by positivity)
    (mul_le_mul (by exact_mod_cast hK) X_le (sum_nonneg fun S _ => mul_nonneg (avg_nonneg fun _ => ind_nonneg _) (cov_le S).1) (by positivity))
  refine ⟨Δ, z, (Pr_mono fun A h => lt_of_le_of_lt ?_ h).trans a, fun A k H acc acc1 cap V nq n l =>
    b A k _ _ _ cap V nq n _ (fun _ => pub_d N) (fun x m i _ y j => congrArg (H m _) (Φ_line N A (sk k) x i y j)) l⟩
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) p)]
  exact (Real.sqrt_le_iff.2 ⟨by positivity, by norm_num [q]⟩).trans (mul_le_mul_of_nonneg_left p (by positivity))
end EitherOrderSigning.ManyMessageSet.Slots
#print axioms EitherOrderSigning.ManyMessageSet.Slots.X_le
#print axioms EitherOrderSigning.ManyMessageSet.Slots.unlink_tables
