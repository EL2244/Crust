import RecursiveVerifier.FoldGadget
import RecursiveVerifier.NarrowFront
import TowerProofs.NlLeafFront
/-! The built fields, points and coins. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds TowerField TowerProofs.Rows
open TowerProofs.BlakeCipher hiding Cl
noncomputable def eK : K ≃ KK := .ofBijective iK ⟨iK_inj, iK_sur⟩
@[irreducible] noncomputable instance : Fintype KK := .ofEquiv _ eK
theorem card_KK : Fintype.card KK = 2 ^ 64 := by rw [← Fintype.card_congr eK, card_K]
local notation "ι" => algebraMap KK FF
theorem io_eq (a) : ι (iK a) = ek a := rfl
noncomputable def ptK : ℕ → KK := om fun i => iK (cbK i)
theorem pt_eq (x) : ι (ptK x) = ptE x := by rw [ptK, ptE, om, om, map_sum]; exact sum_congr rfl fun i _ => by split; exacts [rfl, map_zero _]
theorem ptE_inj {n} (l : n ≤ 2 ^ 32) : Function.Injective fun x : Fin n => ptE x := fun x y e => Fin.ext (om_inj cantor 32 le_rfl _ (by omega) _ (by omega) e)
theorem ind (a b : KK) (h : ι a + yF * ι b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨a, rfl⟩ := iK_sur a; obtain ⟨b, rfl⟩ := iK_sur b
  have := (iF_eq_zero ⟨a, b, 0#64⟩).1 (by rw [← h, iF, iK_zero, map_zero, zero_mul, add_zero, mul_comm]; rfl)
  injection this with x y; rw [x, y]; exact ⟨iK_zero, iK_zero⟩
/-- zeta is outside the field of words; the code tests word 2 -/
def good (ζ : FF) : Prop := ∀ a, ι a ≠ ζ
theorem good_of {w : T} (h : w.c2 ≠ 0#64) : good (iF w) := fun a e => by
  obtain ⟨a, rfl⟩ := iK_sur a; exact h (congrArg T.c2 (iF_inj (e.symm.trans (RowChecker.iF_kT a).symm)))
theorem basis3 {z : FF} (h : good z) : ∃ b : Module.Basis (Fin 3) KK FF, ∀ a, b a = z ^ (a : ℕ) := by
  have := (AdjoinRoot.powerBasis fF_monic.ne_zero).finite
  have r : Module.finrank KK FF = 3 := (AdjoinRoot.powerBasis fF_monic.ne_zero).finrank.trans fF_deg
  have d : (minpoly KK z).natDegree = 3 := ((Nat.dvd_prime Nat.prime_three).1 (r ▸ minpoly.degree_dvd (IsIntegral.of_finite KK z))).resolve_left fun e => have ⟨a, e⟩ := minpoly.natDegree_eq_one_iff.1 e; h a e
  have i := linearIndependent_pow (K := KK) z; rw [d] at i
  exact ⟨basisOfLinearIndependentOfCardEqFinrank i (by simp [r]), fun a => by simp⟩
noncomputable def crd (z : FF) (a : Fin 3) : FF →ₗ[KK] KK := if h : good z then (basis3 h).choose.coord a else 0
theorem crd_sum (z) (h : good z) (y) : ∑ a, ι (crd z a y) * z ^ (a : ℕ) = y := by
  simpa only [crd, dif_pos h, Algebra.smul_def, (basis3 h).choose_spec, Module.Basis.coord_apply] using (basis3 h).choose.sum_repr y
/-- the coordinates are the only ones -/
theorem crd_eq {z} (h : good z) (e : Fin 3 → KK) (a) : crd z a (∑ a, ι (e a) * z ^ (a : ℕ)) = e a := by
  simpa only [crd, dif_pos h, Algebra.smul_def, (basis3 h).choose_spec, Module.Basis.coord_apply] using congrFun ((basis3 h).choose.repr_sum_self e) a
noncomputable def be (b : ℕ) : FF := oF (AdjoinRoot.root fK) ^ b
noncomputable def cd (a : FF) (b : ℕ) : FF := if (e3.symm a 0).getLsbD b then 1 else 0
theorem cd_ek (w b) : cd (ek w) b = if w.getLsbD b then 1 else 0 := by rw [cd, show ek w = e3 ![w, 0#64, 0#64] from (RowChecker.iF_kT _).symm, Equiv.symm_apply_apply]; rfl
theorem ek_sum (w) : ek w = ∑ b ∈ range 64, be b * cd (ek w) b := by
  simp only [cd_ek]; rw [ek, iK, TowerField.io, map_sum]; exact sum_congr rfl fun b _ => by split <;> simp [be]
noncomputable def φ64 : FF →+* FF := iterateFrobenius FF 2 64
theorem φ_io (a : KK) : φ64 (ι a) = ι a := by show ι a ^ 2 ^ 64 = _; rw [← map_pow, K_frob]
theorem φ_fix {a} (h : φ64 a = a) : ∃ w, a = ek w := by
  have n : (X ^ 2 ^ 64 - X : FF[X]) ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by omega) (by omega)
  have r : ∀ a, φ64 a = a → a ∈ (X ^ 2 ^ 64 - X : FF[X]).roots.toFinset := fun a h => Multiset.mem_toFinset.2 ((mem_roots n).2 (by rw [IsRoot, eval_sub, eval_pow, eval_X]; exact sub_eq_zero.2 h))
  have e := eq_of_subset_of_card_le (s := univ.image ek) (image_subset_iff.2 fun w _ => r _ (φ_io _))
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by rw [card_image_of_injective _ ek_inj, card_univ, card_K, FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (by omega) (by omega)])))
  exact (mem_image.1 (e ▸ r a h)).imp fun _ x => x.2.symm
theorem φ_sum (a) (h : φ64 a = a) : a = ∑ b ∈ range 64, be b * cd a b := by obtain ⟨w, rfl⟩ := φ_fix h; exact ek_sum w
theorem be_inj : Function.Injective fun T : Finset (Fin 64) => ∑ i ∈ T, be i := by
  have : ∀ T : Finset (Fin 64), ∑ i ∈ T, be i = ek (eb.symm fun i => decide (i ∈ T)) := fun T => by
    have b : ∀ i : Fin 64, (eb.symm fun i => decide (i ∈ T)).getLsbD i = decide (i ∈ T) := congrFun (eb.apply_symm_apply _)
    rw [ek_sum, sum_range]; simp only [cd_ek, b, decide_eq_true_eq, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
  intro S T e; simp only [this] at e
  ext i; simpa using congrFun (eb.symm.injective (ek_inj e)) i
noncomputable def r6 : List FF := (List.range 6).map fun b => be (2 ^ b) * (1 + be (2 ^ b))⁻¹
theorem be_ne {i} (l : i < 64) (p : 0 < i) : be i ≠ 0 ∧ 1 + be i ≠ 0 :=
  ⟨fun e => by simpa using be_inj (a₁ := {⟨i, l⟩}) (a₂ := ∅) (by simpa using e), fun e => by
    have := be_inj (a₁ := {⟨i, l⟩}) (a₂ := {0}) (by simpa [be] using (CharTwo.add_eq_zero.1 e).symm)
    rw [singleton_inj, Fin.ext_iff] at this; exact p.ne' this⟩
theorem r6_ok : r6.length = 6 ∧ (∀ i < 8, eqT (r6.drop 3) i ≠ 0) ∧ ∀ e : ℕ → FF, (∀ j, Bit (e j)) → mle r6 e = 0 → ∀ j < 64, e j = 0 := by
  have n : ∀ b ∈ List.range 6, be (2 ^ b) ≠ 0 ∧ 1 + be (2 ^ b) ≠ 0 := fun b m => be_ne (Nat.pow_lt_pow_right one_lt_two (List.mem_range.1 m)) (by positivity)
  have o : ∀ b ∈ List.range 6, be (2 ^ b) * (1 + be (2 ^ b))⁻¹ + 1 = (1 + be (2 ^ b))⁻¹ := fun b m => by have := (n b m).2; field_simp; linear_combination be (2 ^ b) * f2
  have ne : ∀ x ∈ r6, x ≠ 0 ∧ x ≠ 1 := List.forall_mem_map.2 fun b m => ⟨mul_ne_zero (n b m).1 (inv_ne_zero (n b m).2), fun e => inv_ne_zero (n b m).2 (by rw [← o b m, e, CharTwo.add_self_eq_zero])⟩
  refine ⟨rfl, eqT_ne (r6.drop 3) fun x m => ne x (List.mem_of_mem_drop m), fun e b z j l => ?_⟩
  have q := eq_mon (u := (List.range 6).map fun b => be (2 ^ b)) (x := r6) (by rw [r6, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]; exact fun b m => by rw [o b m])
  have t : ∀ i < 64, ten (mon ((List.range 6).map fun b => be (2 ^ b))) i = be i := fun i l => by
    rw [ten_mon, show be i = _ ^ ∑ b ∈ range 6, if i.testBit b then 2 ^ b else 0 from congrArg _ ((by decide +kernel : ∀ i < 64, i = ∑ b ∈ range 6, if i.testBit b then 2 ^ b else 0) i l), ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun b m => by have : b < 6 := mem_range.1 m; split <;> simp [be, this]
  have c : (r6.map (· + 1)).prod ≠ 0 := left_ne_zero_of_mul (q 0 (by positivity) ▸ eqT_ne _ ne 0 (by positivity))
  rw [mle_eq, ip, sum_congr rfl fun i m => by rw [q i (mem_range.1 m), t i (mem_range.1 m), mul_assoc], ← mul_sum, mul_eq_zero, or_iff_right c, show 2 ^ r6.length = 64 from rfl, sum_range] at z
  have := be_inj (a₁ := {i | e i = 1}) (a₂ := ∅) (by
    beta_reduce; rw [sum_empty, ← z, sum_filter]; exact sum_congr rfl fun i _ => by rcases b i with h | h <;> simp [h])
  exact (b j).resolve_right fun h => notMem_empty (⟨j, l⟩ : Fin 64) (this ▸ mem_filter.2 ⟨mem_univ _, h⟩)
/-! coins: the state (words 0-3), then whole output blocks -/
def cw (c : Cl) (i : ℕ) : K := wd c (if i < 4 then i else i + 4)
noncomputable def el (c : Cl) (i : ℕ) : FF := iF ⟨cw c i, cw c (i + 1), cw c (i + 2)⟩
noncomputable def ch (c : Cl) : Option FF := some (el c 0)
noncomputable def c2 (c : Cl) : Option (FF × FF) := some (el c 0, el c 4)
noncomputable def seed (ρ : ℕ) (c : Cl) : Option (Fin ρ → KK × KK) := some fun j => (iK (cw c (2 * j)), iK (cw c (2 * j + 1)))
def bt (c : Cl) (p : ℕ) : Bool := (cw c (p / 64)).getLsbD (p % 64)
noncomputable def qc (g t d : ℕ) (c : Cl) : Option ((Fin t → Fin (2 ^ d)) × FF) := if ∀ p < g, bt c p = false then
  some (fun j => ⟨Nat.ofBits fun i : Fin d => bt c (g + j * d + i), Nat.ofBits_lt_two_pow _⟩, el c ((g + t * d + 63) / 64)) else none
/-- position j 2^d + offset -/
def ps (t d : ℕ) (w : Fin t → Fin (2 ^ d)) (j : Fin t) : Fin (t * 2 ^ d) := finProdFinEquiv (j, w j)
variable [Fintype Cl] {ε δ : ℝ}
theorem unif {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ → ℕ) (i : Function.Injective f) (l : ∀ i, f i < 2040) (p : (κ → K) → Prop) : pr (fun c : Cl => p fun i => cw c (f i)) = pr p :=
  (pr_equiv ((Equiv.piCongrRight fun _ : Fin 257 => e8).trans (Equiv.curry _ _ _).symm) _).trans (pr_comp (g := fun x : κ => (Fin.ofNat 257 ((if f x < 4 then f x else f x + 4) / 8), Fin.ofNat 8 (if f x < 4 then f x else f x + 4))) (fun a b z => i (by
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at z; have := l a; have := l b; split_ifs at z <;> omega)) p)
theorem tot {C κ : Type} [Fintype C] [Fintype κ] [DecidableEq κ] (f : κ → ℕ) (e : (κ → K) ≃ C) (i : Function.Injective f) (l : ∀ i, f i < 2040) (d : δ ≤ ε) : Draw ε δ fun c : Cl => some (e fun i => cw c (f i)) :=
  fun p hp => (pr_mono fun _ ⟨_, a, b⟩ => Option.some.inj a ▸ b).trans (((unif f i l fun w => p (e w)).trans (pr_equiv e p)).le.trans (hp.trans d))
theorem ch_le (d : δ ≤ ε) : Draw ε δ ch := tot (fun i : Fin 3 => i.1) e3 Fin.val_injective (fun _ => by omega) d
theorem c2_le (d : δ ≤ ε) : Draw ε δ c2 := tot (Sum.elim (fun i : Fin 3 => i.1) fun i : Fin 3 => 4 + i) ((Equiv.sumArrowEquivProdArrow _ _ _).trans (e3.prodCongr e3))
  (by rintro (i | i) (j | j) <;> simp [Fin.ext_iff] <;> omega) (by rintro (i | i) <;> simp <;> omega) d
theorem seed_le {ρ} (l : ρ ≤ 1000) (d : δ ≤ ε) : Draw ε δ (seed ρ) := tot (fun x : Fin ρ × Fin 2 => 2 * x.1.1 + x.2.1) ((Equiv.curry _ _ _).trans (.piCongrRight fun _ => (finTwoArrowEquiv K).trans (eK.prodCongr eK)))
  (fun a b e => Prod.ext (Fin.ext (by dsimp only at e; omega)) (Fin.ext (by dsimp only at e; omega))) (fun _ => by omega) d
theorem qc_le {g t d} (l : g + t * d ≤ 64000) (h : δ ≤ 2 ^ g * ε) : Draw ε δ (qc g t d) := fun p hp => by
  generalize hN : (g + t * d + 63) / 64 = N
  let E : (Fin t × Fin d → Bool) → Fin t → Fin (2 ^ d) := fun x j => ⟨Nat.ofBits fun i => x (j, i), Nat.ofBits_lt_two_pow _⟩
  have bi : Function.Bijective E := ⟨fun x y z => funext fun ⟨j, i⟩ => by simpa [E] using congrArg (fun v => (v j).1.testBit i) z,
    fun v => ⟨fun x => (v x.1).1.testBit x.2, funext fun j => Fin.ext ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (v j).2))⟩⟩
  let o : Fin g ⊕ Fin t × Fin d → ℕ := Sum.elim (·.1) fun x => g + x.1 * d + x.2
  have lt : ∀ x, o x < g + t * d := by
    rintro (i | ⟨j, i⟩); exact i.2.trans_le (Nat.le_add_right _ _)
    have := Nat.mul_le_mul_right d j.2; rw [Nat.succ_mul] at this; show g + j * d + i < _; omega
  have oi : Function.Injective o := by
    rintro (i | ⟨j, i⟩) (i' | ⟨j', i'⟩) e <;> simp only [o, Sum.elim_inl, Sum.elim_inr] at e
    · rw [Fin.ext e]
    · omega
    · omega
    · exact congrArg _ (finProdFinEquiv.injective (Fin.ext (by simp only [finProdFinEquiv_apply_val, mul_comm d]; omega)))
  let R : (Fin N → K) × FF → Prop := fun z => (fun b : Fin g ⊕ Fin t × Fin d → Bool => (fun i => b (.inl i)) = (fun _ => false) ∧ p (E fun x => b (.inr x), z.2)) fun x => (z.1 ⟨o x / 64, by have := lt x; omega⟩).getLsbD (Fin.ofNat 64 (o x))
  have a := (unif (Sum.elim (fun i : Fin N => i.1) fun i : Fin 3 => N + i) (by rintro (i | i) (j | j) <;> simp [Fin.ext_iff] <;> omega) (by rintro (i | i) <;> simp <;> omega) _).trans
    (pr_equiv ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr e3)) R)
  have b : pr R = 1 / 2 ^ g * pr p := by
    rw [pr_swap, pr_avg, pr_swap p, pr_avg, ← mul_div_assoc, mul_sum]; congr 1; refine sum_congr rfl fun γ _ => ?_
    refine (pr_bits (f := fun x => ((⟨o x / 64, by have := lt x; omega⟩ : Fin N), Fin.ofNat 64 (o x))) (fun x y e => oi (by simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e; omega))
      fun b => (fun i => b (.inl i)) = (fun _ => false) ∧ p (E fun x => b (.inr x), γ)).trans
      ((pr_equiv ((Equiv.sumArrowEquivProdArrow _ _ _).trans ((Equiv.refl _).prodCongr (.ofBijective E bi))) fun z => z.1 = (fun _ => false) ∧ p (z.2, γ)).trans ((pr_and (fun b : Fin g → Bool => b = fun _ => false) fun q => p (q, γ)).trans ?_))
    congr 1; unfold pr; simp [filter_eq']
  refine (pr_mono fun c ⟨x, u, v⟩ => ?_).trans ((a.trans b).le.trans ((mul_le_mul_of_nonneg_left (hp.trans h) (by positivity)).trans (le_of_eq (by field_simp))))
  unfold qc at u; split_ifs at u with z; cases u; rw [hN] at v; exact ⟨funext fun i => z i i.2, v⟩
theorem q_ok {g t d a} (l : g + t * d ≤ 64000) (t0 : 0 < t) (a1 : 1 < a) (x : ((a - 1) ^ t * 2 ^ 192 + t * (t * 2 ^ d) ^ t) * 2 ^ 132 ≤ 2 ^ g * ((t * 2 ^ d) ^ t * 2 ^ 192)) : QOk (qc g t d) (ps t d) (1 / 2 ^ 132) a := by
  have y : 0 < t * 2 ^ d := Nat.mul_pos t0 (by positivity)
  refine ⟨((a - 1 : ℕ) / (t * 2 ^ d : ℕ)) ^ t, by positivity, fun I hI => ?_, qc_le l ?_⟩
  · have := q_strata a1 (fun _ : Unit => t) (fun _ => 2 ^ d) (fun _ => rfl) y (fun _ => finProdFinEquiv) (fun _ => finProdFinEquiv.injective) I hI
    rw [Fintype.sum_unique, ← pr_equiv (Equiv.funUnique Unit _).symm] at this
    exact (pr_mono fun w z _ j => z j).trans this
  · rw [card_FF, div_pow, div_add_div _ _ (by positivity) (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (t : ℝ)]; exact_mod_cast x
theorem ch_ok {a : ℝ} (h : a * 2 ^ 132 ≤ 2 ^ 192) : Draw (1 / 2 ^ 132) (a / Fintype.card FF) ch := ch_le (by rw [card_FF, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast h)
end RecursiveVerifier
