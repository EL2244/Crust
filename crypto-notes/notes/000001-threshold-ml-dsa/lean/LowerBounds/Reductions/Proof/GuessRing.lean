import LowerBounds.Reductions.Proof.GuessPlane
import Common.Tools.Ring
import Common.Tools.Product
import Common.Tools.ChallengeLaw
/-! # Few points on a hyperplane over `ℚ[X]/(X^256 + 1)` -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Common.Negacyclic Classical Finset Function Polynomial
open scoped ENNReal
variable {m n Q : ℕ} {α β : Type}
set_option maxRecDepth 20000

/-- `X^256 + 1` is the cyclotomic polynomial of order 512, so the quotient is a field. -/
instance : Fact (Irreducible (X ^ 256 + C (1 : ℚ) : ℚ[X])) := ⟨by
  have h := cyclotomic.irreducible_rat (n := 2 ^ (8 + 1)) (by norm_num)
  rwa [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, sum_range_succ, sum_range_one, pow_zero, pow_one, add_comm,
    show (2 : ℕ) ^ 8 = 256 from rfl, ← C_1] at h⟩

/-- An integer ring element in the field. -/
def emb (c : Fin 256 → ℤ) : Rg ℚ := ev fun k => (c k : ℚ)

theorem emb_injective : Injective emb := fun _ _ h => funext fun k => by exact_mod_cast congrFun (ev_injective h) k

theorem ev_combine (o : Offer m) (r : Vec n ℚ) (R : Fin m → Vec n ℚ) (k : Vec n ℚ) (l : Fin n) :
    ev (elt (combine o r R k) l) = ev (elt r l) + ∑ j, emb (o.u j) * ev (elt (R j) l) + emb o.c * ev (elt k l) := by
  have : elt (combine o r R k) l = elt r l + (fun e => ∑ j, elt (scale (o.u j) (R j)) l e) + elt (scale o.c k) l := by
    funext e; simp [elt, combine]
  simp only [this, ev_add, ev_sum, ev_scale, emb]

theorem eq_zero_of_ev {a : Vec 1 ℚ} (h : ev (elt a 0) = 0) : a = 0 :=
  ext_ev fun j => by rw [Subsingleton.elim j 0, h]; exact ev_zero.symm

theorem crowded_field {ν : ℕ} {u : Fin Q → Fin m → Fin 256 → ℤ} {c : Fin Q → Fin 256 → ℤ}
    (h : Crowded ν fun i => (⟨u i, c i⟩ : Offer m)) : ∃ a ≠ 0, ν < #{i | OnPlane a (fun j => emb (u i j)) (emb (c i))} := by
  obtain ⟨a, ha, hn⟩ := h
  refine ⟨(ev (elt a.1 0), fun j => ev (elt (a.2.1 j) 0), ev (elt a.2.2 0)), fun h0 => ha ?_, hn.trans_le (card_le_card ?_)⟩
  · exact Prod.ext (eq_zero_of_ev (congrArg (·.1) h0)) (Prod.ext
      (funext fun j => eq_zero_of_ev (congrFun (congrArg (·.2.1) h0) j)) (eq_zero_of_ev (congrArg (·.2.2) h0)))
  · intro i hi
    have := ev_combine ⟨u i, c i⟩ a.1 a.2.1 a.2.2 0
    rw [(mem_filter.1 hi).2] at this
    exact mem_filter.2 ⟨mem_univ _, this.symm.trans ev_zero⟩

theorem each_map_law (p : PMF α) (f : α → β) : (each n fun _ => p.map f) = (each n fun _ => p).map fun y k => f (y k) := by
  rw [← Subgaussian.pi_eq_each, ← Subgaussian.pi_eq_each, Subgaussian.pi_map (fun _ => p) fun _ => f]

theorem share_of_map {f : α → β} (hf : Injective f) {c : Fin Q → α} {k k' : ℕ} (hk : k ≤ k' + 1)
    (h : Share (k' + 1) fun i => f (c i)) : Share k c := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨i0, hi0⟩ := card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) hx)
  exact ⟨c i0, hk.trans (hx.trans (card_le_card fun i hi =>
    mem_filter.2 ⟨mem_univ _, hf ((mem_filter.1 hi).2.trans (mem_filter.1 hi0).2.symm)⟩))⟩

theorem binary_le (x : Rg ℚ) : binary.map emb x ≤ 1 / 2 ^ 256 := by
  have hc : (Fintype.card (Fin 256 → Fin 2) : ℝ≥0∞) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mean_ind_eq, binary, mean_map, mean_map', ← hc, ← Nat.cast_one]
  refine mean_unif_set {b : Fin 256 → Fin 2 | emb (fun k => (b k).val) = x} 1 (Set.encard_le_one_iff.2 fun b b' hb hb' => ?_)
  funext k
  have := congrFun (emb_injective (hb.trans hb'.symm)) k
  exact Fin.ext (by exact_mod_cast this)

/-! ## Numbers -/

theorem pw {a b c : ℕ} (h : a + c ≤ b) : (2 : ℝ≥0∞) ^ a * (1 / 2 ^ b) ≤ 1 / 2 ^ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h2 : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k ≠ 0 := fun k => pow_ne_zero _ two_ne_zero
  have h3 : ∀ k : ℕ, (2 : ℝ≥0∞) ^ k ≠ ⊤ := fun k => ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [mul_one_div, ENNReal.div_le_iff (h2 _) (h3 _), one_div, add_right_comm, pow_add, mul_comm (2 ^ (a + d)), ← mul_assoc,
    ENNReal.inv_mul_cancel (h2 _) (h3 _), one_mul]
  exact pow_le_pow_right₀ one_le_two (Nat.le_add_right _ _)

theorem halves (c : ℕ) : (1 : ℝ≥0∞) / 2 ^ (c + 1) + 1 / 2 ^ (c + 1) = 1 / 2 ^ c := by
  rw [← two_mul, pow_succ', one_div, one_div, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

theorem inv_pow_pow (b k : ℕ) : ((1 : ℝ≥0∞) / 2 ^ b) ^ k = 1 / 2 ^ (b * k) := by
  rw [one_div, one_div, ← ENNReal.inv_pow, ← pow_mul]

theorem choose_le {Q : ℕ} (hQ : Q ≤ 2 ^ 199) (k : ℕ) : Q.choose k ≤ 2 ^ (199 * k) :=
  (Nat.choose_le_pow Q k).trans ((Nat.pow_le_pow_left hQ k).trans (by rw [← pow_mul]))

theorem choose16_le {Q : ℕ} (hQ : Q ≤ 2 ^ 199) : Q.choose 16 ≤ 2 ^ (3140 : ℕ) := by
  refine Nat.le_of_mul_le_mul_left (c := 2 ^ 44) ?_ (by norm_num)
  calc 2 ^ 44 * Q.choose 16 ≤ Nat.factorial 16 * Q.choose 16 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ Q ^ 16 := Nat.descFactorial_eq_factorial_mul_choose Q 16 ▸ Nat.descFactorial_le_pow Q 16
    _ ≤ (2 ^ 199) ^ 16 := Nat.pow_le_pow_left hQ 16
    _ = _ := by rw [← pow_mul, ← pow_add]

theorem share16 (hQ : Q ≤ 2 ^ 199) : chance (hashed Q (unif Seed) ballLaw) (Share 16) ≤ 1 / 2 ^ 201 := by
  refine (fewShare Seed _ Q 15 _ _ (1 / 2 ^ 384) _ (fun s => by rw [unif_apply, card_Seed, one_div]) ballLaw_le).trans ?_
  have h1 : (1 : ℝ≥0∞) / 2 ^ 225 + 1 / 2 ^ 400 + (15 : ℕ) * (1 / 2 ^ 384) ≤ 1 / 2 ^ 224 := by
    have a : (1 : ℝ≥0∞) / 2 ^ 400 ≤ 1 / 2 ^ 384 := by simpa using pw (a := 0) (b := 400) (c := 384) (by norm_num)
    have b : (1 : ℝ≥0∞) / 2 ^ 384 + (15 : ℕ) * (1 / 2 ^ 384) = 2 ^ 4 * (1 / 2 ^ 384) := by
      generalize (1 : ℝ≥0∞) / 2 ^ 384 = x; norm_num; ring
    rw [add_assoc, ← halves 224]
    exact add_le_add le_rfl ((add_le_add a le_rfl).trans (b.le.trans (pw (by norm_num))))
  calc _ ≤ (2 : ℝ≥0∞) ^ (3140 : ℕ) * (1 / 2 ^ 224) ^ 15 := by gcongr; exact_mod_cast choose16_le hQ
    _ ≤ _ := by rw [inv_pow_pow]; exact pw (by norm_num)

theorem plane_term (hQ : Q ≤ 2 ^ 199) : (Q.choose (5 * m + 10 + 1) : ℝ≥0∞) * 2 ^ (5 * m + 10 + 1) *
    (1 / 2 ^ 256) ^ (5 * m + 10 - m) ≤ 1 / 2 ^ 201 :=
  calc _ ≤ (2 : ℝ≥0∞) ^ (199 * (5 * m + 10 + 1)) * 2 ^ (5 * m + 10 + 1) * (1 / 2 ^ 256) ^ (5 * m + 10 - m) := by
        gcongr; exact_mod_cast choose_le hQ _
    _ ≤ _ := by rw [inv_pow_pow, ← pow_add]; exact pw (by omega)

theorem ideal_crowded (hm : 1 ≤ m) (hQ : Q ≤ 2 ^ 199) : chance (ideal m Q) (Crowded (5 * m + 10)) ≤ 1 / 2 ^ 200 := by
  have fixed : ∀ c : Fin Q → Fin 256 → ℤ, ¬ Share 16 c → (mean (each Q fun _ => each m fun _ => binary) fun u =>
      ind (Crowded (5 * m + 10) fun i => (⟨u i, c i⟩ : Offer m))) ≤ 1 / 2 ^ 201 := fun c hc => by
    have h := fewOnPlane (Rg ℚ) m Q (5 * m + 10) (binary.map emb) _ (fun i => emb (c i)) binary_le
      fun h => hc (share_of_map emb_injective (by omega) h)
    rw [chance_eq, each_map_law (n := m) binary emb, each_map_law (n := Q) (each m fun _ => binary), mean_map] at h
    exact ((mean_mono _ fun u _ => ind_mono crowded_field).trans h).trans (plane_term hQ)
  rw [chance_eq, ← halves 200]
  simp only [ideal, mean_bind', mean_pure']
  refine (mean_le_add_bad _ (g' := fun _ => 1 / 2 ^ 201) (fun c => mean_ind_le_one _ _) fun c _ hc => fixed c hc).trans ?_
  rw [mean_const, ← chance_eq]
  exact add_le_add le_rfl (share16 hQ)

theorem fewOnPlane65 : FewOnPlane65 := fun _ _ hm hQ =>
  ideal_crowded hm (hQ.trans (Nat.pow_le_pow_right two_pos (by norm_num)))
end LowerBounds.Reductions.Guess
