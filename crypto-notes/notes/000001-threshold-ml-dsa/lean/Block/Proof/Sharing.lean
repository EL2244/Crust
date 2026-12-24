import Block.Statement.Prep
/-! # Ranks, Lagrange weights and sharings -/
noncomputable section
namespace Block
open Common Common.Threshold Moulin MoulinUnaided Finset Classical Polynomial
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]

theorem rank_le (ps : Finset ℕ) (j : ℕ) : rank ps j ≤ #ps := card_filter_le ..
theorem rank_pos {ps : Finset ℕ} {j : ℕ} (h : j ∈ ps) : 0 < rank ps j := card_pos.2 ⟨j, mem_filter.2 ⟨h, le_rfl⟩⟩
theorem rank_lt {ps : Finset ℕ} {i j : ℕ} (h : j ∈ ps) (l : i < j) : rank ps i < rank ps j :=
  card_lt_card ⟨fun _ hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans l.le⟩,
    fun s => absurd (mem_filter.1 (s (mem_filter.2 ⟨h, le_rfl⟩))).2 (not_le.2 l)⟩
theorem rank_injOn (ps : Finset ℕ) : Set.InjOn (rank ps) ps := fun i hi j hj e => by
  rcases lt_trichotomy i j with l | l | l
  · exact absurd e (rank_lt hj l).ne
  · exact l
  · exact absurd e (rank_lt hi l).ne'
/-- Distinct parties of a set of at most 128 have distinct places among the pads and dithers. -/
theorem place_injOn {S : Finset ℕ} (h : #S ≤ 128) : Set.InjOn (fun i => Fin.ofNat 129 (rank S i)) S := fun i hi j hj e => by
  refine rank_injOn S hi hj ?_
  have a := rank_le S i; have b := rank_le S j
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat] at this
  omega

/-- The numbers up to 128 stay distinct in the field. -/
def Apart (K : Type) [Field K] : Prop := ∀ a ≤ 128, ∀ b ≤ 128, ((a : ℕ) : K) = (b : ℕ) → a = b
theorem apart_zmod (p : ℕ) [Fact p.Prime] (h : 128 < p) : Apart (ZMod p) := fun a ha b hb e => by
  have := (ZMod.natCast_eq_natCast_iff' a b p).1 e
  rwa [Nat.mod_eq_of_lt (ha.trans_lt h), Nat.mod_eq_of_lt (hb.trans_lt h)] at this
theorem apart_Fp : Apart Fp := apart_zmod P (by norm_num)
theorem apart_Fq : Apart Fq := apart_zmod q (by norm_num [q])

variable {K : Type} [Field K]
theorem Apart.injOn (hK : Apart K) {ps : Finset ℕ} (h : #ps ≤ 128) : Set.InjOn (fun i => (rank ps i : K)) ps :=
  fun _ hi _ hj e => rank_injOn ps hi hj (hK _ ((rank_le ..).trans h) _ ((rank_le ..).trans h) e)
theorem Apart.ne_zero (hK : Apart K) {ps : Finset ℕ} (h : #ps ≤ 128) {i : ℕ} (hi : i ∈ ps) : (rank ps i : K) ≠ 0 := fun e =>
  (rank_pos hi).ne' (hK _ ((rank_le ..).trans h) 0 (by norm_num) (e.trans Nat.cast_zero.symm))
/-- Interpolation at 0. -/
theorem sum_lagrange (hK : Apart K) {ps S : Finset ℕ} (h : #ps ≤ 128) (hS : S ⊆ ps) (f : K[X]) (hf : f.degree < #S) :
    ∑ j ∈ S, lagrange K ps S j * f.eval (rank ps j : K) = f.eval 0 := by
  have inj := (hK.injOn h).mono hS
  conv_rhs => rw [Lagrange.eq_interpolate inj hf, Lagrange.interpolate_apply, eval_finsetSum]
  refine sum_congr rfl fun j hj => ?_
  rw [eval_mul, eval_C, mul_comm, Lagrange.basis, eval_prod, lagrange]
  refine congrArg _ (prod_congr rfl fun i hi => ?_)
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, zero_sub, mul_neg, ← neg_mul, ← inv_neg, neg_sub,
    div_eq_inv_mul]

variable {c : Committee τ} {bad : ℕ → Prop}
theorem vanish_bad (hK : Apart K) (h : #c.parties ≤ 128) {j : ℕ} (hj : j ∈ c.parties) (b : bad j) : vanish K c bad j = 0 :=
  prod_eq_zero (mem_filter.2 ⟨hj, b⟩) (by rw [div_self (hK.ne_zero h hj), sub_self])
/-- The weights of the honest parties of `S` recover the value at 0. -/
theorem sum_lagrange_vanish (hK : Apart K) (h : #c.parties ≤ 128) (few : #(c.parties.filter bad) < c.T) {S : Finset ℕ}
    (hS : S ⊆ c.parties) (hT : c.T ≤ #S) :
    ∑ j ∈ S.filter (¬ bad ·), lagrange K c.parties S j * vanish K c bad j = 1 := by
  let f : K[X] := ∏ i ∈ c.parties.filter bad, (1 - C (rank c.parties i : K)⁻¹ * X)
  have ev (x : K) : f.eval x = ∏ i ∈ c.parties.filter bad, (1 - x / rank c.parties i) := by
    simp only [f, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, div_eq_inv_mul]
  have deg : f.degree < #S := by
    refine (degree_prod_le _ _).trans_lt ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_lt ?_)
    · exact (degree_sub_le _ _).trans (max_le (degree_one_le.trans zero_le_one) (degree_C_mul_X_le _))
    · rw [nsmul_eq_mul, mul_one]; exact_mod_cast few.trans_le hT
  have := sum_lagrange hK h hS f deg
  simp only [ev, zero_div, sub_zero, prod_const_one] at this
  rw [← this, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  split_ifs with b
  · exact ((congrArg _ (vanish_bad hK h (hS hj) b)).trans (mul_zero _)).symm
  · rfl
theorem sharing_add {V : Type} [AddCommGroup V] [Module K V] (k k' : V) (ψ : Fin 127 → V) (j : ℕ) :
    sharing K c bad (k + k') ψ j = sharing K c bad k ψ j + vanish K c bad j • k' := by
  rw [sharing, sharing, add_right_comm, smul_add]
theorem sharing_eq {V : Type} [AddCommGroup V] [Module K V] (k : V) (ψ : Fin 127 → V) (j : ℕ) :
    sharing K c bad k ψ j = sharing K c bad 0 ψ j + vanish K c bad j • k := by rw [← sharing_add, zero_add]
/-- The same sum on a vector. -/
theorem sum_lagrange_vanish_smul {V : Type} [AddCommGroup V] [Module K V] (hK : Apart K) (h : #c.parties ≤ 128)
    (few : #(c.parties.filter bad) < c.T) {S : Finset ℕ} (hS : S ⊆ c.parties) (hT : c.T ≤ #S) (k : V) :
    ∑ j ∈ S.filter (¬ bad ·), lagrange K c.parties S j • vanish K c bad j • k = k := by
  simp only [smul_smul]; rw [← sum_smul, sum_lagrange_vanish hK h few hS hT, one_smul]

/-- A set of `T` parties of the committee has an honest one. -/
theorem exists_honest (few : #(c.parties.filter bad) < c.T) {S : Finset ℕ} (hS : S ⊆ c.parties) (hT : c.T ≤ #S) :
    ∃ j ∈ S, ¬ bad j := by
  by_contra n
  push Not at n
  exact absurd (card_le_card fun j hj => mem_filter.2 ⟨hS hj, n j hj⟩) (not_le.2 (few.trans_le hT))
theorem Task.lead_mem {t : Task} (h : ∃ j ∈ t.S, ¬ bad j) : t.lead bad ∈ t.S ∧ ¬ bad (t.lead bad) :=
  Nat.sInf_mem (s := {j | j ∈ t.S ∧ ¬ bad j}) h
end Block
