import Seed.Proof.Keys.Law
/-! # rho lies within 2^-261 of uniform -/
noncomputable section
namespace Seed.Keys
open Classical Finset

/-- The count of numbers below M with the rest r mod N. -/
def fib (N M r : ℕ) : ℕ := M / N + if r < M % N then 1 else 0

theorem div_lt_fib {N M x : ℕ} (hx : x < M) : x / N < fib N M (x % N) := by
  have h1 := Nat.div_add_mod x N
  have h2 := Nat.div_add_mod M N
  have h3 : x / N ≤ M / N := Nat.div_le_div_right hx.le
  unfold fib
  split_ifs with h
  · omega
  · refine lt_of_le_of_ne h3 fun e => ?_
    rw [add_zero] at e
    rw [e] at h1
    omega

theorem fit_lt {N M r c : ℕ} (hr : r < N) (hc : c < fib N M r) : r + N * c < M := by
  have h2 := Nat.div_add_mod M N
  unfold fib at hc
  split_ifs at hc with h
  · have := Nat.mul_le_mul_left N (show c ≤ M / N by omega)
    omega
  · have := Nat.mul_le_mul_left N (show c + 1 ≤ M / N by omega)
    rw [mul_add] at this
    omega

/-- A uniform number below M against a uniform rest with a uniform number that has it. -/
theorem near {N M L : ℕ} (hN : 0 < N) (hB : N ≤ M) (hL : L = M / N * (M / N + 1)) (D : Finset (Fin M))
    (g : Fin N × Fin L → Fin M) (hg : ∀ z, (g z).val = z.1 + N * (z.2 % fib N M z.1)) :
    (#D : ℝ) / M - #{z | g z ∈ D} / (N * L) ≤ (M % N : ℕ) * (N - (M % N : ℕ)) / (M * N) := by
  have hB0 : 0 < M / N := Nat.div_pos hB hN
  have hf0 : ∀ r, 0 < fib N M r := fun r => Nat.add_pos_left hB0 _
  have hdv : ∀ r, fib N M r ∣ L := fun r => by
    unfold fib
    split_ifs
    · exact hL ▸ Dvd.intro_left _ rfl
    · exact hL ▸ Dvd.intro _ (by rw [add_zero])
  have hcount : ∀ x : Fin M, (L : ℝ) / fib N M (x % N) ≤ #{z | g z = x} := fun x => by
    obtain ⟨t, ht⟩ := hdv (x % N)
    have hc := div_lt_fib (N := N) x.isLt
    rw [show (L : ℝ) / fib N M (x % N) = t by
      rw [ht, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (hf0 _).ne')], Nat.cast_le]
    have hlt : ∀ u : Fin t, x / N + fib N M (x % N) * u < L := fun u => by
      have := Nat.mul_le_mul_left (fib N M (x % N)) (show u.val + 1 ≤ t from u.isLt)
      rw [mul_add] at this
      omega
    rw [← Fintype.card_fin t, ← card_univ]
    refine card_le_card_of_injOn (fun u => (⟨x % N, Nat.mod_lt _ hN⟩, ⟨_, hlt u⟩)) (fun u _ => ?_) fun u _ u' _ h => ?_
    · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, Fin.ext ?_⟩)
      rw [hg]
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      exact Nat.mod_add_div _ _
    · have := congrArg (·.2.val) h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left (hf0 _) (Nat.add_left_cancel this))
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (hN.trans_le hB)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (hL ▸ Nat.mul_pos hB0 (Nat.succ_pos _))
  have hMe : (M : ℝ) = N * (M / N : ℕ) + (M % N : ℕ) := by exact_mod_cast (Nat.div_add_mod M N).symm
  have hR : ((M % N : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.mod_lt _ hN).le
  have hB' : (0 : ℝ) < (M / N : ℕ) := Nat.cast_pos.2 hB0
  let c : ℝ := 1 / M - 1 / (N * ((M / N : ℕ) + 1))
  have hc0 : 0 ≤ c := sub_nonneg.2 (one_div_le_one_div_of_le hM (by linarith))
  have h1 : (#D : ℝ) / M - #{z | g z ∈ D} / (N * L) ≤ ∑ x : Fin M, if x.val % N < M % N then c else 0 := by
    rw [card_eq_sum_card_fiberwise (f := g) (t := D) (s := {z | g z ∈ D}) fun z hz => (mem_filter.1 hz).2,
      card_eq_sum_ones D, Nat.cast_sum, Nat.cast_sum, sum_div, sum_div, ← sum_sub_distrib]
    refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ D) fun x _ _ => by
      split_ifs <;> simp [hc0])
    have h2 : 1 / ((N : ℝ) * fib N M (x % N)) ≤ #{z ∈ ({z | g z ∈ D} : Finset _) | g z = x} / (N * L) := by
      rw [filter_filter, filter_congr (q := fun z => g z = x) fun z _ => ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩]
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hcount x) (by positivity))
      field_simp
    refine (sub_le_sub_left h2 _).trans ?_
    unfold fib
    split_ifs
    · simp [c]
    · rw [Nat.cast_one, add_zero, sub_nonpos]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [(M % N).cast_nonneg (α := ℝ)])
  refine h1.trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h3 : #{x : Fin M | x.val % N < M % N} ≤ M % N * (M / N + 1) := by
    refine le_trans ?_ (show #(range (M % N) ×ˢ range (M / N + 1)) ≤ _ by rw [card_product, card_range, card_range])
    refine card_le_card_of_injOn (fun x => (x.val % N, x.val / N)) (fun x hx => ?_) fun x _ y _ h => Fin.ext ?_
    · exact mem_coe.2 (mem_product.2 ⟨mem_range.2 (mem_filter.1 hx).2,
        mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right x.isLt.le))⟩)
    · rw [← Nat.mod_add_div x.val N, ← Nat.mod_add_div y.val N, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h3) hc0).trans (le_of_eq ?_)
  simp only [c, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  generalize ((M % N : ℕ) : ℝ) = R at *
  generalize ((M / N : ℕ) : ℝ) = B at *
  field_simp
  rw [hMe]
  ring

/-- ω as a number below p^44. -/
def num : (Fin 44 → Zp) ≃ Fin (3329 ^ 44) := finFunctionFinEquiv (m := 3329) (n := 44)
theorem num_val (ω : Fin 44 → Zp) : (num ω).val = ∑ i, (ω i).val * 3329 ^ (i : ℕ) := finFunctionFinEquiv_apply _
theorem num_fit (r : Rho) (k : Pick) : (num (fit r k)).val = r.val + 2 ^ 256 * (k.val % fib (2 ^ 256) (3329 ^ 44) r) := by
  have hlt := fit_lt r.isLt (Nat.mod_lt k.val (show 0 < fib (2 ^ 256) (3329 ^ 44) r from
    Nat.add_pos_left (by decide +kernel) _))
  have : fit r k = num.symm ⟨_, hlt⟩ := funext fun i => ZMod.val_injective _ (by
    rw [fit, ZMod.val_natCast]
    exact (finFunctionFinEquiv_symm_apply_val (m := 3329) (n := 44) ⟨_, hlt⟩ i).symm)
  rw [this, Equiv.apply_symm_apply]
theorem rho_fit (r : Rho) (k : Pick) : rho (fit r k) = r := Fin.ext (by
  rw [rho, Fin.val_ofNat, ← num_val, num_fit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt])

theorem share_not {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) : share (fun z => ¬ E z) = 1 - share E := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset Ω)) E
  have h0 : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [share_eq, share_eq, eq_sub_iff_add_eq, ← add_div, ← Nat.cast_add, add_comm, h, card_univ, div_self h0]

theorem near_share {Ω : Type} [Fintype Ω] {N M L k : ℕ} (hN : 0 < N) (hB : N ≤ M) (hL : L = M / N * (M / N + 1))
    (hk : M % N * (N - M % N) * 2 ^ k ≤ 1 * (M * N)) (e : Ω ≃ Fin M) (g : Fin N → Fin L → Ω)
    (hg : ∀ r u, (e (g r u)).val = r + N * (u % fib N M r)) (D : Ω → Prop) :
    share D - share (fun z : Fin N × Fin L => D (g z.1 z.2)) ≤ 1 / 2 ^ k := by
  have h := near hN hB hL {x | D (e.symm x)} (fun z => e (g z.1 z.2)) fun z => hg z.1 z.2
  rw [(share_equiv e.symm D).symm, share_eq, share_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul]
  simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at h
  refine h.trans ?_
  have h3 := (Nat.cast_le (α := ℝ)).2 hk
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.mod_lt _ hN).le, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h3
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (hN.trans_le hB)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact h3

theorem fit_near (D : (Fin 44 → Zp) → Prop) : share D - share (fun z : Rho × Pick => D (fit z.1 z.2)) ≤ 1 / 2 ^ 261 :=
  near_share (N := 2 ^ 256) (M := 3329 ^ 44) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) num fit num_fit D

theorem fit_close (D : (Fin 44 → Zp) → Prop) :
    |share D - share fun z : Rho × Pick => D (fit z.1 z.2)| ≤ 1 / 2 ^ 261 := by
  have h := fit_near fun ω => ¬ D ω
  rw [share_not, share_not] at h
  exact abs_le.2 ⟨by linarith, fit_near D⟩

theorem rhoClose : RhoClose := by
  refine ⟨fun D => ?_, rho_fit, fit_close⟩
  have h := fit_close fun ω => D (rho ω)
  simp only [rho_fit] at h
  rwa [share_fst] at h
end Seed.Keys
