import OneRound.SharingAlgebra

/-! The answers of honest servers on one label can take any values, unless they test the password. -/

open scoped BigOperators Classical
open Finset Polynomial

namespace OneRound.Sharing

variable {X : Type} {Y : X → Type} {Server F : Type} [Fintype Server] [Field F] {π : Params Y Server F}
  {M : Finset Server} {star : Sets Server π.f₀}

variable (M star) in
/-- The values `g` under hidden keys and `base` under the others. -/
noncomputable def table (base : Name π → F) (g : Subtype (Hidden M star) → F) (n : Name π) : F :=
  if h : Hidden M star n then g ⟨n, h⟩ else base n

theorem val_add (S : Finset Server) (tab δ : Name π → F) (k : Server) (s p x : F) :
    val π S (tab + δ) k s p x = val π S tab k s p x + val π S δ k 0 p x := by
  simp only [val, Pi.add_apply, mul_add, sum_add_distrib]
  ring

/-- A corrupt server holds no hidden key. -/
theorem val_table_corrupt (hM : M ⊆ star.1) {k : Server} (hk : k ∈ M) (S : Finset Server) (base g) (s p x : F) :
    val π S (table M star base g) k s p x = val π S base k s p x :=
  val_congr π (fun n hn => dite_eq_right fun h => by
    rcases n with A | e
    · exact hn (by rw [show A = star from h]; exact hM hk)
    · exact h.2 k hn.1 hk) ..

theorem exists_shift (nonzero : ∀ k, π.point k ≠ 0) {S J : Finset Server} (hJ : J ⊆ S \ M) (hS : (S \ M).Nonempty)
    (p x : Server → F) (h : S \ M ⊆ J → ∑ k ∈ S \ M, β π S k * φ π star.1 k * (p k - x k) ≠ 0) (d : Server → F) :
    ∃ ρ : Subtype (Hidden M star) → F, ∀ base g (s : Server → F), ∀ k ∈ J,
      val π S (table M star base (g + ρ)) k (s k) (p k) (x k) = val π S (table M star base g) k (s k) (p k) (x k) + d k := by
  let c (k) := β π S k * φ π star.1 k * (p k - x k)
  obtain ⟨k₀, h₀, u, hu⟩ : ∃ k₀ ∈ S \ M, ∃ u, k₀ ∈ J → u * ∑ k ∈ S \ M, c k = ∑ k ∈ S \ M, d k := by
    by_cases all : S \ M ⊆ J
    · exact hS.imp fun k hk => ⟨hk, _, fun _ => div_mul_cancel₀ _ (h all)⟩
    · obtain ⟨k, hk, hk'⟩ := not_subset.1 all
      exact ⟨k, hk, 0, fun h => (hk' h).elim⟩
  let z (i) := d i - u * c i
  let δ : Name π → F
    | .inl A => if A = star then u else 0
    | .inr e => ∑ i ∈ (S \ M).erase k₀, if e = s(i, k₀) then sign π i k₀ * z i else 0
  have off (n) (hn : ¬ Hidden M star n) : δ n = 0 := by
    rcases n with A | e
    · exact ite_eq_right hn
    · refine sum_eq_zero fun i hi => ite_eq_right ?_
      rintro rfl
      refine hn ⟨by simpa using (mem_erase.1 hi).1, fun k hk => ?_⟩
      rcases Sym2.mem_iff.1 hk with rfl | rfl
      exacts [(mem_sdiff.1 (mem_erase.1 hi).2).2, (mem_sdiff.1 h₀).2]
  refine ⟨fun n => δ n.1, fun base g s k hk => ?_⟩
  have : table M star base (g + fun n => δ n.1) = table M star base g + δ := by
    funext n
    by_cases hn : Hidden M star n
    · simp [table, hn]
    · simp [table, hn, off n hn]
  rw [this, val_add]
  congr 1
  have first : ∑ A : Sets Server π.f₀ with k ∉ A.1, φ π A.1 k * δ (.inl A) = φ π star.1 k * u := by
    simp only [δ, mul_ite, mul_zero, sum_ite_eq', mem_filter, mem_univ, true_and]
    split_ifs with h
    · simp [φ_mem π nonzero h]
    · rfl
  rw [val, first]
  have hk' := hJ hk
  by_cases e : k = k₀
  · subst e
    have second : ∑ i ∈ S.erase k, sign π k i * δ (.inr s(i, k)) = - ∑ i ∈ (S \ M).erase k, z i := by
      rw [← sum_neg_distrib, ← sum_subset (s₁ := (S \ M).erase k) (erase_subset_erase _ sdiff_subset)]
      · refine sum_congr rfl fun i hi => ?_
        have hik := (mem_erase.1 hi).1
        simp only [δ, Sym2.congr_left, sum_ite_eq, hi, ite_true]
        rw [sign_swap π hik]
        linear_combination (- z i) * sign_sq π k i
      · intro i _ hi
        simp only [δ, Sym2.congr_left, sum_ite_eq, hi, ite_false, mul_zero]
    have hc := add_sum_erase _ c hk'
    have hd := add_sum_erase _ d hk'
    have := hu hk
    simp only [second, z, sum_sub_distrib, ← mul_sum]
    simp only [c] at *
    linear_combination this + u * hc - hd
  · have second : ∑ i ∈ S.erase k, sign π k i * δ (.inr s(i, k)) = z k := by
      rw [sum_eq_single k₀]
      · have : ∀ i, (s(k₀, k) = s(i, k₀)) = (k = i) := fun i => by rw [Sym2.eq_swap, Sym2.congr_left]
        simp only [δ, this, sum_ite_eq, mem_erase, e, hk', ne_eq, not_false_eq_true, and_self, ite_true]
        linear_combination z k * sign_sq π k k₀
      · intro i _ hi
        refine mul_eq_zero_of_right _ (sum_eq_zero fun j _ => ite_eq_right fun h => ?_)
        have : k₀ ∈ s(i, k) := by rw [h]; simp
        rcases Sym2.mem_iff.1 this with h | h
        exacts [hi h.symm, e h.symm]
      · exact fun h => (h (mem_erase.2 ⟨Ne.symm e, (mem_sdiff.1 h₀).1⟩)).elim
    simp only [second, z, c]
    ring

omit [Fintype Server] in
/-- The weights of the honest servers recover the password from their shares. -/
theorem sum_weights (high : 2 * π.f₀ < π.T) (nonzero : ∀ k, π.point k ≠ 0) (hM : M ⊆ star.1) (S : Sets Server π.T)
    (cp : Poly F π.f₀) (pw : F) : ∑ k ∈ S.1 \ M, β π S.1 k * φ π star.1 k * share π cp pw k = pw := by
  have deg : (phi π star.1 * through cp pw).natDegree < #S.1 := by
    have := phi_degree π star.1
    have := through_degree cp pw
    have := natDegree_mul_le (p := phi π star.1) (q := through cp pw)
    have := S.2
    have := star.2
    omega
  have := sum_β π deg
  simp only [eval_mul, phi_point, through_point, phi_zero, through_zero, one_mul] at this
  conv_rhs => rw [← this]
  simp only [mul_assoc]
  exact sum_subset sdiff_subset fun k hk hk' => by
    rw [φ_mem π nonzero (hM (by simpa [hk] using hk')), zero_mul, mul_zero]

omit [Fintype Server] in
/-- An injection that makes `L` take the values `a` on `J`, where `L` can be shifted at will. -/
theorem exists_program {W : Type} [AddCommGroup W] (J : Finset Server) (L : W → Server → F) :
    ∃ e : W × (Server → F) → W × (Server → F), Function.Injective e ∧
      ((∀ d : Server → F, ∃ ρ, ∀ w, ∀ k ∈ J, L (w + ρ) k = L w k + d k) → ∀ w a, ∀ k ∈ J, L (e (w, a)).1 k = a k) := by
  by_cases h : ∀ d : Server → F, ∃ ρ, ∀ w, ∀ k ∈ J, L (w + ρ) k = L w k + d k
  swap
  · exact ⟨id, Function.injective_id, fun h' => (h h').elim⟩
  choose ρ hρ using h
  refine ⟨fun (w, a) => (w + ρ fun k => if k ∈ J then a k - L w k else 0, fun k => if k ∈ J then L w k else a k),
    fun (w, a) (w', a') eq => ?_, fun _ w a k hk => by simp [hρ _ _ k hk, hk]⟩
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
  have L₁ (k) (hk : k ∈ J) : L w k = L w' k := by simpa [hk] using congrFun e₂ k
  have a₁ : a = a' := funext fun k => by
    by_cases hk : k ∈ J
    · simpa [hρ _ _ k hk, hk] using congrArg (L · k) e₁
    · simpa [hk] using congrFun e₂ k
  subst a₁
  rw [show (fun k => if k ∈ J then a k - L w k else 0) = fun k => if k ∈ J then a k - L w' k else 0 from
    funext fun k => by split_ifs with hk; exacts [by rw [L₁ k hk], rfl]] at e₁
  rw [add_right_cancel e₁]

end OneRound.Sharing
