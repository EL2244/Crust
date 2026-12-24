import Ml87.Glaze.Centred.Game.Statement.Argument
-- A copy of `Glaze.Centred.Game.Proof.Argument.Laws` at the constants of ML-DSA-87.
/-! # Each term of a law has degree two at most and reads one column -/
noncomputable section
namespace Glaze.Game.Argument
open Finset MvPolynomial JointTest

/-- Forms whose terms have degree two at most and read one column each. -/
def columnwise : Submodule Score Form where
  carrier := {g | ∀ m ∈ g.support, ∑ c ∈ m.support, m c ≤ 2 ∧ ∀ c ∈ m.support, ∀ c' ∈ m.support, c.2 = c'.2}
  zero_mem' := by simp
  add_mem' ha hb m hm := (mem_union.1 (support_add hm)).elim (ha m) (hb m)
  smul_mem' _ _ h m hm := h m (support_smul hm)
/-- Linear forms in the column of place `t`. -/
def inColumn (t : ℕ) : Submodule Score Form := Submodule.span Score {g | ∃ c : Spot, c.2.val = t % 16 ∧ g = X c}
/-- Constant forms. -/
abbrev constants : Subalgebra Score Form := ⊥

theorem monomial_columnwise {m : Spot →₀ ℕ} (a : Score) (h : ∑ c ∈ m.support, m c ≤ 2) (h' : ∀ c ∈ m.support, ∀ c' ∈ m.support, c.2 = c'.2) :
    monomial m a ∈ columnwise := fun m' hm => by
  obtain rfl := mem_singleton.1 (support_monomial_subset hm); exact ⟨h, h'⟩
theorem const_mul_mem {W : Submodule Score Form} {a g : Form} (ha : a ∈ constants) (hg : g ∈ W) : a * g ∈ W := by
  obtain ⟨x, rfl⟩ := Algebra.mem_bot.1 ha
  rw [← Algebra.smul_def]; exact W.smul_mem x hg
theorem const_columnwise {a : Form} (ha : a ∈ constants) : a ∈ columnwise := by
  rw [← mul_one a]; exact const_mul_mem ha (monomial_columnwise (m := 0) 1 (by simp) (by simp))
theorem entry_columnwise (n : ℕ) : entry n ∈ columnwise :=
  monomial_columnwise 1 (by simp [Finsupp.support_single_ne_zero]) (by simp [Finsupp.support_single_ne_zero])
theorem entry_inColumn {n t : ℕ} (h : n % 16 = t % 16) : entry n ∈ inColumn t := Submodule.subset_span ⟨spot n, h, rfl⟩
theorem mul_columnwise {t : ℕ} {a b : Form} (ha : a ∈ inColumn t) (hb : b ∈ inColumn t) : a * b ∈ columnwise := by
  have h := Submodule.mul_mem_mul ha hb
  rw [inColumn, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨c, hc, rfl⟩, _, ⟨c', hc', rfl⟩, rfl⟩
  have e : c'.2 = c.2 := Fin.ext (hc'.trans hc.symm)
  have s (d) (hd : d ∈ (Finsupp.single c 1 + Finsupp.single c' 1 : Spot →₀ ℕ).support) : d.2 = c.2 := by
    obtain h | h := mem_union.1 (Finsupp.support_add hd) <;> rw [mem_singleton.1 (Finsupp.support_single_subset h)]
    exact e
  simp only [X, monomial_mul]
  refine monomial_columnwise _ ?_ fun d hd d' hd' => (s d hd).trans (s d' hd').symm
  show Finsupp.degree (Finsupp.single c 1 + Finsupp.single c' 1 : Spot →₀ ℕ) ≤ 2
  simp
theorem digits_columnwise (n m : ℕ) : digits n m ∈ columnwise :=
  sum_mem fun _ _ => const_mul_mem (pow_mem (ofNat_mem _ _) _) (entry_columnwise _)

theorem form_columnwise (ρ : Row) (s : Shown) (l : Law) : l.form ρ s ∈ columnwise := by
  obtain ⟨_, _, c, O, δ, δ', lam, o, ℓ, _⟩ := s
  have E := entry_columnwise
  have D := digits_columnwise
  have nat (n : ℕ) : (n : Form) ∈ columnwise := const_columnwise (natCast_mem _ n)
  have int (n : ℤ) : (n : Form) ∈ columnwise := const_columnwise (intCast_mem _ n)
  have K (x : Score) : (C x : Form) ∈ constants := constants.algebraMap_mem x
  have a (t : ℕ) : (∑ k ∈ range 4, 9 ^ k * entry (272 * k + t) : Form) ∈ columnwise :=
    sum_mem fun _ _ => const_mul_mem (pow_mem (ofNat_mem _ _) _) (E _)
  have a' (t : ℕ) : (∑ k ∈ range 4, 9 ^ k * entry (272 * k + t) : Form) ∈ inColumn t :=
    sum_mem fun _ _ => const_mul_mem (pow_mem (ofNat_mem _ _) _) (entry_inColumn (by omega))
  have sq {t} {g : Form} (h : g ∈ inColumn t) : g ^ 2 ∈ columnwise := pow_two g ▸ mul_columnwise h h
  have bound (e : ℕ → ℤ) (n) : (∑ t ∈ range 31, e t * entry (n + t) + ∑ u ∈ range 32, e (31 + u) * entry (1760 + u) : Form) ∈ columnwise :=
    add_mem (sum_mem fun _ _ => const_mul_mem (intCast_mem _ _) (E _)) (sum_mem fun _ _ => const_mul_mem (intCast_mem _ _) (E _))
  have room : ((ρ.b : Form) ^ 2 - ∑ t ∈ range 257, entry (1792 + t) ^ 2) ∈ columnwise :=
    sub_mem (const_columnwise (pow_mem (by first | exact natCast_mem _ _ | exact intCast_mem _ _) _))
      (sum_mem fun _ _ => sq (entry_inColumn rfl))
  rcases l with t | _ | b | b | _ | (_ | _) | t | _ | (_ | _) | t | _ | _ | _ | j
  · exact sub_mem (E _) (by split_ifs <;> exact D _ _)
  · exact sub_mem (add_mem (add_mem (sum_mem fun t _ => sq (a' t)) (D _ _)) (nat _)) (const_columnwise (pow_mem (ofNat_mem _ _) _))
  · exact sub_mem (sum_mem fun _ _ => E _) (const_columnwise (one_mem _))
  · exact sub_mem (sum_mem fun _ _ => const_mul_mem (natCast_mem _ _) (E _)) (E _)
  · exact sub_mem (sum_mem fun _ _ => E _) (E _)
  · exact sub_mem (sub_mem (sub_mem (E _) (bound _ _)) (D _ _)) (nat _)
  · exact sub_mem (sub_mem (sub_mem (bound _ _) (E _)) (D _ _)) (nat _)
  · refine sub_mem (E _) (sum_mem fun e _ => ?_)
    rw [mul_comm]
    refine const_mul_mem (intCast_mem _ _) ?_
    have κ (t : Fin 256) : (if t.val < 128 then entry (1104 + t) else if t.val = 128 then 0 else -entry (1104 + (256 - t))) ∈ columnwise := by
      split_ifs
      exacts [E _, zero_mem _, neg_mem (E _)]
    split_ifs
    exacts [κ _, neg_mem (κ _)]
  · exact sub_mem (sub_mem (E _) (D _ _)) (nat _)
  · exact sub_mem (sub_mem room (D _ _)) (nat _)
  · exact sub_mem (sub_mem (sub_mem (const_mul_mem (ofNat_mem _ _) (E _)) room) (D _ _)) (nat _)
  · exact sub_mem (E _) (sum_mem fun _ _ => const_mul_mem (intCast_mem _ _) (a _))
  · exact sub_mem (sub_mem (sum_mem fun t _ => mul_columnwise (t := t) (entry_inColumn (by omega)) (entry_inColumn (by omega)))
      (const_mul_mem (pow_mem (ofNat_mem _ _) _) (E _))) (D _ _)
  · exact sub_mem (E _) (D _ _)
  · exact sub_mem (sub_mem (add_mem (add_mem (sub_mem (const_columnwise (K _)) (E _)) (by first | exact nat _ | exact int _))
      (mul_columnwise (t := 1) (const_mul_mem (by first | exact natCast_mem _ _ | exact intCast_mem _ _) (entry_inColumn rfl))
        (entry_inColumn rfl))) (D _ _)) (const_mul_mem (ofNat_mem _ _) (E _))
  · exact sub_mem (add_mem (E _) (const_mul_mem (K _) (E _))) (const_columnwise (K _))
theorem laws_columnwise (γ : Mix) (ρ : Row) (s : Shown) : γ.laws ρ s ∈ columnwise :=
  sum_mem fun l _ => columnwise.smul_mem _ (form_columnwise ρ s l)

end Glaze.Game.Argument
