import Ml87.Glaze.Groups.Statement.Argument
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Laws` for keys on small groups.
/-! # Each term of a law has degree two at most and reads one column -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Finset MvPolynomial JointTest
variable {κ : Kind}

/-- Forms whose terms have degree two at most and read one column each. -/
def columnwise (κ : Kind) : Submodule Score (Form κ) where
  carrier := {g | ∀ m ∈ g.support, ∑ c ∈ m.support, m c ≤ 2 ∧ ∀ c ∈ m.support, ∀ c' ∈ m.support, c.2 = c'.2}
  zero_mem' := by simp
  add_mem' ha hb m hm := (mem_union.1 (support_add hm)).elim (ha m) (hb m)
  smul_mem' _ _ h m hm := h m (support_smul hm)
/-- Constant forms. -/
abbrev constants (κ : Kind) : Subalgebra Score (Form κ) := ⊥

theorem monomial_columnwise {m : Spot κ →₀ ℕ} (a : Score) (h : ∑ c ∈ m.support, m c ≤ 2) (h' : ∀ c ∈ m.support, ∀ c' ∈ m.support, c.2 = c'.2) :
    monomial m a ∈ columnwise κ := fun m' hm => by
  obtain rfl := mem_singleton.1 (support_monomial_subset hm); exact ⟨h, h'⟩
theorem const_mul_mem {a g : Form κ} (ha : a ∈ constants κ) (hg : g ∈ columnwise κ) : a * g ∈ columnwise κ := by
  obtain ⟨x, rfl⟩ := Algebra.mem_bot.1 ha
  rw [← Algebra.smul_def]; exact (columnwise κ).smul_mem x hg
theorem const_columnwise {a : Form κ} (ha : a ∈ constants κ) : a ∈ columnwise κ := by
  rw [← mul_one a]; exact const_mul_mem ha (monomial_columnwise (m := 0) 1 (by simp) (by simp))
theorem entry_columnwise (n : ℕ) : entry n ∈ columnwise κ :=
  monomial_columnwise 1 (by simp [Finsupp.support_single_ne_zero]) (by simp [Finsupp.support_single_ne_zero])
theorem mul_columnwise {n n' : ℕ} (h : n' % 17 = n % 17) : entry n * entry n' ∈ columnwise κ := by
  have e : (spot n' : Spot κ).2 = (spot n : Spot κ).2 := Fin.ext h
  have s (d) (hd : d ∈ (Finsupp.single (spot n) 1 + Finsupp.single (spot n') 1 : Spot κ →₀ ℕ).support) : d.2 = (spot n : Spot κ).2 := by
    obtain h | h := mem_union.1 (Finsupp.support_add hd) <;> rw [mem_singleton.1 (Finsupp.support_single_subset h)]
    exact e
  simp only [entry, X, monomial_mul]
  refine monomial_columnwise _ ?_ fun d hd d' hd' => (s d hd).trans (s d' hd').symm
  show Finsupp.degree (Finsupp.single (spot n) 1 + Finsupp.single (spot n') 1 : Spot κ →₀ ℕ) ≤ 2
  simp
theorem sq_columnwise (n : ℕ) : entry n ^ 2 ∈ columnwise κ := pow_two (entry n : Form κ) ▸ mul_columnwise rfl
theorem ranged_columnwise {bit : ℕ → Form κ} (h : ∀ i, bit i ∈ columnwise κ) (first n : ℕ) (R : ℤ) : ranged bit first n R ∈ columnwise κ :=
  sum_mem fun _ _ => const_mul_mem (intCast_mem _ _) (h _)
theorem C_columnwise (x : Score) : (C x : Form κ) ∈ columnwise κ := const_columnwise ((constants κ).algebraMap_mem x)

theorem form_columnwise (L : Line) (t : Spoken) (l : Law) : l.form L t ∈ columnwise .block := by
  have E := entry_columnwise (κ := .block)
  have sq := sq_columnwise (κ := .block)
  have S {g} (x : Score) (h : g ∈ columnwise .block) : x • g ∈ columnwise .block := (columnwise .block).smul_mem x h
  have nat {g} (n : ℕ) (h : g ∈ columnwise .block) : (n : Form .block) * g ∈ columnwise .block := const_mul_mem (natCast_mem _ n) h
  have int {g} (n : ℤ) (h : g ∈ columnwise .block) : (n : Form .block) * g ∈ columnwise .block := const_mul_mem (intCast_mem _ n) h
  have N (n : ℕ) : (n : Form .block) ∈ columnwise _ := const_columnwise (natCast_mem _ n)
  have Z (n : ℤ) : (n : Form .block) ∈ columnwise _ := const_columnwise (intCast_mem _ n)
  have β (i : ℕ) : ((t.bits (Fin.ofNat _ i)).toNat : Form .block) + (1 - 2 * ((t.bits (Fin.ofNat _ i)).toNat : Form .block)) * entry (603 + i) ∈ columnwise .block :=
    add_mem (N _) (const_mul_mem (sub_mem (one_mem _) (mul_mem (ofNat_mem _ _) (natCast_mem _ _))) (E _))
  have R := ranged_columnwise β
  have f (i : Fin 257) : ∑ l, (t.shown.O i l : Form .block) * entry (272 + l) ∈ columnwise .block := sum_mem fun _ _ => int _ (E _)
  rcases l with i | _ | _ | _ | _ | _ | (_ | _) | _ | _ | j | _ | _ | _ | _ | j | j | j
  · exact sub_mem (sq _) (E _)
  · exact sub_mem (add_mem (sum_mem fun _ _ => sq _) (R _ _ _)) (const_columnwise (pow_mem (ofNat_mem _ _) _))
  · exact sub_mem (sum_mem fun _ _ => β _) (const_columnwise (one_mem _))
  · exact sub_mem (E _) (sum_mem fun _ _ => β _)
  · exact sub_mem (add_mem (sum_mem fun _ _ => nat _ (β _)) (nat _ (E _))) (E _)
  · exact sub_mem (sum_mem fun _ _ => nat _ (β _)) (mul_columnwise rfl)
  · exact sub_mem (sub_mem (E _) (sum_mem fun _ _ => int _ (β _))) (R _ _ _)
  · exact sub_mem (sub_mem (sum_mem fun _ _ => int _ (β _)) (E _)) (R _ _ _)
  · exact sub_mem (add_mem (add_mem (sum_mem fun _ _ => S _ (sq _)) (sq _)) (R _ _ _))
      (const_columnwise (pow_mem (by first | exact natCast_mem _ _ | exact intCast_mem _ _) _))
  · exact sub_mem (sub_mem (const_mul_mem (ofNat_mem _ _) (E _)) (R _ _ _)) (R _ _ _)
  · exact sub_mem (E _) (S _ (add_mem (S _ (sum_mem fun _ _ => S _ (f _))) (S _ (sum_mem fun _ _ => S _ (f _)))))
  · exact sub_mem (E _) (f _)
  · exact add_mem (sub_mem (sub_mem (add_mem (sum_mem fun _ _ => mul_columnwise (by omega)) (mul_columnwise rfl))
      (const_mul_mem (pow_mem (ofNat_mem _ _) _) (E _))) (R _ _ _)) (const_columnwise (pow_mem (ofNat_mem _ _) _))
  · exact add_mem (sub_mem (E _) (R _ _ _)) (by first | exact N _ | exact Z _)
  · refine add_mem (sub_mem (add_mem (add_mem (sub_mem (sub_mem (C_columnwise _) (E _)) (by first | exact N _ | exact Z _)) ?_)
      (by first | exact nat _ (sq _) | exact int _ (sq _))) (R _ _ _)) (by first | exact N _ | exact Z _)
    rw [mul_assoc]
    first | exact nat _ (mul_columnwise rfl) | exact int _ (mul_columnwise rfl)
  · exact sub_mem (add_mem (E _) (sum_mem fun _ _ => S _ (E _))) (C_columnwise _)
  · exact sub_mem (add_mem (E _) (sum_mem fun _ _ => S _ (E _))) (C_columnwise _)
  · exact sub_mem (add_mem (E _) (sum_mem fun _ _ => int _ (E _))) (Z _)
theorem keyForm_columnwise (s : KeyClaim) : ∀ l, keyForm s l ∈ columnwise .key
  | .inl _ => sub_mem (sq_columnwise _) (entry_columnwise _)
  | .inr _ => sub_mem (add_mem (entry_columnwise _) (sum_mem fun _ _ => sum_mem fun _ _ => (columnwise _).smul_mem _
      (sub_mem (ranged_columnwise entry_columnwise _ _ _) (const_columnwise (intCast_mem _ _))))) (C_columnwise _)
theorem mixed_columnwise (Γ : Setting) (s : κ.Says) (γ : Mix κ) : mixed Γ s γ ∈ columnwise κ :=
  sum_mem fun l _ => (columnwise κ).smul_mem _ (by cases κ; exacts [form_columnwise _ s l, keyForm_columnwise s l])

end Glaze.Game.Joined.Argument
