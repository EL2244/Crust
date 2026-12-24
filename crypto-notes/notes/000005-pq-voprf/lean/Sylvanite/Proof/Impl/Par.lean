import Sylvanite.Gen.Par
/-! The serial `each` and `first`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Par
variable {S T A J : Type}

/-- `P` describes each result and `I` the accumulator after each step. -/
theorem each_spec (inst : par.Job J S T A) (job : J) (n : Usize) (acc : A) (P : ℕ → T → Prop) (I : ℕ → A → Prop)
    (hs : inst.scratch job ⦃ _ => True ⦄)
    (hr : ∀ s (i : Usize), i.val < n.val → inst.run job s i ⦃ o => P i.val o.1 ⦄)
    (hp : ∀ a (i : Usize) x, i.val < n.val → I i.val a → P i.val x → inst.put job a i x ⦃ I (i.val + 1) ⦄)
    (h0 : I 0 acc) : par.each inst job n acc ⦃ I n.val ⦄ := by
  unfold par.each
  step with hs as ⟨s⟩
  unfold par.each_loop
  apply loop.spec_decr_nat (fun (p : A × S × Usize) => n.val - p.2.2.val) (fun p => p.2.2.val ≤ n.val ∧ I p.2.2.val p.1)
  · rintro ⟨a, s, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold par.each_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      obtain ⟨⟨x, s1⟩, e, hx⟩ := WP.spec_imp_exists (hr s i hi)
      obtain ⟨a1, e', ha⟩ := WP.spec_imp_exists (hp a i x hi h2 hx)
      simp only [e, e', bind_tc_ok, uncurry]
      step as ⟨j, hj⟩
      exact ⟨by omega, hj ▸ ha, by omega⟩
    · have hi : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      exact hi ▸ h2
  · exact ⟨by simp, h0⟩

/-- `Miss i`: job `i` finds nothing. `Hit i x`: it finds `x`. -/
theorem first_spec (inst : par.Search J T) (job : J) (n : Usize) (Miss : ℕ → Prop) (Hit : ℕ → T → Prop)
    (hf : ∀ i : Usize, i.val < n.val → inst.find job i ⦃ o => o.elim (Miss i.val) (Hit i.val) ⦄) :
    par.first inst job n ⦃ r => r.elim (∀ i < n.val, Miss i) fun x => ∃ i < n.val, Hit i x ∧ ∀ j < i, Miss j ⦄ := by
  unfold par.first par.first_loop
  apply loop.spec_decr_nat (fun (p : Option T × Usize) => n.val - p.2.val) (fun p => p.2.val ≤ n.val ∧
    p.1.elim (∀ i < p.2.val, Miss i) fun x => p.2 = n ∧ ∃ i < n.val, Hit i x ∧ ∀ j < i, Miss j)
  · rintro ⟨r, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold par.first_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      obtain rfl : r = none := by
        cases r with
        | none => rfl
        | some _ => have := h2.1; subst this; omega
      obtain ⟨o, e, ho⟩ := WP.spec_imp_exists (hf i hi)
      rw [e]; simp only [bind_tc_ok]
      cases o with
      | none =>
        step as ⟨j, hj⟩
        exact ⟨by omega, fun k hk => if e : k = i.val then e ▸ ho else h2 k (by omega), by omega⟩
      | some x =>
        simp only [WP.spec_ok]
        exact ⟨⟨le_rfl, trivial, i.val, hi, ho, h2⟩, by omega⟩
    · have hi : i.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      cases r with
      | none => exact hi ▸ h2
      | some _ => exact h2.2
  · exact ⟨by simp, by simp⟩

end Sylvanite.Impl.Par
