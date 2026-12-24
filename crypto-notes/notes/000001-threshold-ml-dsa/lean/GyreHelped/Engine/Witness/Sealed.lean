import GyreHelped.Engine.Witness.TakeEcho
import GyreHelped.Engine.Statement.Game
/-! # Control: a sealed list needs every honest helper's entry

`ρ` and `t` open as sealed lists at degree `h`. A helper accepts one only on its own entry, the fit of every column at degree
`h` through all `M` points (`Opens`), and the entry of every other honest helper on the same view.

* **The control** (`sealed_loose`). Without the other honest entries, the coordinator shifts the honest polynomial `P` by
  `X - j`'s point, which keeps helper `j`'s own point and the degree (for `h ≥ 1`), and moves the point of every other helper.
  Helper `j` then takes a false `ρ`, and its point of `t`, computed with the matrix of the false `ρ`, shows `(A - A')s₁`
  at its point; with the `h` corrupt helpers' points this gives `s₁`.
* **The twin** (`sealed_unique`). With the entries, the accepted polynomial passes through every honest helper's point, and there
  are more than `h` of them, so it is the honest polynomial. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common Polynomial

variable {p : Setup}

theorem helperPt_injective {M : ℕ} (hM : M ≤ 1024) : Injective (helperPt : Fin M → Fq) := by
  intro a b h
  unfold helperPt at h
  have ha : a.val + 1 < q := by have := a.2; unfold q; omega
  have hb : b.val + 1 < q := by have := b.2; unfold q; omega
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact Fin.ext (by omega)

/-- **Control for the honest entries of a sealed list.** For `h ≥ 1`, the shift of the honest polynomial by `X` less helper
`j`'s point gives lists that `Opens` accepts at `j` (its own entry, and a fit at degree `h`), and that miss every other
helper's honest point. -/
theorem sealed_loose (hp : p.Ok) (hh : 1 ≤ p.h) (j : Fin p.M) (P : Fq[X]) (hP : P.natDegree ≤ p.h) :
    Opens j [(P.eval (helperPt j), p.h)] (fun a => [(P + X - C (helperPt j)).eval (helperPt a)]) ∧
      ∀ b, b ≠ j → (P + X - C (helperPt j)).eval (helperPt b) ≠ P.eval (helperPt b) := by
  have hM : p.M ≤ 1024 := hp.1.2.2.2
  have hdeg : (P + X - C (helperPt j)).natDegree ≤ p.h := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hP ?_)) ?_)
    · rw [natDegree_X]; exact hh
    · rw [natDegree_C]; exact Nat.zero_le _
  refine ⟨⟨fun a => rfl, by simp, fun i hi => ?_⟩, fun b hb => ?_⟩
  · simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    exact ⟨P + X - C (helperPt j), hdeg, fun a _ => rfl⟩
  · simp only [eval_sub, eval_add, eval_X, eval_C]
    intro h
    have : helperPt b = helperPt j := by linear_combination h
    exact hb (helperPt_injective hM this)

/-- **Twin.** A polynomial of degree at most `h` through the honest polynomial's points at more than `h` helpers is the honest
polynomial. -/
theorem sealed_unique {M h : ℕ} (hM : M ≤ 1024) (J : Finset (Fin M)) (hJ : h < #J) {P Q : Fq[X]} (hP : P.natDegree ≤ h)
    (hQ : Q.natDegree ≤ h) (hPQ : ∀ b ∈ J, Q.eval (helperPt b) = P.eval (helperPt b)) : Q = P := by
  refine eq_of_degree_sub_lt_of_eval_finset_eq (J.image helperPt) ?_ ?_
  · rw [card_image_of_injective _ (helperPt_injective hM)]
    calc (Q - P).degree ≤ h := degree_le_of_natDegree_le ((natDegree_sub_le _ _).trans (max_le hQ hP))
      _ < #J := by exact_mod_cast hJ
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
    exact hPQ b hb
end GyreHelped.Engine.Witness
