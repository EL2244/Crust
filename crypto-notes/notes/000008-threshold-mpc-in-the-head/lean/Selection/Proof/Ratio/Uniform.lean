import Selection.Proof.Ratio.Mass
import Selection.Proof.Ratio.Sym
/-! The ideal cipher is uniform on the families of permutations. -/
namespace Selection.Ratio
open Faest
open Faest.Prog hiding pure bind
variable {κ n : Nat}

theorem valid_ext {E E' : Cipher κ n} (h : E.Valid) (h' : E'.Valid) (e : E.enc = E'.enc) : E = E' := by
  have : E.dec = E'.dec := by
    funext k y
    rw [← (h' k (E.dec k y)).1, ← e, (h k y).2]
  cases E; cases E'; simp_all

theorem mass_enc {E : Cipher κ n} (h : E.Valid) : mass (idealCipher κ n) E = icm fun X => ind (X.enc = E.enc) :=
  expect_congr_on (all_valid κ n) fun _ hX => ind_congr ⟨congrArg _, valid_ext hX h⟩

theorem icm_mix {E E' : Cipher κ n} (h : E.Valid) (h' : E'.Valid) (ks : List (BitVec κ)) :
    icm (fun X => ind (X.enc = fun k => if k ∈ ks then E'.enc k else E.enc k)) = icm fun X => ind (X.enc = E.enc) := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [← ih]
    by_cases hk : k ∈ ks
    · have : ∀ j, (j ∈ k :: ks) = (j ∈ ks) := fun j => by grind
      simp only [this]
    · rw [← icm_relabel k (σ := fun a => E'.enc k (E.dec k a)) (σ' := fun a => E.enc k (E'.dec k a))
        (fun a => by rw [(h' k _).1, (h k _).2]) (fun a => by rw [(h k _).1, (h' k _).2])
        fun F => ind (F = fun j => if j ∈ k :: ks then E'.enc j else E.enc j)]
      congr 1; funext X
      refine ind_congr ⟨fun e => ?_, fun e => ?_⟩
      · funext j x
        have := congrFun (congrFun e j) x
        by_cases hj : j = k
        · subst hj
          simp only [ite_true, List.mem_cons_self] at this
          have := congrArg (fun a => E.enc j (E'.dec j a)) this
          simpa only [(h' j _).1, (h j _).2, hk, ite_false] using this
        · simpa [hj] using this
      · funext j x
        rw [e]
        by_cases hj : j = k
        · subst hj; simp [hk, (h j _).1]
        · simp [hj]

theorem mass_valid {E E' : Cipher κ n} (h : E.Valid) (h' : E'.Valid) :
    mass (idealCipher κ n) E = mass (idealCipher κ n) E' := by
  rw [mass_enc h, mass_enc h', ← icm_mix h h' (blocks κ)]
  simp only [mem_blocks, ite_true]

theorem exists_mass_pos {α : Type} (p : P0 α) : ∃ a, 0 < mass p a := by
  suffices ∀ P : α → Prop, All P p → ∃ a, P a from this _ (all_mass_pos p)
  intro P h
  induction p with
  | pure a => exact ⟨a, h⟩
  | unif n k ih => exact ih 0 (h 0)
  | query q => exact nomatch q

theorem cipherUniform : CipherUniform := fun κ n _ _ =>
  ⟨⟨fun h => let ⟨_, hX⟩ := exists_mass_pos (idealCipher κ n)
      mass_valid h (All.of_mass (all_valid κ n) hX) ▸ hX, All.of_mass (all_valid κ n)⟩, mass_valid⟩

end Selection.Ratio
