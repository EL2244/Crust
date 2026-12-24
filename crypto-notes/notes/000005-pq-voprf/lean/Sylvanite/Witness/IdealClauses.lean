import Sylvanite.Witness.PremTok
import Sylvanite.Spec.Tokens.Ideal
/-! Single clauses of ideal tokens, of key consistency and of added effects: each fails if the clause is narrowed. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Witness.IdealClauses
open Final Final.Model Tok

variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R}

/-- The ideal request is the same for two inputs of one length. -/
theorem blank_hides (k t s) :
    blank (M := M) (Leak := Leak) (.start k t [[1]]) s = blank (M := M) (Leak := Leak) (.start k t [[2]]) s := rfl

/-- The placeholder, which names the session, is not part of the token that is shown. -/
theorem fresh_forgets (S : Scheme Q R Leak) (t : Tok.Token) (ext) :
    fresh S {} { t with auth := [1] } ext = fresh S {} { t with auth := [2] } ext := rfl

/-- The nonce that is shown does not depend on the nonce that the client held. -/
theorem fresh_draws (S : Scheme Q R Leak) (s) (t : Tok.Token) (ext) :
    fresh S s { t with nonce := [1] } ext = fresh S s { t with nonce := [2] } ext := rfl

/-- An added effect keeps its state from one operation to the next. -/
theorem extend_keeps (H : ∀ q, R q) :
    ((fixed H).extend (RE := fun _ : Unit => ℕ) (fun _ n => .pure (n, n + 1)) 0 fun _ => 0).step (.inl ()) ((0 : ℕ), ()) =
      PMF.pure ((0 : ℕ), (1 : ℕ), ()) := by
  exact PMF.pure_map ..

open Impl Impl.Tok Impl.Tok.Cl Tok.Keys Tok.Desk Tok.Desk.Wit Tok.Desk.Met in
/-- With copies a day and a second old, two clients select different keys at the same reading. -/
theorem late_copy : ¬ Keys.OneKey 0 86401 := fun o => by
  obtain ⟨m, m', h, a, b, t⟩ := history
  have cA : directory.current ⟨dA⟩ 0x5303#u16 10368000#u64 = ok (some rA) :=
    current_of (by rw [vA]; simp only [consistentV, wA]; decide +kernel)
  have cB : directory.current ⟨dB⟩ 0x5303#u16 10368000#u64 = ok (some rB) :=
    current_of (by rw [vB]; simp only [consistentV, wB]; decide +kernel)
  rcases o _ _ ⟨dA⟩ ⟨dB⟩ 9763201 10368000 _ _ _ _ _ h ⟨9763201, [m'], m, [], by omega, rfl, a, by simp [t]⟩
    ⟨10368000, [], m', [m], by omega, rfl, b, nofun⟩ (by decide) (by decide) le_rfl cA cB with q | q
  · exact absurd (vA.symm.trans (q ▸ vB)) (by decide +kernel)
  · omega

end Sylvanite.Witness.IdealClauses
