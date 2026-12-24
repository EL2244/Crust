import LowerBounds.Votes.Witness.One
import LowerBounds.Votes.Witness.Search2
/-! An accepted string is the secret or a collision. -/

namespace LowerBounds.Votes.Cert.One
open Finset LowerBounds.Votes.Cert
open scoped BigOperators Classical

noncomputable section

abbrev P1 (s : ℕ) := Pt 1 (Bs s) Empty

variable {s : ℕ}

theorem noread {C : Type} (st st' : Unit → Bs s) (G : P1 s → Bs s) : ∀ (T : Adv Unit (Bs s) (P1 s) (Bs s) C) (q : ℕ),
    T.Bnd q 0 → T.run st G = T.run st' G ∧ T.asked st G = T.asked st' G := by
  intro T
  induction T with
  | out c => intros; exact ⟨rfl, rfl⟩
  | rd i k ih => intro q h; exact absurd h.1 (lt_irrefl 0)
  | call v k ih =>
    intro q h
    obtain ⟨h1, h2⟩ := ih (G v) (q - 1) (h.2 _)
    simp only [Adv.run, Adv.asked]; exact ⟨h1, by rw [h2]⟩

def st0 : Unit → Bs s := fun _ => fun _ => false
def ptOf : Cert s → P1 s := fun ξ => .inl (0, ξ)

theorem acc_cases (A : Unit × (Fin 1 → Bs s) → Adv Unit (Bs s) (P1 s) (Bs s) (Cert s)) (Qb : ℕ)
    (hA : ∀ i, (A i).Bnd Qb 0) (ω : Bs s) (p : Fin 1 → Bs s) (F : P1 s → Bs s)
    (hacc : ((Sc1 s).V ((W1 s).pub ω) (pinsOf (W1 s) (gOf (W1 s) ω p F) ω) ((A ((W1 s).pub ω, pinsOf (W1 s) (gOf (W1 s) ω p F) ω)).run
      (fun i => (W1 s).st i ω) (gOf (W1 s) ω p F))).run (gOf (W1 s) ω p F) = true) :
    (.inl (0, ω) : P1 s) ∈ (A ((), p)).asked st0 F ∨ (A ((), p)).run st0 F = ω ∨
      Adv.hit st0 ptOf (p 0) F (A ((), p)) := by
  rw [pins_gOf] at hacc
  have hT : (A ((), p)).Bnd Qb 0 := hA _
  by_contra hno
  push Not at hno
  obtain ⟨hn1, hn2, hn3⟩ := hno
  have hagree : ∀ v ∈ (A ((), p)).asked st0 F, F v = gOf (W1 s) ω p F v := by
    intro v hv
    rcases v with ⟨a, x⟩ | o
    · have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      have hx : x ≠ ω := fun h => hn1 (h ▸ hv)
      simp [gOf, W1, Ne.symm hx]
    · exact o.elim
  have hr1 := (Adv.run_congr st0 F (gOf (W1 s) ω p F) (A ((), p)) hagree).1
  have hr2 := (noread (fun i => (W1 s).st i ω) st0 (gOf (W1 s) ω p F) (A ((), p)) Qb hT).1
  have hD : (W1 s).pub ω = () := rfl
  rw [hD, hr2, ← hr1] at hacc
  set ξ := (A ((), p)).run st0 F
  have hv : gOf (W1 s) ω p F (.inl (0, ξ)) = p 0 := by simpa [Sc1] using hacc
  have hv' : F (ptOf ξ) = p 0 := by
    have : (W1 s).x 0 ω ≠ ξ := fun h => hn2 h.symm
    simpa [gOf, this, ptOf] using hv
  exact hn3 (Adv.hit_of_run st0 ptOf (p 0) F _ hv')

end
end LowerBounds.Votes.Cert.One
