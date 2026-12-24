import Gyre.Reshare.Proof.Points
/-! # Two sharings at one point -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header walk together
  programIn batch notesBefore spend readyIn prepareAll keyRest forget)
variable {p : Setup}

variable {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}
/-- The premise reads the dealers whose headers show no points. -/
theorem tapePoly_at_eq {ω₁ ω₂ : Coins p} {sid : Sid p} {D : Finset (Party p)} {h : Party p → Option (Header p)} {a : Party p}
    (hc : ∀ i ∈ D, (h i).bind (·.points) = none → ∀ t, sid.1.com.at (dealt ω₁ sid.1.com ((sid.2 i).getD 0) t) a =
      sid.1.com.at (dealt ω₂ sid.1.com ((sid.2 i).getD 0) t) a) (x : ℕ) :
    (tapePoly ω₁ sid D h x).eval (sid.1.com.point a) = (tapePoly ω₂ sid D h x).eval (sid.1.com.point a) := by
  unfold tapePoly
  simp only [eval_finsetSum, eval_mul, eval_C]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  unfold nth
  split
  · unfold rowPoly
    cases hk : h i with
    | none =>
      simp only [Option.bind_none, Committee.eval_poly, trim]; split
      · rfl
      · exact hc i hi (by simp [hk]) _
    | some k =>
      cases hv : k.points with
      | none =>
        simp only [Option.bind_some, hv, Option.map_none, Committee.eval_poly, trim]; split
        · rfl
        · exact hc i hi (by simp [hk, hv]) _
      | some v => simp only [Option.bind_some, hv, Option.map_some]
  · rfl
/-- The programs on two sharings have the same image at a point where tapes and keys agree. -/
theorem sharing_at_eq (G : Γ.Good) {ω₁ ω₂ : Coins p} {sid : Sid p} {D : Finset (Party p)} {h : Party p → Option (Header p)} {x : Fq}
    (hτ : ∀ y, (tapePoly ω₁ sid D h y).eval x = (tapePoly ω₂ sid D h y).eval x)
    (hk : ∀ n ∈ sid.1.name, ∀ i, (keyPoly Γ H E ω₁ n i).eval x = (keyPoly Γ H E ω₂ n i).eval x) (V : View p) :
    (sharing Γ H E ω₁ sid (.dealt D h :: V)).1.map (eval x) = (sharing Γ H E ω₂ sid (.dealt D h :: V)).1.map (eval x) := by
  have h1 := run_eval G H E (size sid D) (sid.1.name.elim 0 (keyPoly Γ H E ω₁)) (tapePoly ω₁ sid D h) sid.1.kind x V
  have h2 := run_eval G H E (size sid D) (sid.1.name.elim 0 (keyPoly Γ H E ω₂)) (tapePoly ω₂ sid D h) sid.1.kind x V
  have hk' : (fun i => (sid.1.name.elim 0 (keyPoly Γ H E ω₁) i).eval x) = fun i => (sid.1.name.elim 0 (keyPoly Γ H E ω₂) i).eval x := by
    funext i
    cases hn : sid.1.name with
    | none => simp only [Option.elim]
    | some n => simp only [Option.elim]; exact hk n hn i
  simp only [hτ, hk'] at h1
  exact congrArg Prod.fst (h1.symm.trans h2)
/-- The shares that a node stores. -/
def storedBy : Plan Fq[X] → Vec 5 Fq[X] | .store _ _ s1 => s1 | _ => 0
theorem keyPoly_born (ω : Coins p) (c r M D h V rho t) : keyPoly Γ H E ω (.born c r M (.dealt D h :: V) rho t : Name p) =
    storedBy (sharing Γ H E ω (⟨.keygen c, r⟩, M) (.dealt D h :: V)).1 := by
  rw [keyPoly]
  show _ = storedBy ((program Γ H E (size (⟨.keygen c, r⟩, M) D) 0 (tapePoly ω (⟨.keygen c, r⟩, M) D h) (.keygen c)).run V).1
  generalize ((program Γ H E (size (⟨.keygen c, r⟩, M) D) 0 (tapePoly ω (⟨.keygen c, r⟩, M) D h) (.keygen c)).run V).1 = a
  cases a <;> rfl
theorem keyPoly_moved (ω : Coins p) (old c r M D h V) (i) : keyPoly Γ H E ω (.moved old c r M (.dealt D h :: V) : Name p) i =
    C ((keyPoly Γ H E ω old i).eval 0) +
      ∑ k ∈ range c.f, monomial (k + 1) (tapeClear ω (⟨.reshare old c, r⟩, M) D h (1280 * k + i)) := by
  rw [keyPoly]
theorem keyPoly_moved_zero (ω : Coins p) (old c r M D h V) (i) :
    (keyPoly Γ H E ω (.moved old c r M (.dealt D h :: V) : Name p) i).eval 0 = (keyPoly Γ H E ω old i).eval 0 := by
  rw [keyPoly_moved]; simp [eval_finsetSum]
theorem storedBy_eval {a b : Plan Fq[X]} {x : Fq} (h : a.map (eval x) = b.map (eval x)) (i) :
    (storedBy a i).eval x = (storedBy b i).eval x := by
  cases a <;> cases b <;> simp only [Plan.map, reduceCtorEq, Plan.store.injEq] at h <;> try rfl
  exact congrFun h.2.2 i
/-- The key sharing of a key generation at a point where the tapes agree. -/
theorem keyPoly_born_at_eq (G : Γ.Good) {ω₁ ω₂ : Coins p} {c r M D h V rho t} {x : Fq}
    (hτ : ∀ y, (tapePoly ω₁ (⟨.keygen c, r⟩, M) D h y).eval x = (tapePoly ω₂ (⟨.keygen c, r⟩, M) D h y).eval x) (i) :
    (keyPoly Γ H E ω₁ (.born c r M (.dealt D h :: V) rho t : Name p) i).eval x =
      (keyPoly Γ H E ω₂ (.born c r M (.dealt D h :: V) rho t) i).eval x := by
  rw [keyPoly_born, keyPoly_born]
  exact storedBy_eval (sharing_at_eq G hτ (fun n hn => by cases hn) V) i
end Gyre.Reshare
