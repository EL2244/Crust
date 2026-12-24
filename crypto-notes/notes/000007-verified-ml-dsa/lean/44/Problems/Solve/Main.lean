import Problems.Solve.Solution
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open Lean.Grind FinSum Modular Classical Skel Skel.Dist Skel.Prog
attribute [local irreducible] List.range List.finRange verifyProg tOf

namespace PK
theorem mass_unifNat {n : Nat} (h : 0 < n) : (unifNat n).mass = 1 :=
  mass_unif fun e => by have := congrArg List.length e; rw [List.length_range] at this; simp at this; omega
theorem mass_draws {α : Type} {d : Dist α} (h : d.mass = 1) (a : α) (n : Nat) : (draws d a n).mass = 1 :=
  prodF_mass _ (fun _ => h) _
theorem mass_matLaw : matLaw.mass = 1 := by
  have := mass_draws (mass_unifNat (n := 8380417) (by omega)) 0 (16 * 256)
  unfold Dist.mass at this ⊢
  unfold matLaw
  rw [E_map]; exact this

theorem plant (ρ : Rho) (G : (Rho → Mat) → Rat) : xaLaw.E G = matLaw.E fun A => xaLaw.E fun xa => G (upd xa ρ A) := by
  have key : ∀ G : (Rho → Mat) → Rat, xaLaw.E G = matLaw.E fun A =>
      (prodF (setAt (fun _ => matLaw) ρ (Dist.pure fun _ _ => 0)) (fun _ _ _ => 0) (univ Rho)).E fun e => G (setAt e ρ A) :=
    fun G => prodF_extract (fun _ => matLaw) _ nodup_univ (mem_univ ρ) _ G
  rw [key]
  refine E_congr _ fun A => ?_
  rw [key]
  have e : ∀ (x : Rho → Mat) (A' : Mat), upd (setAt x ρ A') ρ A = setAt x ρ A := fun x A' => setAt_setAt x ρ A' A
  simp only [e]
  rw [E_const, mass_matLaw, Rat.one_mul]

noncomputable def checkSol (sb : Sb) (A : Mat) (t : List Fq) (x : Sol) : Prog Bytes Y Bool :=
  (askH (x.μ ++ Sig.Encode.w1Encode x.w1)).map fun y => decide (x.Ok A t (Env.chal ⟨fun _ => A, sb⟩ y))

end PK

end Problems
