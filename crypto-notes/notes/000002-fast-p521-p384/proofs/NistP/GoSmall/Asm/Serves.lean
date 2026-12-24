import NistP.GoSmall.Asm.Passes
/-! # Units that set the flags of MXCSR (the definition is part of the statements) -/
namespace NistP.GoSmall.Asm.Divide
open Isa Isa.Core Isa.X86 NistP.Cert.Inv.Neon
variable {env : Env} {p : Program}

/-- For each value of the flags of MXCSR the code meets its contract, with one function of the n words that are given. -/
def Serves (env : Env) (p : Program) (c : Nat → Contract) (n : Nat) (φ : List W → List W) : Prop :=
  ∀ m < 64, Valid env p (c (0x1f80 + m)) (fun x => φ (x.take n)) fun _ => True

theorem serves (hl : Loaded env p) {c r k n ks} (h : headOk p c r (k + 1) n ks = true) {G : List W → List W} (v : Valid env p r G fun _ => True)
    (g : ∀ x y, (∀ i < k, x.getD i 0 = y.getD i 0) → G x = G y) (l : ∀ x, (G x).length = n) : Serves env p c k G := fun m hm => by
  have tk (x : List W) (j) (hj : k ≤ j) : G (x.take j) = G x := g _ _ fun i hi => by simp [List.getD_eq_getElem?_getD, show i < j by omega]
  refine (head_sound hl h v (fun x => ⟨tk x _ (by omega), ?_⟩) m hm).mono (fun _ => id) fun x _ => tk x _ le_rfl
  rw [g (pad (k + 1) x) x fun i hi => pad_getD _ (by omega), ← l x]
  exact List.ext_getElem (by simp [pad]) fun i _ h => by simp [pad, h]

end NistP.GoSmall.Asm.Divide
