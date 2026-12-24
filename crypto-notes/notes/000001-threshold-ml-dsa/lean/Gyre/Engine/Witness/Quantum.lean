import Gyre.Engine.Proof.LuckQuantum
/-! # Why `StaysQuantum` names its circuit

With private oracles alone marked, some circuit with no query copies any program. So a clause that only asks for a circuit says
nothing. The named circuit keeps the adversary's layers, so it fails a count that leaves them out. -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Quantum Classical

/-- No slots and no memory. -/
def regs0 : Regs := { X := Unit, V := Unit, W := Unit, K := 0 }
variable {G Z β : Type} {RG : G → Type} {V : Z → Type}
/-- A program as a tree with no layer. -/
def toTree : Prog G RG β → Tree regs0 (G ⊕ Z) (Two RG V) β
  | .ret a => .ret a
  | .draw p k => .draw p fun b => toTree (k b)
  | .ask x k => .ask (.inl x) fun r => toTree (k r)
theorem caps0 (ok) (P : Prog G RG β) (q d h : ℕ) :
    (toTree (Z := Z) (V := V) P).Caps (Sum.elim (fun _ => false) fun _ => true) ok q d h := by
  induction P generalizing h with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b h
  | ask x k ih => exact ⟨by simp, fun r => ih r _⟩
theorem back (ν : (z : Z) → PMF (V z)) (P : Prog G RG β) (ψ T) :
    Prod.fst <$> ((toTree (Z := Z) (V := V) P).shadow ψ).serve (keeps ν) T = P := by
  induction P with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b)
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r)
/-- Control: an unnamed circuit exists for every program, at any counts. -/
theorem anyProgram {J : Type} (ν : (z : Z) → PMF (V z)) (P : J → Prog G RG β) (q d h : ℕ) :
    ∃ B : Attacker J _ (Two RG V) β, B.Caps (Sum.elim (fun _ => false) fun _ => true) 1 q d h ∧
      ∀ j, Quantum.Same (P j) (aside ν (B.shadow j)) := by
  refine ⟨⟨regs0, fun _ => 1, fun j => toTree (P j)⟩, ⟨?_, fun j => caps0 _ _ _ _ _⟩, fun j σ hh s => ?_⟩
  · simp [mass, Regs.Basis, regs0]
    exact Finset.card_eq_one.2 ⟨(fun _ => (), fun _ => (), ()), Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  · exact congrArg (lawWith hh · s) (back ν (P j) _ _).symm
/-- The layer that passes all calls on. -/
def passing (H : Bytes → Out) (E : Rho → Mat) : Outer H E Online.Key (Two (World.plain H E).R fun _ : Online.Ask => Online.Shown) (Bytes × Sig) :=
  plainLayer (fun pk => pure (pk, ())) (fun x u => (·, u) <$> call x) fun a _ => pure a
/-- Twin: around an adversary that begins with a layer, the named circuit has a layer too. -/
theorem named_keeps_layers (p : Setup) (H E) (g N q h n : ℕ) (b : Bytes × Sig) (out : Name p × Bytes × Sig) :
    let A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig) :=
      ⟨regs0, fun _ => 1, fun _ => .layer ∅ (fun _ => .ret ()) (.ret out)⟩
    let L := (onlineLayer (p := p) H E g N).comp (passing H E)
    let mark : _ ⊕ L.Z → Bool := Sum.elim (fun _ => false) fun _ => true
    ¬ ((A.through L).trimmed mark b n).Caps mark 1 q 0 h := by
  intro A L mark hc
  obtain ⟨ω, hω⟩ := (unif (Coins p)).support_nonempty
  exact absurd (hc.2 (Classical.arbitrary _) ω hω).2.2.1 (by decide)
end Gyre.Engine.Witness
