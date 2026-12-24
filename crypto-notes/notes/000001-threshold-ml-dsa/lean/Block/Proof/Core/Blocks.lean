import Block.Proof.Core.Commit
/-! # The signer's block of a batch -/
noncomputable section
namespace Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable {O : Table} {Q : Caps} {s : Pair} {σ : MoulinTracked.Signer.State} {no : ℕ}

/-- The draws of a block: the secret part of the nonces, noise, masks and dithers. -/
abbrev Draw := (kit.Sec × (Slot → Coin × Fp)) × (Slot → Pair)
def Draw.law : PMF Draw := do pure (← unif (kit.Sec × (Slot → Coin × Fp)), ← each kit.m fun _ => dither kit.d₁ kit.d₂)
/-- The signer's attempts on the coin `k`. -/
def Draw.made (β : Draw) (k : kit.Pub) (a : Slot → Vec 5 Fp × Vec 6 Fp) (j : Slot) : IdealSigner.Attempt :=
  .make kit.size (kit.source.nonce k β.1.1 j) (noise (β.1.2 j).1) (β.1.2 j).2 (a j) (β.2 j)
def addBlock (σ : MoulinTracked.Signer.State) (no : ℕ) (τ : Slot → IdealSigner.Attempt) : MoulinTracked.Signer.State :=
  { σ with blocks := σ.blocks ++ [(no, τ)] }
theorem pmf_bind {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pmf_pure {α : Type} (x : α) : (pure x : PMF α) = PMF.pure x := rfl
theorem srv_block {k : kit.Pub} (hd : σ.drawn.lookup no = some k) (h : σ.Makes Q.signer no) (a) :
    (srv O Q s (call (MoulinTracked.Signer.Call.block no a)) σ).map Prod.snd = Draw.law.map fun β => addBlock σ no (β.made k a) := by
  rw [show srv O Q s (call (MoulinTracked.Signer.Call.block no a)) σ = _ from srv_call ..]
  simp only [MoulinTracked.Signer.answer, hd, if_pos h, fix_bind, fix_sample, fix_pure, PMF.map_bind, PMF.pure_map, Draw.law,
    pmf_bind, pmf_pure]
  rfl
theorem attempt_add_ne {i : ℕ} (e : i ≠ no) (τ j) : (addBlock σ no τ).attempt i j = σ.attempt i j := by
  simp [MoulinTracked.Signer.State.attempt, addBlock, List.lookup_append, List.lookup_cons, beq_eq_false_iff_ne.2 e]
theorem attempt_add_self (h : σ.blocks.lookup no = none) (τ j) : (addBlock σ no τ).attempt no j = some (τ j) := by
  simp [MoulinTracked.Signer.State.attempt, addBlock, List.lookup_append, h]
end Block.Core
