import Block.Proof.Core.Blocks
import Block.Sets.Statement
import Block.Sets.Proof.Core.Commit
/-! # The signer's block of a batch -/
noncomputable section
namespace Block.Sets.Core
open Block.Core
open Common Moulin MoulinUnaided Finset Classical Function
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {O : Table} {Q : Caps} {s : Pair} {σ : BlockSigner.State} {no : ℕ}

/-- The draws of a block: the secret part of the nonces, noise, masks and dithers. -/
abbrev Draw := (lines18.Sec × (Slot → Coin × Fp)) × (Slot → Pair)
def Draw.law (sid : ℕ) : PMF Draw := do pure (← unif (lines18.Sec × (Slot → Coin × Fp)), ← dithers sid)
/-- The signer's attempts on the coin `k`. -/
def Draw.made (β : Draw) (sid : ℕ) (k : lines18.Pub) (a : Slot → Vec 5 Fp × Vec 6 Fp) (j : Slot) : IdealSigner.Attempt :=
  (setOf sid).attempt (lines18.source.nonce k β.1.1 j) (noise (β.1.2 j).1) (β.1.2 j).2 (a j) (β.2 j)
def addBlock (σ : BlockSigner.State) (no : ℕ) (τ : Slot → IdealSigner.Attempt) : BlockSigner.State := σ.addBlock (named no) (fileOf no) τ
theorem srv_block {k : lines18.Pub} (hd : σ.coins.lookup (named no) = some k) (h : σ.Makes U.D (signer Q) (named no)) (a) :
    (srv O Q s (call (BlockSigner.Call.block (named no) (fileOf no) a)) σ).map Prod.snd =
      (Draw.law no).map fun β => addBlock σ no (β.made no k a) := by
  rw [show srv O Q s (call (BlockSigner.Call.block (named no) (fileOf no) a)) σ = _ from srv_call ..]
  simp only [BlockSigner.answer, hd, if_pos h, fix_bind, fix_sample, fix_pure, PMF.map_bind, PMF.pure_map, Draw.law,
    pmf_bind, pmf_pure]
  rfl
theorem attempt_add_ne {i : ℕ} (e : i ≠ no) (τ j) : (addBlock σ no τ).attempt (named i) j = σ.attempt (named i) j := by
  simp [BlockSigner.State.attempt, addBlock, BlockSigner.State.addBlock, List.lookup_append, List.lookup_cons,
    beq_eq_false_iff_ne.2 (mt named_inj.1 e)]
theorem attempt_add_self (h : σ.blocks.lookup (named no) = none) (τ j) : (addBlock σ no τ).attempt (named no) j = some (τ j) := by
  simp [BlockSigner.State.attempt, addBlock, BlockSigner.State.addBlock, List.lookup_append, h]
theorem lookup_named {β : Type} (l : List (ℕ × β)) (i : ℕ) : (l.map fun e => (named e.1, e.2)).lookup (named i) = l.lookup i := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨k, v⟩ := b
    by_cases e : i = k
    · subst e; simp
    · simp only [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.2 e, beq_eq_false_iff_ne.2 (mt named_inj.1 e), ih]
end Block.Sets.Core
