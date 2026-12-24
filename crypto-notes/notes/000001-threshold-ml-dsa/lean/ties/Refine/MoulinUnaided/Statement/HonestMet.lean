import Refine.MoulinUnaided.Statement.HonestPrep
import Refine.MoulinUnaided.Statement.Met
/-! # The lattice engine and the crate's programs meet the premises of HonestPrep -/
namespace Refine.MoulinUnaided.Met
open Common _root_.Moulin moulin_unaided moulin_mpc Wire
open _root_.MoulinUnaided.Layout (Kind)
open _root_.Moulin.Engine (Setup Scene)
/-- At each seat the lattice engine has fields for the signers, sends messages in their form and refuses only at tests. -/
def Forms : Prop := ∀ (k : Kind) (G : Setup) (D : Scene G) j σ (ps : Parties) H, k.Valid → Sits k D j σ → ps.signers = σ.signers →
  let E i := Engine.lattice H i D (shown k) (held k)
  (E j).Shaped ps ∧ ∀ i, (E i).Formed (E j) ps.signers.length
/-- The programs of a batch and of a key generation go along at any holders. -/
def Alongs : Prop := (∀ (G : Setup) nb size S, (Runs.batchRun G read nb size).Along S fun _ => True) ∧
  ∀ [Ext] (G : Setup) size S, (Runs.keyRun G .keygen read (Runs.row size) keygenAbort Runs.madeOf).Along S
def Honest : Prop := Forms ∧ Alongs
end Refine.MoulinUnaided.Met
