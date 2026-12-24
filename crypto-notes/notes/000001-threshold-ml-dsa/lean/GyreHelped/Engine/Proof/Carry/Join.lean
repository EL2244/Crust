import GyreHelped.Engine.Proof.Carry.Plan
import GyreHelped.Engine.Proof.Basic
/-! # Carrying a cell, from the bijection and the steps -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

section End
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- **The end.** A win of the game that ends in the cell, on a linked table, is a win of the middle game whose simulator ends in
the cell. -/
theorem won_end {n : ℕ} (gp : ℕ) (π : State p L) (ω₁ : Table p L) (x : Draws p L n) (hp : p.Ok)
    (hL : Linked H expandA sl gp n π ω₁ x) (b : Run p × Bytes × Sig) (w : MidState p L)
    (hr : Reached H expandA sl ω₁ π) (hw : WonAt H expandA sl gp n ω₁ (b, π)) (hb : Beside expandA sl gp x π w) :
    MidWon H expandA n x (b, w) ∧ w.1.s = π := by
  obtain ⟨hv, hg, hns, -, -⟩ := hw
  have hk := hL.keyIs b.1 hg
  refine ⟨⟨?_, fun hs => hns ?_⟩, hb.sim⟩
  · simpa [hk, Draws.pk] using hv
  · have basic := (reaches p L sl H expandA ω₁ hp).2 π hr
    refine signed_of_bare expandA sl gp x π w hb b.1 hg b.2.1 (fun a ha => ?_) hs
    unfold State.lanes at ha
    simp only [List.mem_flatMap, List.mem_filter, List.mem_map] at ha
    obtain ⟨lab, ⟨hlab, -⟩, g, -, l, -, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 (List.mem_dedup.1 (List.mem_reverse.1 hlab)))
    obtain ⟨-, hrules, -⟩ := basic.takes y.1 y.2.1 y.2.2 hy
    have hcard : #(y.2.1.req.signers ∩ p.Cs) < #y.2.1.req.signers := by
      have := hp.2.2.2.2.2.1
      rw [hrules.2.2.1]
      exact lt_of_le_of_lt (card_le_card inter_subset_right) this
    obtain ⟨j, hj⟩ := exists_mem_notMem_of_card_lt_card hcard
    exact ⟨j, mem_sdiff.2 ⟨hj.1, fun h => hj.2 (mem_inter.2 ⟨hj.1, h⟩)⟩⟩
end End

/-- The coins of key generation agree at the end of every run of the game. -/
def CoinsAgreeInRuns : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (ω : Table p L), p.Ok → ∀ y ∈ (Env.closed.law (real H expandA sl 𝒜 ω)).support, KeyCoinsAgree y.2

/-- **Carrying a cell**, from the bijection that gives the link and the steps of each kind of move. -/
theorem carries (hC : CoinsAgreeInRuns) (hT : ThetaExists) (hQ : StepQuiet) (hP : StepProc) (hH : StepHandoff)
    (hA : StepAccept) (hR : StepRound) : Carries := by
  refine carries_of (fun p L sl H expandA g n π ω x => Linked H expandA sl g n π ω x)
    (fun p L sl H expandA g n π ω x => shiftOf expandA sl g π ω x)
    (fun p L sl H expandA g n π ω x s w => Beside expandA sl g x s w)
    (fun p L => KeyCoinsAgree) hC
    (fun p L sl H expandA g n π hp hld hw hc => hT p L sl H expandA g n π hp hld hw hc) ?_
    (fun p L sl H expandA g n π ω x _ _ => beside_start expandA sl g x)
    (fun p L sl H expandA g n π ω x hp hL b w hr hw hb => won_end H expandA sl g π ω x hp hL b w hr hw hb)
  intro p L sl H expandA g n π ω x hp hL mv
  match mv with
  | .coin _ => exact hQ p L sl H expandA g n π ω x hp hL _ trivial
  | .oracle _ => exact hQ p L sl H expandA g n π ω x hp hL _ trivial
  | .start .. => exact hQ p L sl H expandA g n π ω x hp hL _ trivial
  | .keygen .. => exact hQ p L sl H expandA g n π ω x hp hL _ trivial
  | .join .. => exact hQ p L sl H expandA g n π ω x hp hL _ trivial
  | .nonce _ => exact hQ p L sl H expandA g n π ω x hp hL _ trivial
  | .receive .. => exact hQ p L sl H expandA g n π ω x hp hL _ trivial
  | .deal .. => exact hP p L sl H expandA g n π ω x hp hL _ rfl
  | .take .. => exact hP p L sl H expandA g n π ω x hp hL _ rfl
  | .send .. => exact hP p L sl H expandA g n π ω x hp hL _ rfl
  | .shown .. => exact hP p L sl H expandA g n π ω x hp hL _ rfl
  | .echo .. => exact hP p L sl H expandA g n π ω x hp hL _ rfl
  | .pass .. => exact hP p L sl H expandA g n π ω x hp hL _ rfl
  | .lists .. => exact hP p L sl H expandA g n π ω x hp hL _ rfl
  | .sealed .. => exact hP p L sl H expandA g n π ω x hp hL _ rfl
  | .toss .. => exact hP p L sl H expandA g n π ω x hp hL _ rfl
  | .handoff .. => exact hH p L sl H expandA g n π ω x hp hL _ rfl
  | .accept .. => exact hA p L sl H expandA g n π ω x hp hL _ rfl
  | .round1 .. => exact hR p L sl H expandA g n π ω x hp hL _ trivial
  | .round2 .. => exact hR p L sl H expandA g n π ω x hp hL _ trivial
  | .round3 .. => exact hR p L sl H expandA g n π ω x hp hL _ trivial
end GyreHelped.Engine
