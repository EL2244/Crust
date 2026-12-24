import Seed.Proof.LockGame
/-! # toTimelock plays the second world of the lock -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Setup.Lk
open Classical Common Seed.Keys
variable {S U V P K Y Lb C : Type} {p : Setup Zp S U V P} (k : Timelock.Kem C) (keyed : V → Prop)

/-- The draws of the seal's game and of toTimelock. -/
abbrev Both (p : Setup Zp S U V P) (K Y Lb C : Type) :=
  Timelock.Draws Lb C × p.Draws K Y × KeyDraws S V Lb C × (Fin 205 → Zp)

/-- The answers that toTimelock gives under the seal's game. -/
def sealReply (z : Both p K Y Lb C) (σ : p.LockState K Lb) : (x : p.LockCall K Lb C) → x.Reply Y
  | .seal u => if σ.named.isSome then Timelock.answer k z.1.1 z.1.2.1 (((Timelock.keyOf k z.1).map (·.1.2)).getD 0)
        (k.encaps (((Timelock.keyOf k z.1).map (·.1)).getD 0) z.1.2.2.1) z.1.2.2.2.1 z.1.2.2.2.2 σ.held u
      else match u with
        | .tag y => z.1.2.2.2.2.1 y | .mask y => z.1.2.2.2.2.2.1 y | .reject y => z.1.2.2.2.2.2.2 y | .start => (0, none)
        | .challenge .. => none | .verdict .. => none
  | .keys s v => if σ.named = some (s, v) ∧ keyed v then (σ.game.deal s).map fun _ => ((fun i => z.1.1 i * z.1.1 i),
        ((secret z.1.1).map fun _ => (z.1.2.1, ((Timelock.keyOf k z.1).map (·.1.2)).getD 0)).map fun y => (y.1, y.2, z.2.2.2))
      else lockReply k keyed (z.2.1, z.2.2.1.1, 0, false, z.2.2.1.2.2.2)
        { lockStep keyed (.keys s v : p.LockCall K Lb C) σ with held := σ.held } (.keys s v)
  | x => lockReply k keyed (z.2.1, z.2.2.1.1, 0, false, z.2.2.1.2.2.2) { lockStep keyed x σ with held := σ.held } x
def sealRep : Tree.Rep (Both p K Y Lb C) (p.LockCall K Lb C) (LockCall.Reply Y) := fun z xs x =>
  sealReply k keyed z (aft keyed xs) x

variable [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]
  [Fintype C] [Fintype Lb]

theorem toTimelock_eq (I : Fintype (Both p K Y Lb C)) (𝒜 : p.LockAdversary K Y Lb C) :
    Timelock.win k (toTimelock k keyed 𝒜) = (@Tree.prob _ _ _ _ I (sealRep k keyed) 𝒜 fun b z _ => b = z.1.2.2.2.1).toReal := by
  unfold Timelock.win toTimelock
  refine Tree.chance_reduction I _ _ _ _ (fun (b : Bool) _ => b) (fun b (d : Timelock.Draws Lb C) => b = d.2.2.2.1)
    (fun b (z : Both p K Y Lb C) => b = z.1.2.2.2.1) (fun a ω e => Iff.rfl) (sealRep k keyed)
    (fun _ xs σ t => σ = aft keyed xs ∧ t = σ.held) (fun z => ⟨rfl, rfl⟩) (fun z xs σ t x h => ?_) 𝒜
  obtain ⟨rfl, rfl⟩ := h
  cases x with
  | game y => exact ⟨_, _, rfl, rfl, by cases y <;> rfl⟩
  | name s v => exact ⟨_, _, rfl, rfl, by simp only [lockStep]; split_ifs <;> rfl⟩
  | keys s v =>
    by_cases hc : (aft keyed xs).named = some (s, v) ∧ keyed v
    · have hs : lockStep keyed (.keys s v : p.LockCall K Lb C) (aft keyed xs) = aft keyed xs := by
        simp only [lockStep, hc.1, or_true, if_true]
      refine ⟨aft keyed xs, (aft keyed xs).held, ?_, hs.symm, rfl⟩
      simp only [hc, and_self, if_true]
      refine (law_map_call _ _ _ _).trans ?_
      simp only [sealRep, sealReply, hc, and_self, if_true, Timelock.answer, Timelock.Call.step]
    · refine ⟨lockStep keyed (.keys s v : p.LockCall K Lb C) (aft keyed xs), (aft keyed xs).held, ?_, rfl,
        by simp only [lockStep]; split_ifs <;> rfl⟩
      simp only [hc, if_false, lawWith_pure, sealRep, sealReply]
  | «seal» u =>
    by_cases hn : (aft keyed xs).named.isSome
    · refine ⟨lockStep keyed (.seal u) (aft keyed xs), u.step (aft keyed xs).held, ?_, rfl,
        by simp only [lockStep, hn, if_true]⟩
      simp only [hn, if_true]
      refine (law_map_call _ _ _ _).trans ?_
      simp only [sealRep, sealReply, hn, if_true]
    · refine ⟨lockStep keyed (.seal u) (aft keyed xs), (aft keyed xs).held, ?_, rfl,
        by simp only [lockStep, hn]; rfl⟩
      simp only [hn, sealRep, sealReply]
      cases u <;> first
        | exact law_map_call _ _ _ _
        | rfl
end Seed.Setup.Lk
