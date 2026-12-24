import MoulinCores.Statement.Ends
import MoulinCores.Proof.Engine.HeardCounts
import MoulinCores.Proof.Engine.First.RunsJoined
import MoulinCores.Proof.Wire.Ends
import MoulinCores.Proof.Joined.Counts

/-! # The forger's calls in the first kind, by the kind of move -/
noncomputable section
namespace MoulinCores.Run.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Priced
open Run.Swap (costs_aside)
namespace Moves
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C') {α : Type}
def onMoves {R : MoulinCores.Wire.Rings p} : Bytes ⊕ MoulinCores.Wire.First.Move R → ℕ | .inl _ => 1 | .inr (.call x ..) => 2 * hashes x + writes x | _ => 0
theorem costs_wire {R : MoulinCores.Wire.Rings p} {D D' : Finset p.Party} {A : MoulinCores.Wire.First.Player R α} {n} (h : Costs onMoves A n) :
    Costs onSteps (MoulinCores.Wire.First.translate panel D D' N A) n := by
  refine Costs.map (MoulinCores.Wire.First.Ends.costs_aside (Costs.serve ?_ h _))
  rintro (z | z | ⟨x, named, pool, reply⟩ | ⟨j, z, named⟩ | ⟨a, j, e⟩) ⟨W, M⟩
  · exact Costs.map (Costs.call le_rfl)
  · refine Costs.map ?_
    cases M.set z with
    | none => exact MoulinCores.Wire.First.Ends.costs_look _
    | some v => trivial
  · show Costs _ (MoulinCores.Wire.First.relay panel D D' N _ _) (2 * hashes x + writes x)
    by_cases hx : W.Admits N x
    · rw [MoulinCores.Wire.First.Ends.relay_eq panel D D' N named pool reply hx]
      refine Costs.bind (a := hashes x + writes x) (b := hashes x) (Costs.call le_rfl) (fun r' => Costs.bind (a := hashes x) (b := 0) ?_ (fun o => ?_) le_rfl) (by omega)
      · refine Costs.via ?_ (step_alone N D x W.book)
        rintro (z | z)
        exacts [Costs.call le_rfl, trivial]
      · simp only [MoulinCores.Wire.First.Ends.restR]
        rcases MoulinCores.Wire.First.Ends.toSend o.2 _ with _ | ⟨⟨j, l⟩, q⟩
        · rcases MoulinCores.Wire.First.testing o.2 x _ with _ | ⟨a, j, v⟩ <;> trivial
        · exact (MoulinCores.Wire.First.Ends.costs_fake panel D D' ..).map
    · rw [MoulinCores.Wire.First.relay, if_neg hx]; trivial
  · exact Costs.ite (MoulinCores.Wire.First.Ends.costs_look _).map.map trivial
  · show Costs _ (MoulinCores.Wire.First.relay panel D D' N _ _) 0
    simp only [MoulinCores.Wire.First.relay]
    split
    · refine Costs.ite trivial ((MoulinCores.Wire.First.Ends.costs_fake panel D D' ..).bind (b := 0) (fun o => ?_) le_rfl)
      refine Costs.ite (Costs.bind (a := 0) (b := 0) (Costs.call le_rfl) (fun _ => ?_) le_rfl) trivial
      exact (Costs.sample _ 0).map.bind (fun _ => Costs.pure _ 0) le_rfl
    · trivial
theorem costs_moving {R : MoulinCores.Wire.Rings p} (μ) {A : MoulinCores.Wire.First.Player R α} {n} (h : Costs onMoves A n) : Costs onMoves (MoulinCores.Wire.First.moving μ A) n := by
  rw [Joined.FirstKind.moving_eq]
  refine Costs.via (fun x => ?_) h
  rcases x with x | _ | ⟨_ | _ | ⟨n, x⟩ | _ | _, _, _, _⟩ | _ | _ <;> try exact Costs.call le_rfl
  cases x with
  | enter i j E δ => exact fun _ _ => Costs.call le_rfl
  | _ => exact Costs.call le_rfl
def onTurns {Z : Type} : Bytes ⊕ Turn F Z → ℕ | .inl _ => 1 | .inr (.late ..) => 12 | .inr (.collect ..) => F.most | _ => 0
abbrev inCopy : (Bytes ⊕ MoulinCores.Wire.First.Move F.rings) ⊕ (F.setting C C').Hash → ℕ := Sum.elim onMoves fun _ => 0
theorem costs_common (s : Copy F C C') (x named n) : Costs inCopy (s.common N X x named n) (Priced.onTurns (.inr x)) := by
  refine Costs.map (Costs.via ?_ (Priced.costs_move N X x s.base))
  rintro ((z | _ | _) | z)
  exacts [Costs.call le_rfl, trivial, Costs.map (Costs.call le_rfl), Costs.call le_rfl]
theorem costs_move : ∀ x s, Costs inCopy (Copy.move panel N X x s) (onTurns (.inr x)) := by
  rintro (z | _ | j | ⟨j, x⟩ | _ | _ | ⟨x, m⟩ | _ | _ | z) s
  all_goals simp only [Copy.move, onTurns]
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite trivial ((costs_common ..).bind (fun _ => Costs.pure _ 0) le_rfl)
  · exact costs_common ..
  · exact Costs.ite (costs_common ..).map trivial
  · split
    exacts [trivial, (costs_common ..).map, trivial]
  · exact costs_common ..
  · have price : hashes x + (2 * hashes x + writes x) ≤ 12 := by
      cases x with
      | act _ x => cases x <;> simp [Priced.hashes, Priced.writes]
      | _ => simp [Priced.hashes, Priced.writes]
    refine Costs.ite (Costs.bind (a := hashes x) (b := 2 * hashes x + writes x) ?_ (fun r => Costs.bind (b := 0) (Costs.call le_rfl) (fun _ => trivial) le_rfl) price) trivial
    refine Costs.via ?_ (step_alone N C x _)
    rintro (z | z)
    exacts [Costs.call le_rfl, trivial]
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · exact Costs.map (Costs.call le_rfl)
  · exact costs_common ..
theorem costs_both {P : MailPlayer F C C' α} {n} (h : Costs onTurns P n) : Costs onMoves (translate panel N X (through X P)) n := by
  have mid : Costs onTurns (through X P) n := by
    have sim {β : Type} (x : (F.setting C C').Acts β) : Costs (onTurns (F := F))
        (x.via fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) (.inr (.engine z))) 0 := by
      refine Costs.via (c := fun _ => 0) ?_ (Costs.zero x 0)
      exact fun z => Costs.call (le_refl 0)
    refine Costs.map (Costs.serve ?_ h _)
    rintro (z | z | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | _ | (z | k | _ | _ | _) | _) s
    any_goals exact Costs.map (Costs.call le_rfl)
    · refine Costs.bind (a := 0) (b := 0) (Costs.call le_rfl) (fun a => ?_) le_rfl
      obtain _ | ⟨rid, n⟩ := a
      exacts [trivial, (sim _).map]
    all_goals exact sim _
  refine Costs.map (costs_aside _ (Costs.serve ?_ mid _))
  rintro (z | x) s
  exacts [Costs.map (Costs.call le_rfl), costs_move panel N X x s]
end Moves
open Moves

theorem moveCounts : MoveCounts := fun p F panel C C' X N P h l c hP key => by
  refine costs_forger N (Moves.costs_wire panel N (Moves.costs_moving _ (A := feigning _) fun w _ => Moves.costs_both panel N X
    ((((Costs.of_calls (hP w).1).add ((Costs.of_calls (hP w).2.1).times 12)).add ((Costs.of_calls (hP w).2.2).times F.most)).mono
      (by rintro (z | z | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp [Moves.onTurns]) le_rfl))) key

end MoulinCores.Run.First
