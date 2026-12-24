import Refine.MoulinSealedBound.AdaptiveMoves.Whole.Witness
import Refine.MoulinSealedBound.AdaptiveMoves.Witness.Main
/-! # An attacker that drops the added state -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves.Whole
open Classical Function Common Common.Threshold Shared.Games Moulin.Proof
open Refine.Moulin (Tables Rest Point)
open MoulinMajority.Adaptive (Setup Party)
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness (twin)
variable {G : Setup} {α : Type}
/-- An attacker of the first game as one of this game. It drops the added state. -/
def down : (x : Call G) → Prog (Call G) Reply x.Reply
  | .ora z => .ask (.ora z) .ret | .fn f => .ask (.fn f) .ret | .spare x => .ask (.spare x) .ret | .key j => .ask (.key j) .ret | .step i run x => .ask (.step i run x) .ret
  | .fall i => .ask (.fall i) fun y => .ret (y.map (·.1))
def blind (A : AdaptiveMoves.Adversary G α) : Adversary G α := fun _ => (A ()).via down
theorem blind_serve (T : Site) (X : Tables) (p : Prog (Call G) Call.Reply α) : ∀ w, (p.via down).serve (move T X) w = p.serve (World.move T X) w := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun w => congrArg (Prog.draw q) (funext fun b => ih b w)
  | ask x k ih =>
    intro w
    cases x with
    | ora z => exact congrArg (Prog.bind (World.move T X (.ora z) w)) (funext fun r => ih r.1 r.2)
    | fn z => exact congrArg (Prog.bind (World.move T X (.fn z) w)) (funext fun r => ih r.1 r.2)
    | spare z => exact congrArg (Prog.bind (World.move T X (.spare z) w)) (funext fun r => ih r.1 r.2)
    | key z => exact congrArg (Prog.bind (World.move T X (.key z) w)) (funext fun r => ih r.1 r.2)
    | step i run z => exact congrArg (Prog.bind (World.move T X (.step i run z) w)) (funext fun r => ih r.1 r.2)
    | fall i =>
      show ((fun y => (y.1.map (·, w.bench i), y.2)) <$> World.move T X (.fall i) w) >>= (fun r => ((k (r.1.map (·.1))).via down).serve (move T X) r.2) = World.move T X (.fall i) w >>= fun r => (k r.1).serve (World.move T X) r.2
      rw [bind_map_left]
      refine congrArg _ (funext fun r => ?_)
      have : (r.1.map (·, w.bench i)).map (·.1) = r.1 := by cases r.1 <;> rfl
      dsimp only
      rw [this]; exact ih r.1 r.2
theorem blind_chance (T : Site) (K r) (win : Goal (layered (gear K G)) α) (A : AdaptiveMoves.Adversary G α) : chance T K r win (blind A) = AdaptiveMoves.chance T K r win A := by
  unfold chance AdaptiveMoves.chance
  congr 1; funext d
  have : play T (tablesOf K r d) win (blind A) = AdaptiveMoves.play T (tablesOf K r d) win A := by
    unfold play AdaptiveMoves.play run blind
    simp only [blind_serve, bind_assoc]
  rw [this]
theorem canBeWon_holds : Whole.CanBeWon := fun wide => by
  obtain ⟨T, K, hS, -, h⟩ := Witness.canBeWon wide
  obtain ⟨xs, f, s, i, u, v, -, -, w⟩ := h ∅ (by intro ρ; simp)
  exact ⟨T, K, hS, blind (script xs f), fun r => by rw [blind_chance]; exact (w r).1.trans_le (((Witness.back twin T K r hS).1 _).2 _)⟩
end Refine.MoulinSealedBound.AdaptiveMoves.Whole
