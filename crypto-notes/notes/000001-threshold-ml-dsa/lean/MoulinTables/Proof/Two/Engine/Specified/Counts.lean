import MoulinTables.Proof.Two.Engine.Specified.Swap
import MoulinTables.Proof.Engine.Opened.StepCounts
import MoulinTables.Proof.Two.Engine.Runs.Joined

/-! # The calls of the game on keys, and of both translators, in two rounds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame Common.Prog
open Opened (Build Tally Tallied)
open Opened.Step
open MoulinCores (Costs costs_iff)
open MoulinCores.Run.Swap (costs_forM costs_aside)
namespace Carry
open Swap (calls_play onWire inRelay costs_ideal costs_inner costs_touch length_items)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {α : Type} {V : Build (F.setting C C')}

section Game
variable [Draws] (N : ℕ) {P : Draws.W → KeyedPlayer V (Bytes × Sig)}
theorem calls_keys {o : V.Call → Bool} {c : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays} → Bool} {n} (h : ∀ w, (P w).Calls c n)
    (store : ∀ k l v y, o (.inl (.inr (.run (.store k l v y)))) = false) (result : ∀ j n, o (.inl (.inr (.run (.result j n)))) = false)
    (draw : ∀ j, o (.inl (.inr (.draw j (V.beside j)))) → c (.inr ⟨.draw j, trivial⟩))
    (start : ∀ j x, o (.inl (.inr (.run (.start j x ())))) → c (.inr ⟨.start j x, trivial⟩)) (pass : ∀ z : V.Post, o z.call → c (.inr ⟨.engine z, trivial⟩)) :
    (playBy N (keyedPorts V) fun w => entered (P w)).Calls o n := by
  refine calls_play N _ (c := fun
    | .inr (.draw j) => o (.inl (.inr (.draw j (V.beside j)))) | .inr (.start j x) => o (.inl (.inr (.run (.start j x ()))))
    | .inr (.engine z) => o z.call | _ => false) (by intros; exact Calls.call_zero (store ..) 0) (fun _ => Calls.pure _ 0)
    (fun _ _ => Calls.call_zero (result ..) 0) (fun _ => Calls.call _) (fun _ _ => Calls.call _) (fun _ => Calls.call _) fun w => ?_
  refine Calls.bind_le (a := 0) (Calls.call_zero rfl 0) (fun _ => Calls.via (k := 1) ?_ (h w)) (by omega)
  rintro (z | ⟨z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | z, hx⟩) <;> try exact Calls.call_zero rfl _
  · exact (Calls.call _).mono (by simpa using Bool.toNat_le_toNat (draw j))
  · exact (Calls.call _).mono (by simpa using Bool.toNat_le_toNat (start j x))
  · exact (Calls.call _).mono (by simpa using Bool.toNat_le_toNat (pass z))
/-- **The counts of the game.** -/
theorem tallied {c : Tally} (h : ∀ w, KeyedCalls (P w) c) : let A : V.Game Prop := playBy N (keyedPorts V) fun w => entered (P w)
    Tallied A ⟨0, c.steps, c.steps, c.steps, c.steps⟩ c.raw c.steps ∧ A.Calls Sum.isRight c.fn ∧
      ∀ o, A.Calls (fun | .inl (.inl (.inl y)) => V.O.mark o y | _ => false) (if o then c.e else c.d) := by
  refine ⟨⟨⟨calls_keys N (fun w => Calls.none _ 0) ?_ ?_ ?_ ?_ ?_, calls_keys N (fun w => (h w).steps) ?_ ?_ ?_ ?_ ?_,
    calls_keys N (fun w => (h w).steps) ?_ ?_ ?_ ?_ ?_, calls_keys N (fun w => (h w).steps) ?_ ?_ ?_ ?_ ?_,
    few_of_calls (o := fun | .inl (.inr (.run (.start ..))) => true | _ => false) ?_ (calls_keys N (fun w => (h w).steps) ?_ ?_ ?_ ?_ ?_)⟩,
    calls_keys N (fun w => (h w).raw) ?_ ?_ ?_ ?_ ?_, calls_keys N (fun w => (h w).steps) ?_ ?_ ?_ ?_ ?_⟩,
    calls_keys N (fun w => (h w).fn) ?_ ?_ ?_ ?_ ?_, fun o => calls_keys N (fun w => (h w).setup o) ?_ ?_ ?_ ?_ ?_⟩
  all_goals first
    | exact fun _ _ _ _ => rfl | exact fun _ _ => rfl | exact fun _ _ _ => rfl | (intro _ e; cases e; done) | (intro _ _ e; cases e; done)
    | (rintro ((_ | _) | _ | _ | _ | _ | _ | _ | _ | _) e <;> first | exact e | rfl)
    | (rintro ((_ | c | _ | _ | _ | _ | _) | _) a e <;> first | rfl | (cases c <;> first | rfl | cases e))
end Game

variable (X : F.Rules C C') (u v w : ℕ)
/-- The price of a move of the adversary of the functionality. -/
def onRun : Bytes ⊕ F.Turn C C' (F.setting C C').Adv → ℕ
  | .inl _ => u | .inr (.hash _) => v | .inr (.engine _) | .inr (.draw _) | .inr (.fix _) => 0
  | .inr (.start ..) | .inr (.read _) | .inr (.collect ..) => 2 * F.most * w | _ => w
theorem costs_translate {P : F.RunPlayer C C' α} {n} (h : Costs (onRun u v w) P n) : Costs (onWire u v w) (translate X P) n := by
  refine Costs.map (costs_aside _ (Costs.serve ?_ h _))
  rintro (z | z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | x | z) s
  · exact Costs.map (Costs.call le_rfl)
  all_goals simp only [Copy.move, onRun]
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite trivial ((costs_ideal ..).bind (fun _ => Costs.pure _ 0) (by omega))
  · trivial
  · exact Costs.ite (costs_touch ..).map trivial
  · exact Costs.ite trivial (costs_inner ..).map
  · refine Costs.ite ((costs_inner u v w _ 0).bind (b := 2 * F.most * w) (fun r => ?_) (by omega)) trivial
    split
    exacts [(costs_touch ..).map, trivial]
  · split
    · exact ((costs_forM (fun _ => costs_ideal ..) _).le (Nat.mul_le_mul_right _ (length_items ..))).map
    · trivial
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.map (Costs.call le_rfl)
  · exact Costs.ite (Costs.map (Costs.call le_rfl)) trivial
  · cases z
    case fix => trivial
    all_goals exact (costs_inner ..).map
/-- The price of a move of the adversary on keys. -/
def onKeyed : Bytes ⊕ {x : F.Turn C C' V.Post // x.Stays} → ℕ
  | .inl _ => u | .inr ⟨.hash _, _⟩ => v | .inr ⟨.start .., _⟩ | .inr ⟨.collect .., _⟩ => 2 * (2 * F.most * w) | .inr ⟨.engine (.fn _), _⟩ | .inr ⟨.engine (.clock ..), _⟩ => 2 * F.most * w
  | .inr ⟨.engine _, _⟩ | .inr ⟨.draw _, _⟩ => 0 | _ => w
theorem costs_carried {P : KeyedPlayer V α} {n} (h : Costs (onKeyed u v w) P n) : Costs (onRun u v w) (carried X P) n := by
  refine fun k _ t _ => costs_aside _ (Costs.map (Costs.serve ?_ h _))
  have out {β : Type} {x : F.RunPlayer C C' β} {m} (e : Costs (onRun u v w) x m) : Costs (Sum.elim (onRun u v w) fun _ : Opened.Own V.Y V.P => 0)
      (x.via fun z => call (R := Two _ Opened.Own.Ans) (.inl z)) m := Costs.via (fun _ => Costs.call le_rfl) e
  have mv (l) : Costs (onRun u v w) (moves k l) (items (2 * F.most * w) l) := by
    rcases l with ((_ | _ | _ | _ | _ | _) | _) | _ | _ <;> first | trivial | exact Costs.call le_rfl | exact Costs.map (Costs.call le_rfl)
  have layer (c s) := Costs.via (c' := Sum.elim (onRun u v w) fun _ : Opened.Own V.Y V.P => 0) (g := fun
      | .inl l => (moves k l).via fun z => call (R := Two _ Opened.Own.Ans) (.inl z) | .inr z => call (R := Two _ Opened.Own.Ans) (.inr z))
    (by rintro (l | z); exacts [out (mv l), Costs.call le_rfl]) (costs_host V X.profile matching t.1 t.2.1 (2 * F.most * w) c s)
  rintro (z | ⟨z | _ | _ | _ | j | ⟨j, x⟩ | _ | _ | _ | _ | z, hx⟩) s <;> try exact hx.elim
  case inr.draw | inr.start => exact layer _ s
  case inr.engine => cases z <;> exact layer _ s
  case inr.collect => exact Costs.map (out (Costs.call (by simp only [onRun, onKeyed]; omega)))
  all_goals exact Costs.map (out (Costs.call le_rfl))
end Carry

theorem specifiedCalls : SpecifiedCalls := fun p F C C' X V _ P c hP => by
  have k (u v w) : Costs (Swap.onWire u v w) (translate X (carried X P)) (u * c.h + v * c.h' + w * c.moves + 2 * (2 * F.most * w) * c.items + 2 * F.most * w * c.fn) :=
    Carry.costs_translate X u v w (Carry.costs_carried X u v w
      (((((((Costs.of_calls hP.h).times u).add ((Costs.of_calls hP.h').times v)).add ((Costs.of_calls hP.moves).times w)).add
        ((Costs.of_calls hP.items).times _)).add ((Costs.of_calls hP.fn).times _)).mono
        (by rintro (z | ⟨z | _ | _ | _ | _ | _ | _ | _ | _ | _ | z, hx⟩) <;> first | exact hx.elim | (cases z <;> simp [Carry.onKeyed] <;> omega) | simp [Carry.onKeyed]) le_rfl))
  refine ⟨costs_iff.1 ((k 1 0 0).mono ?_ (by simp)), costs_iff.1 ((k 0 1 0).mono ?_ (by simp)), costs_iff.1 ((k 0 0 1).mono ?_ (le_of_eq (by rw [relayed]; ring)))⟩
  all_goals rintro (z | z | _ | _ | _) <;> simp [Swap.onWire]

end MoulinTables.Two.Run
