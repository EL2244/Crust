import MoulinMajority.Sealed.Adaptive.Late.Witness
import MoulinMajority.Sealed.Adaptive.Late.Proof.Sane
import MoulinMajority.Adaptive.Witness.SameGame
import MoulinMajority.Adaptive.Witness.Won
/-! # The two games agree where no late name is given -/
noncomputable section
namespace MoulinMajority.Adaptive.Late
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Adaptive.Witness (script)
variable {G : Setup} {α : Type} {x : Act G} {z : Stand G}

theorem late_of_early (h : x.Early z) : z.late x = z := by
  let _ := Bad.of z.fallen
  rcases x with (_ | ⟨c, r, p⟩ | _ | _ | _) | _ <;> try rfl
  have : z.w.runs.modify c (·.rename Task.plan p.named) = z.w.runs := by
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_modify]
    rcases e : z.w.runs[n]? with _ | a
    · rfl
    by_cases k : c = n
    swap; · simp [k]
    subst k
    simp only [Option.map_eq_map, Option.map_some, if_true, PrepRun.rename]
    split_ifs with u
    swap; · rfl
    rw [h a e u.1 u.2.2]; obtain ⟨_, _, _, l, _, _⟩ := a
    cases l <;> simp
  simp only [Stand.late, World.late, this]
theorem early_of_none (h : z.falls = []) : x.Early z := by
  rcases x with (_ | ⟨c, r, p⟩ | _ | _ | _) | _ <;> try trivial
  exact fun a _ _ _ => funext fun j => if_neg (by simp [Stand.fallen, h])
theorem sameWhenEarly : SameWhenEarly := fun _ _ _ =>
  ⟨fun h => ⟨by rw [Stand.answerLate, late_of_early h], fun _ => by simp only [simulatorFallsLate, late_of_early h]⟩, early_of_none⟩
theorem serve_early : ∀ (A : Prog (Act G) Act.Reply α) (z : Stand G), EarlyOn A z → A.serve Stand.answerLate z = A.serve Stand.answer z
  | .ret _, _, _ => rfl
  | .draw p k, z, h => congrArg (Prog.draw p) (funext fun b => serve_early _ _ (h b))
  | .ask x k, z, h => by
    show (Stand.answerLate x z >>= fun r => (k r.1).serve _ r.2) = (Stand.answer x z >>= fun r => (k r.1).serve _ r.2)
    rw [Stand.answerLate, late_of_early h.1]
    exact Witness.bind_congr_leaves (fun r hr => serve_early _ _ hr) h.2
theorem sameGame : SameGame := by
  intro G α last A h
  rw [Hop.chance_eq, Hop.chance_eq]
  refine congrArg (fun p => (lazy Ora.law p (fun _ => none) true).toReal) ?_
  simp only [Game.play, gameFalls, gameFallsLate, Game.on, Hop.raise_lower, Hop.play]
  show ((A ()).serve Stand.answerLate .init >>= _) = ((A ()).serve Stand.answer .init >>= _)
  rw [serve_early _ _ h]
theorem path_sane (fit : G.Fit) {g xs} {z z' : Stand G} (h : Path g z xs z') (hz : z.Sane) : z'.Sane := by
  induction h with
  | nil => exact hz
  | cons x z r y _ _ m _ ih =>
    exact ih (realHost_sane g x fit (z := (z.late x, ())) (late_sane' hz) (r, y, ()) ((PMF.mem_support_map_iff _ _ _).2 ⟨(r, y), m, rfl⟩))
theorem dealIsExact : DealIsExact := fun _ _ _ _ fit h => (path_sane fit h Stand.sane_init).seen
theorem early_falls (o : α) : ∀ (l : List (Party G)) (z : Stand G), EarlyOn (script o (l.map .fall)) z
  | [], _ => trivial
  | _ :: l, _ => ⟨trivial, early_falls o l _⟩
theorem early_script (o : α) (l : List (Party G)) : ∀ (xs : List (Move G)) (z : Stand G), z.falls = [] → EarlyOn (script o (xs.map .move ++ l.map .fall)) z
  | [], z, _ => early_falls o l z
  | x :: xs, z, e => ⟨early_of_none e, Witness.Won.leaves_mono (fun r hr => early_script o l xs r.2 (hr.trans e)) _ (Witness.Won.move_falls x z)⟩
theorem canBeWon : CanBeWon := by
  obtain ⟨xs, l, o, a, b, c⟩ := Witness.Won.can_be_won
  have e := early_script o l xs Stand.init rfl
  exact ⟨xs, l, o, a, by rwa [serve_early _ _ e], by rwa [sameGame _ _ _ _ e]⟩
end MoulinMajority.Adaptive.Late
