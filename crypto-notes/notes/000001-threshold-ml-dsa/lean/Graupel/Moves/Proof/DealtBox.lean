import Graupel.Moves.Proof.DealtTied
/-! # Shares of the secret are shares of 0 to each caller of the box of resharing -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common
open Graupel.Tamper (away)
open Views (replies)
variable {L : Line}

theorem Ends.Tied.replies {E : Ends L} {l p s s'} (h : E.Tied l p s s') : replies (Deal.step E.P' E.U' E.x none) l (p.1, p.2, s) =
    replies (Deal.step E.P E.U 0 (some (E.x, E.V))) l (p.1, p.2, s') := by
  induction l generalizing p s s' with
  | nil => simp only [Views.replies]
  | cons y l ih => simp only [Views.replies, Deal.step, Prod.mk.eta, h.step.1, ih h.step.2]
theorem matched (z : Sums.Sized L) (x : RQ) : Matched L x := fun l => by
  let e := (run l (none, .start)).2
  let O n := heads n (ask e n) l (none, .start)
  let E W P P' : Ends L := ⟨x, e, O, W, P, P'⟩
  have H W P P' : (E W P P').Ahead l (none, .start) :=
    ⟨z, sound_start z, rfl, fun _ => heads_spec.1, fun _ j u => (mem_sdiff.1 (heads_spec.2 j u)).1⟩
  obtain ⟨c, hc⟩ := start_away ((H 0 0 0).few 0) x
  refine ⟨c, fun W y => signed (L.t (ask e y.1).new) y.2.2 ((E W 0 0).lack l (none, .start) y.1 y.2.1 y.2.2), source e O,
    source_inj fun _ => heads_spec.1, fun a P W => Ends.Tied.replies (E := E W P _) (p := (none, .start))
      ⟨H .., rfl, rfl, fun m => ?_, fun n => ⟨fun j k => congrArg₂ (· + ·) (add_zero (P (n, j, k))).symm rfl, nofun, fun _ => ⟨rfl, rfl⟩, nofun,
        fun _ _ u => (notMem_empty _ u).elim, fun _ _ _ => rfl⟩⟩⟩
  by_cases o : m.1 = 0
  · exact .inl (by simp only [Stock.start, o, if_true]; exact hc a m.2)
  · exact .inr ⟨nofun, o, by simp only [Stock.start, if_neg o]⟩
/-- The box on shares of the secret gives each caller no larger chance than the box on shares of 0. -/
theorem dealt : Sums.Box.Dealt := fun _ x B z => chance_of_matched (matched z x) B
end Graupel.Reshare.Moves.Deal
