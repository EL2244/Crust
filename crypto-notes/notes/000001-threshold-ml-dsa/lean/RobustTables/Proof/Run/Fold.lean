import RobustTables.Proof.Run.FoldKeeps

/-! # The run for `u`: both games are the inner game of one caller -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
namespace Fold
variable {β α : Type} {U : Sets p.Party p.f} {N : ℕ} {key : Key} {g : Base X β} {s : X.State} {br : Prop} {P : Pub Y C}
abbrev All (Y : X.Course) (C : Finset p.Party) (β : Type) := ((X.State × β) × Prop) × Pub Y C × Priv Y C

/-! ## True values -/
theorem Inv.agree (h : Inv key s br P) : Agree id s.1 s.1 (trueUnder key s.2.2) P :=
  ⟨rfl, rfl, fun j b k => h.kept.crew j b (.inr k), fun b o e => ⟨(h.held b o e).1.symm, fun a ha =>
    ⟨((h.held b o e).2 a ha).2.1, ((h.held b o e).2 a ha).2.2, by simp only [Front.at', ((h.held b o e).2 a ha).1, Option.getD_some]⟩⟩⟩
def trueOf (a : All Y C β) : (X.State × Y.Track × Prop) × β × Tools Y C := ((a.1.1.1, track a.2.1 a.2.2, a.1.2), a.1.1.2, tools a.2.1 a.2.2)

theorem true_step (hR : Reads Y C U) (x : Y.Calls C) (a : All Y C β) (h : Inv key a.1.1.1 a.1.2 a.2.1) (ψ) :
    mean (under (machine g) (Course.host U N key) x (trueOf a)) ψ = mean (whole U id key N g x a) fun r => ψ (r.1, trueOf r.2) := by
  obtain ⟨⟨⟨s, t⟩, br⟩, P, S⟩ := a
  rcases x with z | x | x
  · rw [whole_hash]
    simp only [under, Course.host, trueOf, mean_map, mean_lawWith_map, law_lift, lawWith_call]
  · rcases moved_cases Y x with ⟨j, b, K, rfl⟩ | ⟨y, f, -, e⟩
    · rw [whole_pass]
      simp only [under, Course.host, trueOf, moved, mean_map, mean_lawWith_map, mean_lawWith_pure]
    · rw [whole_move (e := e)]
      simp only [under, Course.host, trueOf, e, mean_map, mean_lawWith_map, law_lift]
  · rw [whole_turn]
    simp only [under, Course.host, trueOf, mean_map, mean_lawWith_seq]
    refine (running_mean g S hR h.agree x t _).trans (mean_congr _ fun r _ => ?_)
    rcases r with ⟨⟨r, _ | y⟩, w⟩
    · exact mean_pure _ _
    · simp only [Option.elim, mean_lawWith_map, law_lift, mean_map]

/-! ## The values of the simulator -/
theorem Inv.agree_blank (h : Inv key s br P) : Agree blank s.1 (noteOf s).front ⟨0, 0, -(noteOf s).e⟩ P :=
  ⟨rfl, rfl, fun j b k => h.kept.crew j b (.inr k), fun b o e => ⟨rfl, fun a ha =>
    ⟨rfl, congrArg Neg.neg (h.reply e ha), by simp only [Front.at', ((h.held b o e).2 a ha).1, Option.getD_some]⟩⟩⟩
def blankOf (a : All Y C β) : (Notebook X × Y.Track) × (X.State × β) × Tools Y C := ((noteOf a.1.1.1, track a.2.1 a.2.2), a.1.1, tools a.2.1 a.2.2)
variable (C U N key g) in
/-- The holders over their oracles, as one host. -/
def holders : (x : Bytes ⊕ X.Move) → X.State × β → PMF (Two (fun _ => Out) Firm.Move.Reply x × X.State × β) := under g fun
  | .inl z, s => (·, s) <$> lift (lift (call (R := Two (fun _ => Out) Table.Val) (.inl z))) | .inr x, s => Firm.move C U.1 N key x s

theorem blank_step (hN : Noted X C) (hR : Reads Y C U) (x : Y.Calls C) (a : All Y C β) (h : Inv key a.1.1.1 a.1.2 a.2.1) (ψ) :
    mean (under (machine (holders C U N key g)) (Course.feigned U) x (blankOf a)) ψ = mean (whole U blank key N g x a) fun r => ψ (r.1, blankOf r.2) := by
  obtain ⟨⟨⟨s, t⟩, br⟩, P, S⟩ := a
  have play (y : X.Move) := (hN β g U.1 N key).2 y s t h.kept
  rcases x with z | x | x
  · rw [whole_hash]
    simp only [under, Course.feigned, blankOf, mean_map, mean_lawWith_map, law_lift, lawWith_call, holders, lift, via_call, machine]
  · rcases moved_cases Y x with ⟨j, b, K, rfl⟩ | ⟨y, f, -, e⟩
    · rw [whole_pass]
      simp only [under, Course.feigned, blankOf, moved, mean_map, mean_lawWith_map, mean_lawWith_pure]
    · rw [whole_move (e := e)]
      simp only [under, Course.feigned, blankOf, e, mean_map, mean_lawWith_map, law_lift, lawWith_call, holders]
      exact mean_congr _ fun q hq => by rw [(play y q hq).2.2]
  · rw [whole_turn]
    simp only [under, Course.feigned, blankOf, mean_map, mean_lawWith_seq]
    refine (running_mean (holders C U N key g) S hR h.agree_blank x (s, t) _).trans (mean_congr _ fun r _ => ?_)
    rcases r with ⟨⟨r, _ | y⟩, w⟩
    · exact mean_pure _ _
    · simp only [Option.elim, mean_lawWith_map, law_lift, mean_map, lawWith_call, holders, under]
      exact mean_congr _ fun q hq => by rw [(play (.pass y.1 y.2.1 y.2.2.first.2) q hq).2.2]

theorem noteOf_start : noteOf (({}, {}, {}) : X.State) = {} := by
  simp only [noteOf, ne_eq, not_true_eq_false]; rfl
end Fold
open Fold
variable {U : Sets p.Party p.f}

theorem foldTrue_of (hN : Noted X C) (hR : Reads Y C U) : FoldTrue Y C U := fun β α N key g P t F _ => by
  have start := inv_start (Y := Y) (key := key) hN g U.1
  rw [mean_lawWith_serve, caller, mean_lawWith_serve]
  refine (mean_abs (h := whole U id key N g) trueOf (Inv := fun a => Inv key a.1.1.1 a.1.2 a.2.1) (whole_keeps hN) (true_step hR) P
    (s := (((({}, {}, {}), t), False), {}, {})) start _).le.trans (mean_mono _ fun r hr => ?_)
  have k := lawWith_inv (Inv := fun a : All Y C β => Inv key a.1.1.1 a.1.2 a.2.1) (whole_keeps hN) P
    (s := (((({}, {}, {}), t), False), {}, {})) start r hr
  by_cases c : r.2.2.2.Foul ∨ r.2.2.1.Broken
  · rw [if_pos c]
    split
    · exact le_rfl
    · apply_assumption
  · rw [if_neg c, if_neg fun q => c (q.imp id k.broken)]
    exact le_rfl

theorem foldBlank_of (hN : Noted X C) (hR : Reads Y C U) (hD : DrawnLaw Y C) : FoldBlank Y C U := fun β α N key g P t => ext_mean fun φ => by
  have start := inv_start (Y := Y) (key := key) hN g U.1
  have e := mean_abs (h := whole U blank key N g) blankOf (Inv := fun a => Inv key a.1.1.1 a.1.2 a.2.1) (whole_keeps hN) (blank_step hN hR) P
    (s := (((({}, {}, {}), t), False), {}, {})) start fun r => φ (r.1, r.2.2.1)
  rw [mean_map, mean_map, caller, mean_lawWith_serve, Firm.played, mean_lawWith_serve, unrun, mean_lawWith_map, hD, mean_map, mean_lawWith_serve]
  refine e.symm.trans ?_
  simp only [blankOf, noteOf_start]
  rfl

end RobustTables.Run
