import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.LinksStage
import Graupel.Adaptive.Keygen.Proof.Rounds.Hides
import Graupel.Adaptive.Keygen.Proof.Step
import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Base
/-! # The cell of h and the game that holds the move apart: single calls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry.Link
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Common.Channels (Cp)
open Moulin.Engine (Crs Trapdoor FirstDraws)
open Graupel.Keygen.Whole (Padded Halves Public Stream honest)
open Net (Seat Base World)
open Wire (Spare Notes note)
open Rounds (Joint Calm)
open Back.Gather (Low low)
variable {T N : ℕ} {J : Joint N} (loads : Table → Prop) {E : Evaluator} {F : Primitives E} (U : Back.Under T N F) (P : Public)
  (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded) (e : Spare) (y : Tapes) (h : Seat N) (s : Crs (Base N)) (π : Trapdoor (Base N))

variable (J) in
abbrev Sheet := Notes J.late × Low U
variable (J) in
abbrev Left := Porch J h × Stage J.late × Sheet J U
variable (J) in
abbrev Right := (Deck J × Prop) × Sheet J U
abbrev left (C : Finset Party) := under (under (sheets U) (owned (Λ := J.late) h.party loads P d b o e y)) (porch T J F h true s π C)
abbrev right := under (sheets U) (decked (J := J) loads P d b o e y h s π)
/-- The first draws of h, the move, and whether no reading was short. -/
abbrev Mark (N : ℕ) := List (Option (FirstDraws (Base N))) × Option Keygen.Whole.Held × Bool
variable {U} in
/-- The two sides agree but for the rows of h and the move. C has fallen, the parties of W wait, and x holds the marks. -/
structure Alike (C : Finset Party) (W : Party → Prop) (x : Mark N) (a : Left J U h) (v : Right J U) : Prop where
  toss : a.1.1 = Rounds.carried J h v.1.1.1 ∧ Rounds.Firm v.1.1.1
  tags : a.1.2.1 = v.1.1.2.1
  firsts : a.1.2.2.1 = v.1.1.2.2.1
  sheet : a.2.2 = v.2
  fine : ¬ v.1.2
  stage : ∃ H, v.1.1.2.2.2.2 = moved a.2.1 H x.2.1 ∧ ∀ j, j ≠ h.party ∨ a.2.1.desk.named →
    H j + (if j = h.party then x.2.1.getD 0 else 0) = (a.2.1.desk.seats j).held
  still : a.2.1.move = none
  fallen : a.2.1.desk.fallen = C
  below : U.fallen a.2.2.2.2 = C
  waits : ∀ i, W i → (a.2.1.desk.seats i).round = 21
  named : a.2.1.desk.named = false ↔ W h.party
  marks : v.1.1.2.2.1 h = x.1 ∧ v.1.1.2.2.2.1 = x.2.2
variable {loads U P d b o e y h s π} {C : Finset Party} {W : Party → Prop} {x : Mark N}
/-- A toss or a tag. -/
def Aside : Calls T F J → Prop | .inr (.inl _) => True | _ => False
theorem aside_step (z : Calls T F J) (a : Left J U h) (v : Right J U) (m : Aside z) (r : Alike h C W x a v) :
    Cp (fun q q' => q.1 = q'.1 ∧ Alike h C W x q.2 q'.2) (left loads U P d b o e y h s π C z a) (right loads U P d b o e y h s π z v) := by
  obtain ⟨⟨t, g, f, n⟩, a⟩ := a
  obtain ⟨⟨⟨t', g', f', n'⟩, k⟩, v⟩ := v
  rcases z with z | (z | z) | z <;> try exact m.elim
  · have one : t = Rounds.carried J h t' := r.toss.1
    subst one
    simp only [under, porch, decked, deck, lawWith_map, lawWith_sample, PMF.map_comp, ← Rounds.host_carried z t' r.toss.2]
    exact Cp.maps _ fun w q => ⟨rfl, { r with toss := ⟨rfl, Rounds.host_firm z r.toss.2 w q⟩ }⟩
  · have one : g = g' := r.tags
    subst one
    simp only [under, porch, decked, deck]
    cases g z
    · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]
      exact Cp.maps _ fun w _ => ⟨rfl, { r with tags := rfl }⟩
    · simp only [Option.elim_some, lawWith_map, lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, r⟩
theorem left_late (z : Wire.Call J.late T N F) (n : ∀ j w, z ≠ .seat j w) (a : Left J U h) : left loads U P d b o e y h s π C (.inl z) a =
    (lawWith (sheets U) (owned h.party loads P d b o e y (.inl z) a.2.1) a.2.2).map fun r => (r.1.1, a.1, r.1.2, r.2) := by
  have one : porch T J F h true s π C (.inl z) a.1 = (·, a.1) <$> call (R := Asked.Ans) (.inl z) := by
    cases z <;> first | rfl | exact (n _ _ rfl).elim
  rw [left, under, one, lawWith_map, lawWith_call, under, PMF.map_comp, PMF.map_comp]; rfl
theorem right_late (z : Wire.Call J.late T N F) (t g f l u k) (v : Sheet J U) :
    right loads U P d b o e y h s π (.inl z) (((t, g, f, l, u), k), v) = (lawWith (sheets U) (holding loads P d b o e y h.party z u) v).map
      fun r => (r.1.1, ((t, g, f, l, r.1.2), k ∨ Early (.inl z) u), r.2) := by
  rw [right, under, decked, lawWith_map, PMF.map_comp]; rfl
/-- A call of the later rounds other than a fall or a seat. -/
theorem late_step {z : Wire.Call J.late T N F} (nf : ∀ i, z ≠ .fall i) (ns : ∀ j w, z ≠ .seat j w) (a : Left J U h) (v : Right J U)
    (r : Alike h C W x a v) : Cp (fun q q' => q.1 = q'.1 ∧ Alike h C W x q.2 q'.2)
      (left loads U P d b o e y h s π C (.inl z) a) (right loads U P d b o e y h s π (.inl z) v) := by
  obtain ⟨p, u, n⟩ := a
  obtain ⟨⟨⟨t', g', f', l', u'⟩, k⟩, n'⟩ := v
  obtain ⟨H, one, held⟩ := r.stage
  have two : n = n' := r.sheet
  dsimp only at one held
  subst one two
  have fine : ¬ (k ∨ Early (.inl z) (moved u H x.2.1)) := fun q => q.elim r.fine fun ⟨_, _, q, _⟩ => ns _ _ (Sum.inl.inj q)
  rw [left_late _ ns, right_late]
  have plain (q : Lower J.late T N F (z.Ans J.late T N F)) (c : Still q) (e₁ : owned h.party loads P d b o e y (.inl z) u = (·, u) <$> q)
      (e₂ : holding loads P d b o e y h.party z (moved u H x.2.1) = (·, moved u H x.2.1) <$> q) :
      Cp (fun q q' => q.1 = q'.1 ∧ Alike h C W x q.2 q'.2)
        ((lawWith (sheets U) (owned h.party loads P d b o e y (.inl z) u) n).map fun r => (r.1.1, p, r.1.2, r.2))
        ((lawWith (sheets U) (holding loads P d b o e y h.party z (moved u H x.2.1)) n).map
          fun r => (r.1.1, ((t', g', f', l', r.1.2), k ∨ Early (.inl z) (moved u H x.2.1)), r.2)) := by
    rw [e₁, e₂, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    exact Cp.maps _ fun w m => ⟨rfl, { r with
      sheet := rfl, fine := fine, stage := ⟨H, rfl, held⟩, below := (still_fallen c n w m).trans r.below }⟩
  rcases z with z | z | z | ⟨i, z⟩ | i | z | ⟨j, z⟩
  · refine plain _ ?_ rfl rfl
    split_ifs with q
    exacts [⟨fun i m => by cases m; exact q, fun _ => trivial⟩, trivial]
  · exact plain _ (still_relay _) rfl rfl
  · exact plain _ (still_note _) rfl rfl
  · by_cases q : i ∉ honest N u.desk.fallen
    · exact plain (pure none) trivial (if_pos q) (if_pos q)
    by_cases w : (u.desk.seats i).round = 21
    · exact plain (pure none) trivial ((if_neg q).trans (ordered_waits w ..)) ((if_neg q).trans (ordered_waits (by exact w) ..))
    have same : H i + (if i = h.party then Option.getD x.2.1 0 else 0) = (u.desk.seats i).held + if i = h.party then u.move.getD 0 else 0 := by
      rw [held i (by_contra fun m => w (by
        obtain ⟨m₁, m₂⟩ := not_or.1 m
        exact not_not.1 m₁ ▸ r.waits _ (r.named.1 (Bool.eq_false_iff.2 m₂)))), show u.move = none from r.still, Option.getD_none, ite_self, add_zero]
    rw [show owned h.party loads P d b o e y (.inl (.order i z)) u = _ from if_neg q,
      show holding loads P d b o e y h.party (.order i z) (moved u H x.2.1) = _ from (if_neg q).trans (ordered_moved same z), lawWith_map, PMF.map_comp]
    refine Cp.maps _ fun c m => ?_
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := lawWith_leaves (ordered_keeps ..) _ c m
    exact ⟨rfl, { r with
      sheet := rfl, fine := fine, stage := ⟨H, rfl, fun j n => (held j (a₂ ▸ n)).trans (a₄ j).symm⟩, still := a₁.trans r.still
      fallen := a₃.trans r.fallen, below := (still_fallen (still_ordered ..) n c m).trans r.below
      waits := fun j n => (congrArg _ (a₅ j (by rintro rfl; exact w (r.waits _ n)))).trans (r.waits j n), named := a₂ ▸ r.named }⟩
  · exact (nf _ rfl).elim
  · by_cases q : Wire.Shown u.desk.fallen z
    · exact plain (some <$> note (.read (.inr z))) (.map (still_note _) fun _ => trivial) (if_pos q) (if_pos q)
    · exact plain (pure none) trivial (if_neg q) (if_neg q)
  · exact (ns _ _ rfl).elim
/-- A fall. The fall of h is refused on both sides, unless the host below serves it. -/
theorem fall_step (i : Party) (a : Left J U h) (v : Right J U) (r : Alike h C W x a v) :
    Cp (fun q q' => i = h.party ∧ #C + 1 < T ∨ q.1 = q'.1 ∧ (q.1.isSome → i ≠ h.party) ∧ Alike h (if q.1.isSome then insert i C else C) W x q.2 q'.2)
      (left loads U P d b o e y h s π C (.inl (.fall i)) a) (right loads U P d b o e y h s π (.inl (.fall i)) v) := by
  by_cases lost : i = h.party ∧ #C + 1 < T
  · exact fun G G' _ le => by
      rw [one_mul, add_zero]
      exact (mean_const ..).symm.trans_le (mean_mono _ fun w _ => mean_le _ fun z _ => le z w (.inl lost))
  obtain ⟨p, u, n⟩ := a
  obtain ⟨⟨⟨t', g', f', l', u'⟩, k⟩, n'⟩ := v
  obtain ⟨H, one, held⟩ := r.stage
  have two : n = n' := r.sheet
  dsimp only at one held
  subst one two
  have fine : ¬ (k ∨ Early (T := T) (F := F) (.inl (.fall i)) (moved u H x.2.1)) := fun q => q.elim r.fine fun ⟨_, _, q, _⟩ => by cases q
  have stay {l} (q : U.fallen l = C) : Alike h C W x (p, u, n.1, n.2.1, l)
      (((t', g', f', l', moved u H x.2.1), k ∨ Early (T := T) (F := F) (.inl (.fall i)) (moved u H x.2.1)), n.1, n.2.1, l) :=
    { r with sheet := rfl, fine := fine, stage := ⟨H, rfl, held⟩, below := q }
  have no {z : Prop} (m : false = true) : z := (Bool.false_ne_true m).elim
  rw [left_late (.fall i) (fun _ _ m => by cases m), right_late, holding_fall]
  refine Coupled.map ?_
  dsimp only
  by_cases q : i = h.party
  · rw [show owned h.party loads P d b o e y (.inl (.fall i)) u = _ from if_pos q]
    split_ifs
    · exact Coupled.pure (Or.inr ⟨rfl, no, stay r.below⟩)
    rw [lawWith_seq, law_lower, Back.Gather.law_pass, U.refuses i _ fun m => lost ⟨q, r.below ▸ m.2⟩, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
    exact Coupled.pure (Or.inr ⟨rfl, no, stay r.below⟩)
  rw [show owned h.party loads P d b o e y (.inl (.fall i)) u = holding loads P d b o e y h.party (.fall i) u from if_neg q, holding_fall]
  split_ifs
  · exact Coupled.pure (Or.inr ⟨rfl, no, stay r.below⟩)
  rw [lawWith_seq, lawWith_seq, law_lower, Back.Gather.law_pass, PMF.bind_map, PMF.bind_map, PMF.bind_map, PMF.bind_map]
  refine Keygen.Whole.Mirror.bind_same _ fun ⟨w, l⟩ m => ?_
  obtain ⟨-, fell⟩ := U.falls i _ _ m
  rcases w with _ | w
  · exact Coupled.pure (Or.inr ⟨rfl, no, stay (fell.trans r.below)⟩)
  show Cp _ (lawWith _ (felled e u i w) (n.1, n.2.1, l)) (lawWith _ (felled e (moved u H x.2.1) i w) (n.1, n.2.1, l))
  unfold felled
  dsimp only
  rw [lawWith_map, lawWith_map]
  have rows := held i (.inl q)
  rw [if_neg q, add_zero] at rows
  exact Cp.maps _ fun c m => Or.inr ⟨congrArg (fun z => some ({ u.desk.seats i with held := z }, _)) rows.symm, fun _ => q, { r with
    sheet := rfl, fine := fine, stage := ⟨H, rfl, held⟩, fallen := congrArg (insert i) r.fallen
    below := (still_fallen (still_shows ..) _ c m).trans (fell.trans (congrArg (insert i) r.below)) }⟩
end Graupel.Adaptive.Keygen.RoundsBack.Carry.Link
