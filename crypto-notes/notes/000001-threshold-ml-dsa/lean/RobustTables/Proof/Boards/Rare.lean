import RobustTables.Proof.Boards.Defs
import MoulinTables.Proof.Wire.Locks.Rare

/-! # The chance that a guess at a key is true, with tests on keys -/
noncomputable section
namespace RobustTables.Boards
open Common Common.KeyOnly MoulinTables MoulinTables.Wire MoulinTables.Wire.Locks Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (Reads blur_test lazy_or lazy_congr)
open scoped ENNReal
namespace Rarely
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {ε : ℝ} {B : Board X.R} {S : Side X.R}

variable (C') in
/-- Code on cells for the calls of a board, with tests beside it. -/
def beside (k : (x : Post X.R) → Board X.R × Side X.R → Code X.R (x.Reply × Board X.R × Side X.R)) :
    (x : Post' X) → Board X.R × Side X.R → Code X.R (x.Reply × Board X.R × Side X.R)
  | .inl x, s => k x s
  | .inr y, s => (fun r => (r.1, s.1, r.2)) <$> probeCells C' y s.2
theorem blur_beside {k k' : (x : Post X.R) → Board X.R × Side X.R → Code X.R (x.Reply × Board X.R × Side X.R)}
    (e : ∀ x s, Blur (Cell.law X.R) (k x s) (k' x s)) (x : Post' X) (s : Board X.R × Side X.R) :
    Blur (Cell.law X.R) (beside C' k x s) (beside C' k' x s) := by
  cases x with
  | inl x => exact e x s
  | inr y => exact .refl _

/-- A test reads open keys alone, and logs at most one guess at a key that is not open. -/
theorem probe_reads (y : Probe X) (S : Side X.R) :
    Reads (Seen S.opened) (probeCells C' y S) ∧ Leaves (fun r => Grows S r.2) (probeCells C' y S) := by
  unfold probeCells
  split_ifs
  · exact ⟨trivial, rfl, .inl rfl⟩
  split
  · rename_i g e
    exact ⟨trivial, rfl, .inr ⟨g, by simpa using List.find?_some e, rfl⟩⟩
  · rename_i e
    exact ⟨(reads_allTrue fun g hg => by simpa using List.find?_eq_none.1 e g hg).map _,
      leaves_bind (leaves_all _) fun _ _ => ⟨rfl, .inl rfl⟩⟩
theorem probe_other (h : Inv C B S.opened) (y : Probe X) : Other C B S ((fun r => (r.1, B, r.2)) <$> probeCells C' y S) :=
  .of_reads h id (probe_reads y S).1 (probe_reads y S).2

theorem blind_sim' (F : Fine (R := X.R) C C' ε) : MoulinCores.Sim (BlindRel (R := X.R) C C')
    (under (ro (Cell.law X.R)) (beside C' (lean C C' .read))) (under (ro (Cell.law X.R)) (beside C' (lean C C' .touch))) := by
  rintro (x | y) s t h
  · exact blind_sim F x s t h
  obtain ⟨⟨B, S⟩, K⟩ := s
  obtain ⟨_, K'⟩ := t
  obtain ⟨rfl, h, e, u⟩ := h
  have o := probe_other (C' := C') h y
  refine Coupled.map ?_
  refine (coupled_and (o.couple K K' fun c hc => e c (not_hidden hc)) (o.post K)).mono
    (fun r r' ⟨⟨c₁, c₂, c₃⟩, i, _, o, m⟩ => ⟨by rw [c₁], by rw [c₁], i, fun z hz => ?_, fun z hz d => ?_⟩) le_rfl le_rfl
  · by_cases x : Seen S.opened z
    · exact c₂ z x
    · exact ((c₃ z x).1.trans (e z hz)).trans (c₃ z x).2.symm
  · obtain ⟨w, I, cw, n⟩ := u z hz (by rwa [o z fun x => not_hidden x hz] at d)
    exact ⟨w, I, m w I cw, n⟩

theorem free_step' (F : Fine (R := X.R) C C' ε) (x : Post' X) (t : (Board X.R × Side X.R) × Cells X.R) (h : Shut C t) :
    (∀ r ∈ (under (ro (Cell.law X.R)) (beside C' (lean C C' .free)) x t).support, Shut C r.2) ∧
    mean (under (ro (Cell.law X.R)) (beside C' (lean C C' .free)) x t) (fun r => risk (r.2.1.2, r.2.2)) ≤
      risk (t.1.2, t.2) + (counted' x).toNat * .ofReal ε := by
  rcases x with x | y
  · exact free_step F x t h
  obtain ⟨⟨B, S⟩, K⟩ := t
  have key : ∀ r ∈ (lawWith (ro (Cell.law X.R)) (beside C' (lean C C' .free) (.inr y) (B, S)) K).support, Shut C (r.1.2, r.2) ∧
      (r.1.2.2.log = S.log ∨ ∃ g, r.2 (.key g.1) = none ∧ r.1.2.2.log = g :: S.log) := fun r hr => by
    obtain ⟨i, g, o, -⟩ := (probe_other (C' := C') h.1 y).post K r hr
    have sh (c) (hc : c ∉ S.opened) : r.2 (.key c) = none :=
      (o _ fun y => y.elim id fun ⟨k, hk, e⟩ => hc (by cases e; exact hk)).trans (h.2 c hc)
    exact ⟨⟨i, fun c hc => sh c (g.1 ▸ hc)⟩, g.2.imp id fun ⟨y, n, l⟩ => ⟨y, sh _ n, l⟩⟩
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (key w hw).1
  rw [under, mean_map, show risk (S, K) = _ from (test_stays (beside C' (lean C C' .free) (.inr y) (B, S)) (anyTrue S.log) K).symm, ← mean_const
    (lawWith (ro (Cell.law X.R)) (beside C' (lean C C' .free) (.inr y) (B, S)) K) ((counted' (.inr y : Post' X)).toNat * ENNReal.ofReal ε),
    ← mean_add]
  refine mean_mono _ fun r hr => ?_
  rcases (key r hr).2 with l | ⟨g, n, l⟩
  · simp only [risk, l]; exact le_self_add
  · simp only [risk, l, counted', Bool.toNat_true, Nat.cast_one, one_mul]
    exact (lazy_or _ _ _).trans ((add_le_add (guess_le F g n) le_rfl).trans_eq (add_comm _ _))
end Rarely
open Rarely

theorem rare' : Rare' := fun p X C C' ε D n F calls => by
  let L (k : (x : Post X.R) → Board X.R × Side X.R → Code X.R (x.Reply × Board X.R × Side X.R)) :=
    mean (lawWith (under (ro (Cell.law X.R)) (beside C' k)) D (({}, {}), fun _ => none)) fun r => risk (r.2.1.2, r.2.2)
  have e₀ : lose₂' C' false (around' (probingO always (lockO C C')) D) = L (full C C') := by
    rw [lose_cells]
    have := lawWith_abs (h := cellHost C' always (lockO C C')) (h' := under (ro (Cell.law X.R)) (beside C' (full C C')))
      (fun s : Board X.R × Side X.R × Cells X.R => ((s.1, s.2.1), s.2.2)) (fun x s => by
        cases x with
        | inl x =>
          rw [cellHost_post]
          simp only [under, beside, full, lawWith_map, PMF.map_comp, lawWith_serve]; rfl
        | inr y =>
          rw [cellHost_probe]
          simp only [under, beside, lawWith_map, PMF.map_comp, comp_def, and_true]) D ({}, {}, fun _ => none)
    simp only [L, ← this, mean_map]
  have e₁ : L (full C C') = L (lean C C' .read) := blur_test (blur_beside (blur_read F)) D _ _ fun r => anyTrue r.2.2.log
  have e₂ : L (lean C C' .read) ≤ L (lean C C' .touch) := by
    have := (blind_sim' F).run D (s := (({}, {}), fun _ => none)) (t := (({}, {}), fun _ => none))
      ⟨rfl, Inv.start, fun _ _ => rfl, fun _ _ d => absurd rfl d⟩
      (fun r => risk (r.2.1.2, r.2.2)) (fun r => risk (r.2.1.2, r.2.2)) (fun _ => PMF.coe_le_one _ _) fun r r' c => by
        rw [risk, risk, ← c.2.1, lazy_congr (reads_anyTrue (C' := C') _) c.2.2.2.1]
    rwa [one_mul, add_zero] at this
  have e₃ : L (lean C C' .touch) = L (lean C C' .free) := blur_test (blur_beside blur_free) D _ _ fun r => anyTrue r.2.2.log
  rw [e₀, e₁]
  refine e₂.trans (e₃.le.trans ?_)
  have := mean_lawWith_le_calls (h := under (ro (Cell.law X.R)) (beside C' (lean C C' .free))) (Ψ := fun t => risk (t.1.2, t.2))
    (Inv := fun _ => Shut C) (c := fun _ => false) (fun x t _ _ i => (free_step' F x t i).1) (fun x t _ _ i => (free_step' F x t i).2) calls
    (Prog.Calls.none D 0).law (s := (({}, {}), fun _ => none)) ⟨Inv.start, fun _ _ => rfl⟩
  refine this.trans_eq ?_
  rw [show risk (({} : Side X.R), fun _ => none) = 0 by simp [risk, anyTrue, MoulinCores.Wire.Locks.lazy_pure], zero_add]

end RobustTables.Boards
