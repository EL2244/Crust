import Graupel.Adaptive.Keygen.Proof.ManyBack.Plan
import Graupel.Adaptive.Keygen.Proof.NetBack.Readings.Widens
/-! # Part (b) for many key generations: the first short reading gives the sum that h reads -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack
open Classical Finset Function Common
open Moulin.Engine (Crs Trapdoor)
open Graupel.Keygen.Whole (Padded Halves Public)
open Net (Seat Base)
open NetBack (Kernel Sane answer_keeps answer_who)
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {n : ℕ} {P : Public} {d : Keygen.Whole.Drawn}
  {b : Halves} {o : Padded} {s : Crs (Base N)} {π : Trapdoor (Base N)} {τ : Type} {g} {who : Seat N → Prop} {pick : ℕ → Net.Digest N → Prop}
theorem answer_other {x u} (ne : ∀ y, x ≠ .inl (.pass y)) : answer T N loads D F n P d b o s π who pick (.inl x) u =
    (fun r => (r.1, r.2, u.2)) <$> NetBack.answer T N loads D F n P d b o s π who x u.1 := by
  rcases x with (x | j | ⟨j, i, x, c⟩ | ⟨a, y⟩ | y | j) | z <;> first | exact (ne _ rfl).elim | rfl
theorem both_runs (ker : Kernel s) (h : Seat N) {α : Type} (A : Prog _ _ α) (u : NetBack.Stage N D × Option (Net.Digest N)) (t : τ)
    (e : Sane s u.1.world u.1.firsts) : Coupled (fun r r' => r.1.2.1.lost = true ∨ r = r') 1 0
      (lawWith g (A.serve (answer T N loads D F n P d b o s π (· = h) pick) u) t)
      (lawWith g (A.serve (answer T N loads D F n P d b o s π (fun _ => True) pick) u) t) := by
  rw [lawWith_serve, lawWith_serve]
  refine Coupled.map ((Keygen.Whole.Mirror.run
    (Lost := fun v : (NetBack.Stage N D × Option (Net.Digest N)) × τ => Sane s v.1.1.world v.1.1.firsts ∧ v.1.1.world.passed = true ∧ v.1.1.lost = true)
    (Rel := fun v v' => v = v' ∧ Sane s v.1.1.world v.1.1.firsts) (fun x v lost r hr => ?_) (fun x v v' q => ?_) A ⟨rfl, e⟩).mono
      (fun r r' q => q.imp (·.2.2) fun q => by rw [q.1, q.2.1]) le_rfl le_rfl)
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rcases x with x | x
    swap
    · rw [show y = _ from mem_lawWith_pure.1 hy]; exact lost
    by_cases p : ∃ y, x = .inl (.pass y)
    · obtain ⟨z, rfl⟩ := p
      simp only [answer, NetBack.answer, lost.2.1, not_true_eq_false, false_and, and_false, if_false, map_pure] at hy
      split_ifs at hy <;> (rw [show y = _ from mem_lawWith_pure.1 hy]; exact lost)
    · rw [answer_other fun y q => p ⟨y, q⟩] at hy
      obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
      have := answer_keeps (fun y q => p ⟨y, q⟩) lost.1 z hz
      exact ⟨this.1, this.2.1.trans lost.2.1, this.2.2.trans lost.2.2⟩
  obtain ⟨rfl, e⟩ := q
  refine Coupled.map ?_
  rcases x with x | x
  swap
  · exact Coupled.pure (.inr ⟨rfl, rfl, e⟩)
  by_cases p : ∃ y, x = .inl (.pass y)
  · obtain ⟨z, rfl⟩ := p
    simp only [answer, NetBack.answer, map_pure]
    by_cases a : ∃ j, pick j z
    swap
    · rw [if_neg a, if_neg a]; exact Coupled.pure (.inr ⟨trivial, rfl, e⟩)
    rw [if_pos a, if_pos a]
    refine Coupled.pure ?_
    by_cases a : ¬ v.1.1.world.passed ∧ v.1.1.world.Tagged v.1.1.desk.fallen .final z
    · simp only [if_pos a]
      rcases q : NetBack.total s π (· = h) v.1.1.world v.1.1.firsts v.1.1.desk.fallen z with _ | y
      · exact .inl ⟨e, trivial, rfl⟩
      · rw [e.total ker q]; exact .inr ⟨trivial, rfl, e⟩
    · simp only [if_neg a]; exact .inr ⟨trivial, trivial, e⟩
  · rw [answer_other fun y q => p ⟨y, q⟩, answer_other fun y q => p ⟨y, q⟩, answer_who (fun y q => p ⟨y, q⟩) fun _ => True]
    refine (Keygen.Whole.Mirror.with_left (Rel := Eq) (I := fun y => Sane s y.1.2.1.world y.1.2.1.firsts)
      (fun _ _ _ le => (mean_mono _ fun a _ => le a a rfl).trans_eq (by rw [one_mul, add_zero])) fun y hy => ?_).mono (fun y y' q => .inr ⟨by rw [q.2], by rw [q.2], q.1⟩) le_rfl le_rfl
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    exact (answer_keeps (fun y q => p ⟨y, q⟩) e z hz).1
theorem widens : Widens := fun T N loads D E F c n h m A κ U u t s π _ _ _ _ ker => by
  refine (Back.Gather.worth_aside ..).trans_le (le_trans ?_ (Back.Gather.worth_aside ..).ge)
  refine (mean_lawWith_map ..).trans_le (le_trans ?_ (mean_lawWith_map ..).ge)
  refine (mean_lawWith_serve ..).trans_le (le_trans ?_ (mean_lawWith_serve ..).ge)
  iterate 4 refine (mean_lawWith_sample_seq ..).trans_le (le_trans (mean_mono _ fun _ _ => ?_) (mean_lawWith_sample_seq ..).ge)
  refine (mean_lawWith_seq ..).trans_le (le_trans (mean_mono _ fun _ _ => ?_) (mean_lawWith_seq ..).ge)
  iterate 2 refine (mean_lawWith_sample_seq ..).trans_le (le_trans (mean_mono _ fun _ _ => ?_) (mean_lawWith_sample_seq ..).ge)
  refine (mean_lawWith_seq ..).trans_le (le_trans ?_ (mean_lawWith_seq ..).ge)
  refine (both_runs ker h (focused T N loads D F c A s) _ _ (fun _ => ⟨rfl, fun _ _ _ _ q => by simp at q⟩) _ _ (fun _ => mean_le_one _ fun _ => U.le_one ..) ?_).trans_eq
    (by rw [one_mul, add_zero])
  rintro r _ (lost | rfl)
  · refine (mean_lawWith_pure ..).trans_le ?_
    dsimp only
    rw [if_neg fun q => q.1 lost, U.spoilt]
    exact zero_le
  · exact le_rfl
end Graupel.Adaptive.Keygen.ManyBack
