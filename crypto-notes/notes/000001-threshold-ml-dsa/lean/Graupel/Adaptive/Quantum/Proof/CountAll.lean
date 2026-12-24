import Graupel.Adaptive.Quantum.Proof.CountImitate
import Graupel.Adaptive.Quantum.Proof.CountSums
/-! # The counts of the three layers above the ideal signer -/
noncomputable section
namespace Graupel.Falls.Steady
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Whole (sided byMark)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {A : Adaptive.Adversary F T N} {M : ℕ}

theorem profile_front : (front F T N).Profile Move.isOracle Wide.Call.isOra id := by
  rintro (z | _ | _ | _) s hx <;> try cases hx
  exact ⟨wide (.ora z), rfl, fun k => Wide.Steady.weigh_below rfl le_rfl⟩
/-- The weight of the requests that front makes in its own steps. -/
theorem owns_front (d g e : ℕ) {w : Wide.Call E → ℕ} (l : ∀ x, w x ≤ byMark Wide.Call.isOra d g x) (sends : Sends Move.isOracle A M) :
    Owns (front F T N) Move.isOracle (sided w e) A (3 * d + (16384 * M * d + 967866 * M * g)) := by
  have le (y : Wide.Call E ⊕ Empty) : sided w e y ≤ wideRate d g y := by
    rcases y with x | z; exacts [l x, z.elim]
  have one (z : Query) : Whole.Costs (sided w e) (wide (E := E) (.ora z)) d := Whole.costs_call _ (l _)
  refine owns_run (fun m s n => s.Named ∧ potential d g s.log.Corrupt s.notes m ≤ n) (fun x m s n hx v => ?_) (fun _ _ _ _ _ => trivial)
    sends fun i => spent_of (c := 3 * d) (L := fun y : Given E × Holding F T N =>
      y.2.Named ∧ y.2.notes = ⟨fun _ _ => none, fun _ => [], [], []⟩) (Whole.costs_le (one _) (fun _ => Whole.costs_add (one _) fun _ =>
        Whole.costs_add (m := 0) (one _) fun _ => trivial) (by omega)) (fun _ _ _ => ⟨fun _ => rfl, rfl⟩) (Nat.le_add_right ..) fun y j h u => ⟨h.1, ?_⟩
  · obtain ⟨k, a, b, c⟩ := priced_fronting (d := d) (g := g) x s m hx v.1
    exact spent_of (b.weaken le le_rfl) c (a.trans v.2) fun r j u q => ⟨u.1, by have := u.2; have := v.2; omega⟩
  · have w : spare y.2.log.Corrupt ≤ 128 := (card_le_univ _).trans (by simp)
    have := Nat.mul_le_mul_right g (Nat.add_le_add_left (Nat.mul_le_mul_right (7505 * M) w) (7226 * M))
    simp only [potential, h.2, Notes.due, Notes.load, List.length_nil, ite_self, sum_const_zero, add_zero, mul_zero, zero_add]
    rw [show 7226 * M + 128 * (7505 * M) = 967866 * M by omega] at this
    omega
theorem profiles : Profiles := fun E F T N =>
  ⟨profile_front F T N, Wide.Steady.profile_imitate F T N, Sums.Steady.profile_toSign E T⟩
theorem fronted : Fronted := fun _ F T N _ M _ _ _ sends =>
  ⟨(owns_front F T N 1 0 0 (fun _ => le_rfl) sends).own (by rintro (x | ⟨⟨⟩⟩); cases x <;> rfl) (by omega),
    (owns_front F T N 0 1 0 (fun _ => le_rfl) sends).own (by rintro (x | ⟨⟨⟩⟩); cases x <;> rfl) (by omega)⟩
theorem imitated : Imitated := fun _ F n N _ m sends =>
  have one (d s g) := (Wide.Steady.funded_imitate (d := d) (s := s) (g := g) (e := 0) F n N).owns sends fun _ h => (if_neg h).le
  ⟨(one 1 1 0).own (by rintro (x | _); exacts [by cases x <;> rfl, le_rfl]) (by omega),
    (one 0 0 1).own (by rintro (x | _); exacts [by cases x <;> rfl, le_rfl]) (by omega)⟩
theorem paid : Paid := fun E n _ m sends =>
  have one (d s g) := (Sums.Steady.funded_toSign E n d s g 0).owns (p := 35 * d + g + 128 * s) sends fun x h => by
    cases x <;> first | exact absurd rfl h | rfl
  ⟨(one 1 0 0).own (by rintro (x | _); exacts [by rcases x with _ | _ | _ | _ | _ | _ <;> rfl, le_rfl]) (by omega),
    (one 0 1 1).own (by rintro (x | _); exacts [by rcases x with _ | _ | _ | _ | _ | _ <;> rfl, le_rfl]) (by omega)⟩
theorem hinted : Hinted := fun E F T N A i => by
  have few (f : Forgery types) : Key.Hinted (if weight f.sig.h ≤ 55 then some (f.msg, f.sig) else none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((front F T N).run A i) := by
    refine Key.leaves_run (P := fun _ => True) _ (fun _ => leaves_true _) (fun f _ _ => ?_) i; exact few f
  have b (i) : Leaves Key.Hinted ((Wide.Steady.imitate F T N).run ((front F T N).run A) i) := by
    refine Key.leaves_run _ a (fun _ _ h => ?_) i; exact h
  refine Key.leaves_run (Sums.Steady.toSign E T) b (fun _ _ h => ?_) i; exact h
end Graupel.Falls.Steady
