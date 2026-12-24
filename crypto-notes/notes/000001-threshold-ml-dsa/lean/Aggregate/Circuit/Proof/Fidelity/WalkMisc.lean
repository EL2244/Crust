import Aggregate.Circuit.Statement.Fidelity.Walk

namespace Aggregate.Iop.Fidelity.Walk

open Aggregate.Iop.Fidelity.Transcript

variable {K : Type}

def soundB : ℕ → List (Step K) → Bool
  | _, [] => true
  | off, .skip ops :: ss => soundB (off + lens ops) ss
  | off, .msg ops _ :: ss => soundB (off + lens ops) ss
  | off, .cap _ n :: ss => soundB (off + 7 * n) ss
  | off, .draw now later _ :: ss => decide (0 < off) && !now.isEmpty &&
      (now ++ later).all (fun n => decide (1 ≤ n) && decide (n ≤ 7)) &&
      (spots 0 0 (now ++ later)).all (fun p => decide (p < 224)) && soundB 0 ss
  | off, .more _ :: ss => decide (off = 0) && soundB 0 ss

theorem soundB_iff : ∀ (off : ℕ) (ss : List (Step K)), soundB off ss = true ↔ Sound off ss
  | _, [] => by simp [soundB, Sound]
  | off, .skip ops :: ss => soundB_iff _ ss
  | off, .msg ops _ :: ss => soundB_iff _ ss
  | off, .cap _ n :: ss => soundB_iff _ ss
  | off, .draw now later _ :: ss => by
    simp only [soundB, Sound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, soundB_iff 0 ss,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, and_assoc]
  | off, .more _ :: ss => by
    simp only [soundB, Sound, Bool.and_eq_true, decide_eq_true_eq, soundB_iff 0 ss]

instance (off : ℕ) (ss : List (Step K)) : Decidable (Sound off ss) :=
  decidable_of_iff _ (soundB_iff off ss)

end Aggregate.Iop.Fidelity.Walk
