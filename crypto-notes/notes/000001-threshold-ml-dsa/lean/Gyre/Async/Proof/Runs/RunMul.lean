import Gyre.Async.Proof.Runs.RunKing

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Opening

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {s : Sid ℕ A}

theorem vecOf_of_frame' {y : Proc ℕ A} {s : Sid ℕ A} {h : ℕ} {pay : Pay ℕ A} {xs : List A}
    (hf : y.frame s h pay.name = some pay)
    (hp : (∃ st, pay = .part st xs) ∨ (∃ st, pay = .sums st xs)) : y.vecOf s h pay.name = some xs := by
  unfold Proc.vecOf
  rw [hf]
  rcases hp with ⟨st, e⟩ | ⟨st, e⟩ <;> (rw [e]; rfl)

theorem firstProof_of_frame {y : Proc ℕ A} {s : Sid ℕ A} {st : Step} {h : ℕ} {pf : Proof ℕ A}
    (hf : y.frame s h (Pay.check (P := ℕ) st pf).name = some (.check st pf)) : y.firstProof s st 1 h = some pf := by
  unfold Proc.firstProof
  simp only [if_true]
  rw [show ((22 : ℕ), some st, (1 : ℕ), (0 : ℕ)) = (Pay.check (P := ℕ) st pf).name from rfl, hf]
  rfl

theorem startedOn_of {y : Proc ℕ A} {s : Sid ℕ A} {st : Step} {pub : Pub ℕ A} (hm : Fact.used s st 1 pub ∈ y.mem)
    (hu : ∀ pub', Fact.used s st 1 pub' ∈ y.mem → pub' = pub) : y.startedOn s st 1 = some pub := by
  unfold Proc.startedOn
  refine findSome_eq_of_unique ⟨_, hm, by simp⟩ fun z hz b hb => ?_
  cases z <;> simp only [reduceCtorEq] at hb
  rename_i s' st' run' pub'
  split_ifs at hb with e
  obtain ⟨rfl, rfl, rfl⟩ := e
  cases hb
  exact hu _ hz

theorem echoedDigest_of {y : Proc ℕ A} {s : Sid ℕ A} {st : Step} {dg : Digest ℕ A} (hs : dg.sid = s) (ht : dg.st = st)
    (hm : Fact.digestEchoed dg ∈ y.mem)
    (hu : ∀ dg', Fact.digestEchoed dg' ∈ y.mem → dg'.sid = s → dg'.st = st → dg' = dg) :
    y.echoedDigest s st = some dg := by
  unfold Proc.echoedDigest
  refine findSome_eq_of_unique ⟨_, hm, by simp [hs, ht]⟩ fun z hz b hb => ?_
  cases z <;> simp only [reduceCtorEq] at hb
  rename_i dg'
  split_ifs at hb with e
  cases hb
  exact hu _ hz e.1 e.2

theorem heldDigest_of {y : Proc ℕ A} {s : Sid ℕ A} {st : Step} {dg : Digest ℕ A} (hs : dg.sid = s) (ht : dg.st = st)
    (hm : Fact.digestHeld dg ∈ y.mem)
    (hu : ∀ dg', Fact.digestHeld dg' ∈ y.mem → dg'.sid = s → dg'.st = st → dg' = dg) :
    y.heldDigest s st = some dg := by
  unfold Proc.heldDigest
  refine findSome_eq_of_unique ⟨_, hm, by simp [hs, ht]⟩ fun z hz b hb => ?_
  cases z <;> simp only [reduceCtorEq] at hb
  rename_i dg'
  split_ifs at hb with e
  cases hb
  exact hu _ hz e.1 e.2

theorem Fresh.not_mem {y : Proc ℕ A} {s : Sid ℕ A} {st : Step} (hf : Fresh y s st) {z : Fact ℕ A}
    (hz : stepOfFact z = some (s, st)) : z ∉ y.mem := fun h => hf z h hz

def partPairs (f L : ℕ) : List (ℕ × ℕ) :=
  pairs4.filter fun q => decide (q.2 ∈ kings ds4 L ∧ q.1 ∈ groupIn Faults.none f ds4 q.2)

def sumPairs (L : ℕ) : List (ℕ × ℕ) := pairs4.filter fun q => decide (q.1 ∈ kings ds4 L)

theorem kings_sub {L k : ℕ} (hk : k ∈ kings ds4 L) : k ∈ positions4 := List.mem_of_mem_take hk

theorem kings_nodup (L : ℕ) : (kings ds4 L).Nodup := (show ds4.Nodup by decide).sublist (List.take_sublist _ _)

theorem pair_part {L : ℕ} (h : 0 < L) : (2, 1) ∈ partPairs 1 L := by
  simp only [partPairs, List.mem_filter, decide_eq_true_eq]
  refine ⟨by decide, ?_, by decide⟩
  cases L with
  | zero => omega
  | succ L => simp [kings, ds4]

end JoinRun
end Gyre.Async
