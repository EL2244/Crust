import Ml87.Glaze.Joined.Proof.Early.Steps
-- A copy of `Glaze.Joined.Proof.Early.Ledger` at the constants of ML-DSA-87.
/-! # Shares are read only in pools that are ready -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical
variable {Γ : Setting} {l : Ledger Γ} {k : Public} {i : Party Γ.ρ} {run : ℕ}

def Ready (l : Ledger Γ) (id : Sid) : Prop := ∃ h ∈ l.pools id, h.tag ≠ none
def Staged (l : Ledger Γ) : Prop := ∀ id, ∀ h ∈ l.pools id, ∀ b, h.stage b ≠ .fresh → h.tag ≠ none
/-- The same pools, with the same tags. -/
def Steady (l l' : Ledger Γ) : Prop := (∀ id, (l'.pools id).map (·.tag) = (l.pools id).map (·.tag)) ∧ Staged l'
def OpOk (R : Sid → Prop) : Op Γ → Prop | .join .. => False | .score id .. | .prove id .. | .link id _ => R id | _ => True
def AskOk (R : Sid → Prop) : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop
  | .inr (.join ..) | .inr (.enter ..) => False | .inr (.share id _) | .inr (.link id _) | .inr (.prove id ..) => R id | _ => True
theorem steady_staged (h : Staged l) {id p b s} (e : l.pools id = some p) (t : p.tag ≠ none) : Steady l (l.staged id p b s) := by
  refine ⟨fun id' => ?_, fun id' q hq => ?_⟩ <;> by_cases c : id' = id
  · subst c; simp only [Ledger.staged, update_self, e, Option.map_some]
  · simp only [Ledger.staged, update_of_ne c]
  · subst c; obtain rfl := Option.some_inj.1 ((update_self id' _ l.pools).symm.trans hq); exact fun _ _ => t
  · exact h id' q ((update_of_ne c ..).symm.trans hq)
theorem only_climb {Q δ : Type} {R : Q → Type} {P : Q → Prop} {node : δ → δ → Prog Q R δ} (h : ∀ l r, Only P (node l r)) : ∀ d p x s, Only P (HashTree.climb node d p x s)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, [] => trivial
  | d + 1, p, x, y :: s => only_bind (only_climb h d _ x s) fun z => by
    cases z
    · trivial
    · exact only_map _ (by split <;> exact h ..)
open Trials (leaves_then)
attribute [local irreducible] steer rebound forMembers in
theorem control_steady (h : Staged l) {x} (nj : ∀ id T B, x ≠ .inr (.join id T B)) (nr : ∀ id, x ≠ .inr (.ready id)) : Leaves (fun r => Steady l r.2) (control k i run x l) := by
  have still {y : Said Γ} : Leaves (fun r => Steady l r.2) (pure (y, l) : Code Γ _) := ⟨fun _ => rfl, h⟩
  rcases x with x | x
  · cases x <;> try exact still
    rw [control]; split <;> exact ⟨fun _ => rfl, h⟩
  cases x with
  | join => exact absurd rfl (nj _ _ _)
  | ready => exact absurd rfl (nr _)
  | commit id b =>
    rw [control]; split
    · next p e => split; exacts [leaves_then _ fun _ => steady_staged h e (by tauto), still]
    · exact still
  | reveal id b e' =>
    rw [control]; split
    · next p M e _ =>
      split
      · next m => exact leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => steady_staged h e (h id p e b (by rw [m]; nofun))
      · exact still
    · exact still
  | score id b picks =>
    rw [control]; split
    · next p e =>
      split
      · next v m => exact leaves_then _ fun _ => steady_staged h e (h id p e b (by rw [m]; nofun))
      · exact still
    · exact still
  | prove id b n sum path seeds os =>
    rw [control]; split
    · next p e =>
      split
      · next v kept o m =>
        have go {s : Stage Γ} := steady_staged (b := b) (s := s) h e (h id p e b (by rw [m]; nofun))
        split
        · refine leaves_then _ fun _ => leaves_then _ fun _ => leaves_then _ fun _ => ?_
          cases kept n with
          | none => exact go
          | some x =>
            rw [Option.elim_some]; split
            · exact Witness.leaves_map _ _ (Witness.leaves_all _ fun y => by cases y <;> exact go)
            · exact go
        · exact still
      · exact still
    · exact still
  | answer id b ls =>
    rw [control]; split
    · next p e =>
      split
      · next m =>
        have go := steady_staged (b := b) (s := .used) h e (h id p e b (by rw [m]; nofun))
        refine leaves_then _ fun _ => leaves_then _ fun _ => ?_
        split
        · exact leaves_then _ fun _ => leaves_then _ fun _ => go
        · exact go
      · exact still
    · exact still
theorem control_only (h : Staged l) {x} (nj : ∀ id T B, x ≠ .inr (.join id T B)) : Only (OpOk (Ready l)) (control k i run x l) := by
  have one {y : Op Γ} (h : OpOk (Ready l) y) : Only (OpOk (Ready l)) (op y) := only_call h
  rcases x with x | x
  · cases x <;> trivial
  cases x with
  | join => exact absurd rfl (nj _ _ _)
  | ready id => rw [control]; split; exacts [only_bind (one trivial) fun _ => trivial, trivial]
  | commit id b => rw [control]; split; exacts [by split; exacts [only_bind (one trivial) fun _ => trivial, trivial], trivial]
  | reveal id b e =>
    rw [control]; split
    · split
      · exact only_bind (only_bind (one trivial) fun _ => only_bind (one trivial) fun _ => trivial) fun _ => only_bind (one trivial) fun _ => only_bind (one trivial) fun _ => trivial
      · trivial
    · trivial
  | score id b picks =>
    rw [control]; split
    · next p e =>
      split
      · next v m =>
        exact only_bind (only_each fun _ => only_bind (one trivial) fun _ => by
          dsimp only; split; exacts [only_map _ (one ⟨p, e, h id p e b (by rw [m]; nofun)⟩), trivial]) fun _ => trivial
      · trivial
    · trivial
  | prove id b n sum path seeds os =>
    rw [control]; split
    · next p e =>
      split
      · next v kept o m =>
        split
        · refine only_bind ?_ fun _ => only_bind (only_members fun _ => one trivial) fun _ => only_bind ?_ fun _ => ?_
          · refine only_bind (only_members fun _ => one trivial) fun _ => only_bind (one trivial) fun _ => only_bind (one trivial) fun _ =>
              only_bind (only_climb (fun l r => one (y := .ora (.sumTree l r)) trivial) ..) fun r => ?_
            cases r
            · trivial
            · exact only_map _ (one trivial)
          · exact only_bind (only_each fun _ => one trivial) fun _ => only_bind (only_each fun _ => only_map _ (one trivial)) fun _ => trivial
          · cases kept n with
            | none => trivial
            | some x => rw [Option.elim_some]; split; exacts [only_map _ (one ⟨p, e, h id p e b (by rw [m]; nofun)⟩), trivial]
        · trivial
      · trivial
    · trivial
  | answer id b ls =>
    rw [control]; split
    · next p e =>
      split
      · next m =>
        refine only_bind (one ⟨p, e, h id p e b (by rw [m]; nofun)⟩) fun _ => only_bind (only_members fun _ => one trivial) fun _ => ?_
        split
        · exact only_bind (one trivial) fun _ => only_bind (one trivial) fun _ => trivial
        · trivial
      · trivial
    · trivial
theorem operate_only {R : Sid → Prop} (x : Op Γ) (s : Vault Γ) (h : OpOk R x) : Only (AskOk R) (operate k i x s) := by
  have a {y : Ask Γ} (h : AskOk R (.inr y)) : Only (AskOk R) (ask y) := only_call (R := Two (Hashes Γ) Ask.Ans) h
  have o (z : Ora Γ) : Only (AskOk R) (ora z) := only_call (R := Two (Hashes Γ) Ask.Ans) trivial
  cases x with
  | hash x => exact only_map _ (only_call (R := Two (Hashes Γ) Ask.Ans) trivial)
  | ora z => exact only_map _ (o z)
  | join => exact h.elim
  | tag id => exact only_map _ (a trivial)
  | commit id S B b =>
    refine only_bind (only_sample _) fun _ => only_bind (o _) fun _ => only_bind (a trivial) fun _ => only_bind (only_each fun _ => ?_) fun _ => trivial
    split
    · exact only_bind (only_sample _) fun _ => only_bind (o _) fun _ => trivial
    · trivial
  | «open» => trivial
  | score id S B n c => exact only_bind (a h) fun _ => by split; exacts [only_map _ (only_sample _), trivial]
  | prove id n ct x o' => exact only_bind (a h) fun _ => only_map _ (a h)
  | link id g => exact only_map _ (a h)
  | check id x => exact only_map _ (a trivial)
  | respond id S n ct label => exact only_bind (only_map _ (only_members fun l => o (.mask (s.pair l) label))) fun _ => trivial
/-- A step over the check that joins no pool. -/
theorem step_only {s : (scheme Γ).State} (h : Staged s.2.1) {x} (nj : ∀ id T B, x ≠ .inr (.join id T B)) : Only (AskOk (Ready s.2.1)) ((scheme Γ).step i run x () s) :=
  only_map _ (only_serve (control_only h nj) operate_only _)
theorem step_steady {s : (scheme Γ).State} (h : Staged s.2.1) {x} (nj : ∀ id T B, x ≠ .inr (.join id T B)) (nr : ∀ id, x ≠ .inr (.ready id)) :
    Leaves (fun r => Steady s.2.1 r.2.2.1) ((scheme Γ).step i run x () s) :=
  Witness.leaves_map _ _ (Trials.leaves_serve_fst (control_steady h nj nr) _ _)

end Glaze.Game.Joined.Delay
