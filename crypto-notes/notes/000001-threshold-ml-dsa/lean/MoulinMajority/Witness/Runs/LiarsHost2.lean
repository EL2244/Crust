import Moulin.Proof.Signer.Engine.LinkWitWalk
import MoulinMajority.Witness.Runs.LiarsHost
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem pass_φ (w : World G) (a : PrepRun G) (κ : PrepResult G) :
    φ g (World.commit w (μR (G := G)) a κ) = World.commit w (μL g) a κ := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact φ_pure g _
  | some I =>
    simp only [Option.elim, φ_bind, φ_ite, φ_pure, φ_map, φ_first, φ_enter]

theorem settle_φ (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    φ g (World.settle w (μR (G := G)) c a p) = World.settle w (μL g) c a p := by
  cases p with
  | send s k => exact φ_pure g _
  | done κ => exact pass_φ g _ _ _
  | fail => exact φ_pure g _
  | ask x k => exact x.elim

theorem answer_φ (x : Move G) (w : World G) : φ g (answer Task.plan (μR (G := G)) x w) = answer Task.plan (μL g) x w := by
  cases x with
  | online x => simp only [answer, φ_map, φ_after]
  | look => exact φ_pure g _
  | abort c =>
    simp only [answer]
    split <;> exact φ_pure g _
  | start j t =>
    simp only [answer, φ_bind, φ_takes]
    congr 1; funext b
    simp only [φ_ite, φ_pure, settle_φ]
  | reply c r p =>
    simp only [answer]
    repeat' split
    all_goals (try simp only [φ_bind, φ_pure, φ_map, φ_table, φ_dith, settle_φ])

open Moulin.Base.Four.Wit.Walk (Walk) in
theorem walk_of_mem_fixed {Z β : Type} {V : Z → Type} (O : (z : Z) → V z) :
    ∀ (p : Prog Z V β) {a : β}, a ∈ (fixed O p).support → Walk O p a
  | .ret b, a, h => by
    simp only [fixed, PMF.support_pure, Set.mem_singleton_iff] at h; subst h; exact .ret _
  | .draw p k, a, h => by
    simp only [fixed] at h
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    exact .draw b hb (walk_of_mem_fixed O (k b) h)
  | .ask z k, a, h => .ask (walk_of_mem_fixed O (k (O z)) h)

end MoulinMajority.Witness
