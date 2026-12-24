import Refine.Frazil.Statement.Joined
import Refine.SeedEngine.Statement.Program
import Refine.SeedEngine.Statement.Sealed
/-! # What the proofs on joined calls take from the engine -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Rust Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program (Public)

/-- The claims of the engine, and what a caller may read in a state that is reached. -/
structure Engine : Prop where
  salts : Salts
  sealedSalts : Seal.Salts
  guards : Build.Guards
  packs : Build.Packs
  requests : Requests
  calls : Build.Calls
  grows : Build.Grows
  closes : Build.Closes
  joins : Joins
  takes : TakesReplies
  sends : SendsMessages
  finishes : SeedEngine.Batch.Finishes
  safe : Safe
  relays : Relays
  rules : Words64 → ∀ aes x, Reached aes x → RunOk x.plan ∧ FlowOk x.plan ∧ x.me ∈ allTargets x.plan ∧ x.done ≤ rounds x.plan
  points : Words64 → ∀ aes x, Reached aes x → x.stage ≠ .Joined → x.stage ≠ .Stopped → x.Prepares → ∀ w < x.plan.own_wires.val,
    StandsBy x.plan w x.done → (∃ G a, (node x.plan w).op = .Drawn G a) ∨ (node x.plan w).op = .Shown →
    (node x.plan w).ring ≠ .Bit ∨ (node x.plan w).output = true → (x.mem.points w).There
  values : Words64 → ∀ aes x, Reached aes x → x.stage ≠ .Joined → x.stage ≠ .Stopped → ∀ w < x.plan.own_wires.val, w < x.plan.nodes.val.length →
    DrawnFrom x.plan w .Source → Knows x.plan w x.me → (x.mem.values w).There
  publics : Words64 → ∀ aes x, Reached aes x → x.stage ≠ .Joined → x.stage ≠ .Stopped → ∀ p < x.plan.steps.val.length,
    (step x.plan p).round.val ≤ x.done → (step x.plan p).mask = none ∨ (step x.plan p).ring ≠ .Bit ∨ (step x.plan p).read = true →
    ∀ u ∈ (step x.plan p).public, (x.mem.publics u.val).There
  passes : ∀ c n, Build.Built c n → c.refused = false → c.plan.ties.val = [] → c.plan.numbers.val = [] → c.plan.lines.val ≠ [] →
    (∀ s ∈ c.plan.steps.val, s.round.val ≤ 180) → (∀ w < c.plan.nodes.val.length, (node c.plan w).ready.val ≤ 180) →
    Build.ServeOnce c.plan → Build.Unmixed c.plan → (∀ L ∈ c.plan.lines.val, ∀ n, L.ring = .Z n → ∀ b ∈ c.wide, n.val ≤ b.val) →
    (Build.finish c).isSome

/-- The machine covers residues modulo the large prime. -/
structure Larger : Prop where
  ring : Build.RingOk .Large
  slot : ¬ Build.Inner .Large ∧ ∀ c, Build.slotOf c .Large = 0#usize
  reads : ∀ m planes c d v, IsVec m planes .Large c d v → v.There → ∃ l, d = .Wide l ∧ Sized c Large.P l.val
  holds : ∀ m planes c (l : alloc.vec.Vec U64), Sized c Large.P l.val → ∃ v, IsVec m planes .Large c (.Wide l) v ∧ v.There ∧ ∀ h x, v ≠ .two h x
theorem larger : Larger := by
  refine ⟨by simp [Build.RingOk, WideRing], ⟨by simp [Build.Inner], fun c => by simp [Build.slotOf]⟩, fun m planes c d v h t => ?_,
    fun m planes c l h => ⟨.large (l.val.map Large.resP), ⟨rfl, h.1, h.2, rfl⟩, by simp [Vec.There], nofun⟩⟩
  cases d <;> cases v <;> simp [IsVec, Vec.There] at h t ⊢
  exact ⟨h.1, h.2.1⟩

end Refine.Frazil.Joined
