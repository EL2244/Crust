import Refine.RimeEarned.Proof.States
/-! # How a session of the coordinator is read -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
def stage : coordinator.Stage → Stage
  | .Commit => .commit | .Open => .open | .Refine => .refine | .Ready => .ready | .Reveal => .reveal | .Sign => .sign | .Ask => .ask
  | .Respond => .respond | .Waiting => .waiting | .Again => .again
structure IsAttempt (φ : Fns) (ρ : Row) (u : coordinator.Attempt) (a : Attempt) : Prop where
  (index : u.index.val = a.e) (offset : IsOffset ρ u.offset a.u a.o) (places : IsPlaces ρ u.places a.I)
  (sum : nats u.sum.val = a.S' ∧ a.S'.length = ρ.nR ∧ ∀ e ∈ a.S', e < ρ.L'') (pick : Option.Rel (IsPick φ ρ) u.pick a.pick)
def Plays (φ : Fns) (ρ : Row) (v : List (Option coordinator.Attempt)) (f : ℕ → Option Attempt) : Prop :=
  v.length = ρ.K ∧ ∀ j < ρ.K, Option.Rel (IsAttempt φ ρ) v[j]! (f j)
/-- The stages at which requests of Respond are open. -/
def Stage.Asking (s : Stage) : Prop := s = .respond ∨ s = .waiting ∨ s = .again
structure IsDesk (φ : Fns) (g : Group) (F : File) (u : coordinator.Session) (t : Desk) : Prop where
  (fd : bytes u.fd.val = t.fd ∧ t.fd = F.fd) (stage : stage u.stage = t.stage) (set : u.set.val = t.set ∧ g.ρ.Quorum t.set)
  (signers : nats u.signers.val = g.ρ.members t.set) (seed : bytes u.seed.val = t.seed)
  (rounds : u.rounds.val = t.rounds ∧ t.rounds ≤ t.stage.rank + 1 + t.asks) (asks : u.asks.val = t.asks ∧ t.asks ≤ 4)
  (echoes : u.echoes.val.map (bytes ·.val) = t.echoes ∧ t.echoes.length = g.ρ.T)
  (commits : owned u.commits.val = t.commits ∧
    (1 ≤ t.stage.rank → t.commits.length = g.ρ.T ∧ ∀ b ∈ t.commits, b.length = 128 + g.ρ.K * g.ρ.lenA))
  (list : Same u.list t.list ∧ t.list.length = if 1 ≤ t.stage.rank then 128 * g.ρ.T else 0) (vw : bytes u.vw.val = t.vw)
  (sums : nats u.sums.val = t.S ∧ (1 ≤ t.stage.rank → Coarse g.ρ (g.ρ.nP * g.ρ.K) t.S))
  (low : Same u.low_seeds t.low ∧ (2 ≤ t.stage.rank → t.low.length = 48 * g.ρ.T))
  (high : Same u.high_seeds t.high ∧ (5 ≤ t.stage.rank → t.high.length = 48 * g.ρ.T))
  (fresh : t.stage.rank < 2 → u.attempts.val = [] ∧ ∀ j, t.attempts j = none)
  (attempts : 2 ≤ t.stage.rank → Plays φ g.ρ u.attempts.val t.attempts)
  (ctx : Same u.ctx t.ctx ∧ t.ctx.length < 256) (msg : Same u.msg t.msg ∧ t.msg.length < 2 ^ 31)
  (asked : u.asked.val = t.asked ∧ t.asked < g.ρ.K)
  (last : owned u.last.val = t.last ∧ u.waits.val.map (bytes ·.val) = t.waits ∧ owned u.given.val = t.given ∧
    (t.stage.Asking → t.last.length = g.ρ.T ∧ t.waits.length = g.ρ.T ∧ t.given.length = g.ρ.T))
  (zero : t.stage = .refine → ∀ j, ∀ a ∈ t.attempts j, a.S' = List.replicate g.ρ.nR 0)
/-- y holds the group, the file of its key and the tables of the search. -/
structure IsCoordinator (y : coordinator.Coordinator) (g : Group) (F : File) : Prop where
  (group : IsGroup y.g g) (file : IsFile y.file F ∧ F.k = g.ρ.k) (steering : steer.Steering.new y.g y.file = ok y.steering)
end Refine.RimeEarned
