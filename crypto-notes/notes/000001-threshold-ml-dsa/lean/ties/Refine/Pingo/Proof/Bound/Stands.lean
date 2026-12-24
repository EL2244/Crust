import Refine.Pingo.Statement.LateSteps
import Refine.Pingo.Proof.Steps
/-! # Which state a pool of the bound form holds -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
open Refine.Pingo.Signer (sizes)
variable {Γ : Family}
/-- Whether the pool takes late binding. -/
class Kind where late : Bool
instance (priority := low) : Kind := ⟨false⟩
/-- The stage that waits for the echo. -/
class Wait where stage : Option Stage
instance (priority := low) free : Wait := ⟨none⟩
variable [Kind]
/-- The inner pool keeps all blocks idle. -/
@[reducible] def loose : Loose := ⟨True, if Kind.late then (Late.listOf Relation.Entry.size (Late.size ·)).take 274 else sizes.take 258⟩
variable (K : Signer Γ) (O : Outside) (live : engine.Engine → ℕ → Prop) (pid tr : Bytes) (b : ℕ)

/-- Under late binding the rounded radii stand here from Commit on, beside the attempts a. -/
def EarlyIs (e : session.bound.Early) (leaves : List Dig) (a : Option (List Attempt)) : Prop :=
  Γ.Active b K.j ∧ KnownIs K "pingo/early" (input pid [b, K.party K.j]) loose.leaf 0 e.mask ∧ leaves.length = K.size ∧
  IsTree (input pid [b, K.party K.j]) leaves e.nodes.val ∧ (Kind.late = true → match a with
    | none => e.radii.val.val = []
    | some a => ∃ l, Late.fixes K O pid b = some l ∧ e.radii.val.val.map (ints ·.val) = l.map (fun x => List.ofFn (Late.rounded x.2.1)) ∧
        List.Forall₂ (fun x (z : Attempt) => z.fixed = x.1 ∧ Late.InShells x.2.1 ∧ z.latent.rho.val = x.2.1[z.latent.shell.val]!) l a)
/-- With any salt in front of the rest, the kept values are a proved block of the plain form. -/
def SealedIs (s : session.bound.Sealed) (p : Proved) (masked : Option (List ℤ)) (leaf : Dig) : Prop :=
  (∀ (v : alloc.vec.Vec U8) salt, salt.length = 32 → bytes v.val = salt ++ p.proof →
    @ProvedIs Γ K O pid b loose { s.kept with proof := v } { p with proof := salt ++ p.proof }) ∧
  bytes s.rest.val.val = p.proof ∧ p.proof.length < 2 ^ 31 ∧ s.masked.val.length = loose.leaf.length ∧ dig s.leaf = leaf ∧
  match masked with
  | some v => ints s.masked.val.val = v ∧ s.good.val.val = 255
  | none => s.good.val.val = 0
def HeldIs : session.bound.Block → Held → Prop
  | .Idle, .idle => ¬ Γ.Active b K.j
  | .Approved ct, .approved ct' => ¬ Γ.Active b K.j ∧ bytes ct.val = ct'
  | .Passed ct k, .passed ct' k' => ¬ Γ.Active b K.j ∧ bytes ct.val = ct' ∧ k.val = k'
  | .Rooted e, .rooted leaves => EarlyIs K O pid b e leaves none
  | .Committed e d, .committed leaves a sd cm => EarlyIs K O pid b e leaves (some a) ∧ DrawnIs K O pid tr b d a ∧ bytes d.sd.val.val = sd ∧ bytes d.cm.val = cm
  | .Bound e d x, .bound leaves a ct mu cms padded => EarlyIs K O pid b e leaves (some a) ∧ DrawnIs K O pid tr b d a ∧ bytes x.ct.val = ct ∧
      bytes x.mu.val = mu ∧ bytes x.cms.val = cms ∧ bytes x.padded.val = padded ∧ cms.length = 64 * Γ.row.active ∧ padded.length = K.size * 1920
  | .Scored e d ct s, .scored leaves a ct' picks sent => EarlyIs K O pid b e leaves (some a) ∧ DrawnIs K O pid tr b d a ∧ bytes ct.val = ct' ∧
      ScoredIs K pid b s picks sent ∧ ∀ (k : ℕ) y (z : Attempt), picks[k]? = some (some y) → a[k]? = some z → z.void = false
  | .Sealed s, .sealed p masked leaf => SealedIs K O pid b s p masked leaf
  | .Used, .used => True
  | _, _ => False
omit pid b in
/-- The blocks of this form, beside the inner pool x. A block that is used inside is used outside. -/
def Blocks (v : List session.bound.Block) (x : Pool) (h : List Held) : Prop := v.length = K.blocks ∧ h.length = K.blocks ∧
  ∀ b, ∀ u ∈ v[b]?, HeldIs K O x.pid tr b u h[b]! ∧ (x.blocks[b]! = .idle ∨ x.blocks[b]! = .used ∧ h[b]! = .used)
omit pid tr b in
def WaitIs (p : session.bound.Pool) (s : State) : Option Stage → Prop
  | none => p.waiting = none
  | some (.ready x tr m) => s.1 = .ended ∧ (∃ u, p.waiting = some u ∧ @StageIs Γ K O live loose u (.ready x tr m)) ∧ Blocks K O tr p.blocks.val x s.2
  | _ => False
omit pid tr b in
def Stands [Wait] (key : key.Key) (p : session.bound.Pool) (s : State) : Prop :=
  @Pingo.Stands Γ K O live loose key p.plain s.1 ∧ p.late = Kind.late ∧ WaitIs K O live p s Wait.stage ∧ match s.1 with
    | .rooted x _ | .tossed x .. => ∀ tr, Blocks K O tr p.blocks.val x s.2
    | .ready x tr _ => Blocks K O tr p.blocks.val x s.2
    | _ => Wait.stage = none → p.blocks.val = [] ∧ s.2 = []
omit pid tr b in
/-- The same with no stage that waits. -/
abbrev Free := @Stands Γ _ K O live free
variable {K O live}
omit pid tr b in
theorem wait_none {p s w} (e : w = none ∧ p.waiting = none) : WaitIs K O live p s w := e.1 ▸ e.2
omit pid tr b in
theorem WaitIs.none {p s w} (h : WaitIs K O live p s w) (n : s.1 ≠ .ended) : w = none ∧ p.waiting = none := by
  rcases w with _ | w
  · exact ⟨rfl, h⟩
  · cases w <;> first | exact h.elim | exact (n h.1).elim

end Bound
end Refine.Pingo
