import Refine.Gyre.Proof.Stages
import Refine.Gyre.Proof.Chosen
/-! # A member after its lock -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine
variable [gyre.Ext]

/-- One past the last attempt of the current set, and the set. -/
def endOf (x : member.Member) : ℕ := min (x.first.val + x.task.at_once.val) x.ready.val.length
def setOf (x : member.Member) : List circuit.Ready := (x.ready.val.drop x.first.val).take x.task.at_once.val
/-- `μ` is that of the message `m`. -/
def Bound (x : member.Member) (s : Party.Sharing) (m : Bytes) : Prop :=
  bytes x.mu.val = take 64 (H (take 64 (H (PK.of (s.rho, E s.rho) s.t).encode) ++ m))
/-- A set runs on a message. `A` follows if an attempt of it is accepted, and `B` if none is. -/
def InSet (keyed : Bool) (x : member.Member) (y : Party.Member) (A B : Plan Fq) : Prop :=
  x.task.kind = .Sign ∧ keyed = true ∧ x.first.val < x.ready.val.length ∧ x.ready.val.length ≤ 64 ∧
  ∃ s ∈ y.task.sharing, ∃ m ms n, Bound x s m ∧ List.Forall₂ (Prepared x.task.form) (x.ready.val.drop (endOf x)) ms ∧ 2 * ms.length ≤ n ∧
    A = spend (suite x.task.form) H (.of (s.rho, E s.rho) s.t) s.t y.s1 (y.task.atOnce - 1) n none ms ∧
    B = spend (suite x.task.form) H (.of (s.rho, E s.rho) s.t) s.t y.s1 (y.task.atOnce - 1) n (some m) ms
/-- The member has shown `n a` values for each `a` in `xs`. On the answer, `P` holds of each stretch, and `j` joint rounds follow. -/
def Showing {γ : Type} (x : member.Member) (plan : Plan Fq) (xs : List γ) (n : γ → ℕ) (P : γ → Slice U32 → Circ Fq (Option Sig) → Prop)
    (j : ℕ) (A B : Plan Fq) : Prop :=
  ∃ v note, ∃ next : List Fq → List (Circ Fq (Option Sig)),
    plan = .show v note (fun u => byShows (settleOn A B) (together false j (next u))) ∧ Holds x.local.val v ∧
    v.length = (xs.map n).sum ∧ ∀ u : List Fq, u.length = (xs.map n).sum → (next u).length = xs.length ∧ ∀ i a, xs[i]? = some a →
      ∃ c, (next u)[i]? = some c ∧ ∀ o : Slice U32, Holds o.val ((u.drop ((xs.take i).map n).sum).take (n a)) → P a o c
/-- The member holds the shares of a fresh key. -/
def Fresh (x : member.Member) (k : Material Fq) : Prop :=
  x.task.kind = .Keygen ∧ Holds x.key.val (List.ofFn k.rho ++ List.ofFn k.s1 ++ List.ofFn k.s2)

/-- Where a locked member stands. -/
def Used (keyed : Bool) (x : member.Member) (y : Party.Member) (r : Party.Run) : Prop := match x.stage with
  | .Locked => x.task.kind = .Sign ∧ Left x y none r.plan
  | .EchoedUse => (x.task.kind ≠ .Sign ∧ r.shown = 0 ∧ Next x y r.plan ∧ r.plan ≠ .stop) ∨ (x.task.kind = .Sign ∧ keyed = true ∧
      ∃ s ∈ y.task.sharing, ∃ m k, r.plan = .echo k ∧ Left x y (some m) k ∧ x.first.val < x.ready.val.length ∧ Bound x s m)
  | .ShownFirst => r.shown = 1 ∧
      ((∃ k, Fresh x k ∧ Holds x.local.val (List.ofFn k.rho) ∧ r.plan = byShows (fun a => .store a.1 a.2 k.s1) (keyFinish E k)) ∨
      ∃ A B, InSet keyed x y A B ∧ ∀ s ∈ x.task.sharing, Showing x r.plan (setOf x) (fun _ => 308) (fun a o c =>
        finish.challenge x.mu a.d.deref o ⦃ ch => Second x.task.form s.key x.key_hat a ch c ⦄) ((suite x.task.form).joint - 1) A B)
  | .ShownSecond => r.shown = 2 ∧
      ((∃ k v g, Fresh x k ∧ Holds x.local.val v ∧ v.length = 1536 ∧ r.plan = .show v [] g ∧ ∀ (o : Slice U32) t, Holds o.val t →
        t.length = 1536 → g t = .store (Rust.fixed 32 x.rho.val) (t.getD · 0) k.s1) ∨
      ∃ A B, InSet keyed x y A B ∧ x.challenges.val.length = (setOf x).length ∧ ∀ s ∈ x.task.sharing,
        Showing x r.plan ((setOf x).zip x.challenges.val) (fun _ => 2816) (fun a o c => Tested s.key a.1 a.2 o c x.task.form)
          ((suite x.task.form).joint - 2) A B)
  | .ShownThird => r.shown = 3 ∧ x.task.form = .Wide ∧ ∃ A B, InSet keyed x y A B ∧ x.doubts.val.length = (setOf x).length ∧
      (∀ d ∈ x.doubts.val, finish.Doubt.opens d ⦃ n => n.val = opensOf d ⦄ ∧ opensOf d ≤ 120) ∧
      Showing x r.plan ((setOf x).zip x.doubts.val) (fun a => opensOf a.2)
        (fun a o c => finish.Doubt.accepts a.2 o ⦃ Told (.ok a.1.m) 1280 c ⦄) 0 A B
  | .Finished => r.plan = .stop
  | _ => False
end Refine.Gyre
