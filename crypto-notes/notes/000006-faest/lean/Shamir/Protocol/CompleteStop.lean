import Shamir.Protocol.CompleteDefs
import Rep3.Protocol.Plain
import Rep3.Protocol.Paths
/-! Honest members stop only in step V1. -/
namespace Faest.Shamir
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined

def StopStep : Prop := ∀ n (I : Inst n) (E : Setting n) (choice : Bits → Choice n) ident input N h σ (c : BitVec I.P.coins),
  E.corrupt = I.corrupt → (∀ i, I.corrupt i = false) → choice ident = I.C → (∀ o, (I.path o).length + 2 ≤ N) → Fair ident input N h →
  let F := I.full σ input (sentOf h) (I.G.roles.only I.corrupt (I.P.run (I.inputs input (sentOf h)) c))
  F.HasCoins c.getLsbD → ∀ i, (E.real (protocol I.G I.P.inputs choice) I.G.ids (cut I.G.ids I.D σ) h).status i = .stopped →
    ∃ r q p b j, F.op r = .toss q p 0 b ∧ F.passes r j = false

theorem bounded_path {n} (C : Choice n) (inputs) : ∃ N, ∀ o, (C.path inputs o).length + 2 ≤ N :=
  (Three.Plans.bound_branches C.listing fun b => (C.settings.path inputs b).length + 2).imp fun _ h _ => h _ (Three.Paths.follow_branch ..)

end Faest.Shamir
