import Common.Hops.Proof.SolverShape
import Rime.BoundSessions.Proof.Sessions.Spec
noncomputable section
namespace Rime.BoundSessions
open Shared.Games Common
def Loosens : Prop := ∀ (ρ : Row) (W : World ρ.n) c C' B,
  (dealtGame (Sg ρ W) c C').chance B ≤ (dealtGame (Share.Sg ρ W) c C').chance ((loosen ρ W).run B)
def Passed : Prop := ∀ (ρ : Row) (W : World ρ.n) B,
  (∀ v : Gains, v.Bounds Dealt.Call.isOra B → v.Bounds Dealt.Call.isOra ((loosen ρ W).run B)) ∧
  ∀ N, Sends Dealt.Call.isOra B N → Sends Dealt.Call.isOra ((loosen ρ W).run B) N
def Led : Prop := ∀ (ρ : Row) (W : World ρ.n) (j : ℕ) (adds : Prop), 1 ≤ j →
  Hop.ShapedAbove (loosen ρ W) Dealt.Call.isOra Dealt.Call.isOra (fun _ => ()) (fun _ => True) id (4 * ρ.n) 1 j adds
end Rime.BoundSessions
