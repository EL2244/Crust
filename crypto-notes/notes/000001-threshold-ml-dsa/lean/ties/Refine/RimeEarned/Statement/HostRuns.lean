import Refine.RimeEarned.Statement.HostHistory
/-! # Witness: the translated host runs to a response -/
noncomputable section
open Aeneas Aeneas.Std Result Rust rime_earned
namespace Refine.RimeEarned
/-- Under some outside calls, a history of the translated host at row 10 has grants of 10 attempts, 10 attempts that passed Commit
and Open and no response. The host then answers a request of Respond with the specification's reply, and this counts as one response. -/
def HostRuns : Prop := ∃ (_ : rime_earned.Ext) (φ : Fns), Computes φ ∧
  ∃ rowOf gid y w account fresh, ∃ (now : U64) (b : Slice U8), ∃ v y' w', rowOf gid ∈ rows ∧ (rowOf gid).number = 10 ∧
    History φ rowOf y w ∧ w.granted (w.keyOf gid) = 10 ∧ w.com gid = 10 ∧ w.att gid = 10 ∧ w.res gid = 0 ∧
    y.request account fresh now b = ok (.Ok v, y') ∧
    w.host.request φ (bytes account.val) (bytes fresh.val) now.val (bytes b.val) = (.ok (bytes v.val), w'.host) ∧
    w.host.passed w'.host gid 6 = 1 ∧ History φ rowOf y' w' ∧ w'.granted (w'.keyOf gid) = 10 ∧ w'.att gid = 10 ∧ w'.res gid = 1
end Refine.RimeEarned
