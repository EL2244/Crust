import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Layout.Join
import MoulinUnaided.Whole.Pairwise.Layer
noncomputable section
namespace Moulin.Proof.Ring
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise (Hosts Kinds Notes Vault)
open Common (Game)
open Moulin.Proof.Box (X)
variable {G : Setup}

def Agree {N : Hosts (eng G)} {T : Kinds} (u : Notes N T) (v : Vault (eng G) T) (key : StoredShare) : Prop :=
  ∀ a ∈ G.on key.home \ G.C, (u.rings (.inr key.run, a)).isSome ∧ ∀ b ∈ (G.on key.home \ G.C).erase a,
    v.key (u.key (.inr key.run) a b) = v.key (u.key (.inr key.run) b a) ∧
      ∃ x, v.keys[u.key (.inr key.run) a b]? = some (false, x)
end Moulin.Proof.Ring
