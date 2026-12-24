import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Whole.Commit.Toss
import MoulinUnaided.Whole.Digest.Layer
open _root_.Common Moulin.Engine
noncomputable section
open Classical Finset
namespace MoulinUnaided.Whole.LatticeCommit
variable {G : Setup}
def listing (K : ComKey) (o : Fin 4 → Piece × Bits) : List ℕ := (List.ofFn o).flatMap fun y => (com K (digits y.1.val) y.2).list
def Tests : Prop := (∀ K, ∀ o ∈ (pledges K).support, (List.ofFn o).flatMap (·.2.1.list) = listing K fun n => ((o n).1, (o n).2.2)) ∧
  (∀ (G : Setup) (K : ComKeys G) (u : Notes G) j e (d : Digest G) (r : Common G) (o : Party G → Fin 4 → Piece × Bits),
    (∀ i ∈ e.pieces d.1, d.2.getLast?.elim [] (·.aux i) = own d.1 i (listing (K i) (o i)) ∧ r.aux i = opening (o i (number e))) →
    (∀ i ∈ e.pieces d.1 \ G.C, u.sent.lookup (i, e, d.under e) = some (opening (o i (number e)))) →
    u.Passes K j e d r ∧ ∑ i ∈ e.pieces d.1, piece (r.aux i) = ∑ i ∈ e.pieces d.1, (o i (number e)).1) ∧
  Set.InjOn number {.final}ᶜ
end MoulinUnaided.Whole.LatticeCommit

namespace MoulinUnaided.Whole.Pairwise
variable {G : Setup} {T : Kinds} {N : Hosts G}
variable (K : Kem) (f : Prf G T) (k : Drawn N)
def Holds (u : Notes N T) (v : Vault G T) (rid : T.Sid) (j : Party G) (p : Party G → Prop) (κ : Party G → Block) : Prop :=
  ∀ i, p i → u.key (.inl rid) j i < v.keys.length ∧ v.key (u.key (.inl rid) j i) = .inl (κ i)
def paired (s : Slot N) (label : T.L) (ct : Bytes) : Block := let x := ctx s.sender s.receiver (k.table s).1 ct
  f (k.table s).2 (.pair s.sender s.receiver label x) + f (K.dec (k.sk (N.host s.sender)) ct) (.pair s.receiver s.sender label x)
def Pairs : Prop := ∀ (G : Setup) (T : Kinds) (N : Hosts G) K (f : Prf G T) (k : Drawn N) (s s' : Slot N) label,
  s.sender = s'.receiver → s.receiver = s'.sender → (∀ z : Slot N, K.dec (k.sk (N.host z.receiver)) (k.table z).1 = (k.table z).2) →
  paired K f k s label (k.table s').1 = paired K f k s' label (k.table s).1
def Seats : Prop := ∀ (G : Setup) (t : Moulin.Engine.Task G), (∀ e ∈ [Echo.one, .four], t.old ∪ t.new ⊆ testers t (.inl e)) ∧
  (∀ e ∈ [Echo.two, .three, .final], t.old ⊆ testers t (.inl e)) ∧
  (∀ n, senders t n ⊆ t.old ∪ t.new ∧ testers t n ⊆ t.old ∪ t.new) ∧
  (∀ i ∈ t.old ∪ t.new, ∀ j ∈ t.old ∪ t.new, Keyed t j i ↔ Keyed t i j) ∧
  (∀ i ∈ t.new, ∀ j ∈ t.old ∪ t.new, i ≠ j → Keyed t j i) ∧ ∀ ρ, t.kind = .make ρ → t.old = t.new
end MoulinUnaided.Whole.Pairwise

namespace MoulinUnaided.Whole.DigestLayer
def Handed : Prop := ∀ (G : Setup) (It Pad Share Long σ Q : Type) (R : Q → Type) [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] (A : Codes G It Pad Share Long) (B : Stack G It Pad Share Long σ R),
  (∀ (d d' : Digest G) ρ, Reshares d.1 → d.near = d'.near →
    (∀ r l, r :: l <:+ d.2 → r.handle = A.of (.rest (A.rest ρ.1 l.length (valued d.1 ρ (l = []) r)))) →
    Hold.chain A B ⟨true, d, ρ, []⟩ = Hold.chain A B ⟨false, d', ρ, []⟩) ∧
  (∀ (b : Book G It) (y : Started G) d r ns, Reshares y.task → y.seat ∈ y.task.old →
    let r' := b.rewrite A y d r ns
    r'.handle = A.of (.rest (A.rest y.named d.2.length (valued y.task (y.named, (parties y.task).map ns) (d.2 = []) r')))) ∧
  ∀ (t : Moulin.Engine.Task G) (ns : Party G → Piece), ∀ j ∈ t.old ∪ t.new, ((parties t).zip ((parties t).map ns)).lookup j = some (ns j)
end MoulinUnaided.Whole.DigestLayer
