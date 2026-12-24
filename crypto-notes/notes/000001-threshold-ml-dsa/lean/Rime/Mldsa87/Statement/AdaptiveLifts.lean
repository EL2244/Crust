import Rime.Mldsa87.Statement.Adaptive
/-! # Rime at ML-DSA-87 under adaptive corruption: the reduction on quantum adversaries

Host says that the adaptive game answers an oracle call by one call, with no draw and no change of state. Lifts says
that the reduction makes of a quantum adversary one with the same registers, first vector, slots and layers, and with
at most own N more classical calls for N moves. That the rows of the static game's solvers apply behind the reduction
is read, and not proved. On both hashes these are the rows for whole streams, with one more call for a call. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}

def Host : Prop := ∀ (ρ : Row) (W : World ρ.n), Views fun V : View ρ W => ∀ x c k least weak o,
  ∃ (z : V.face.Z) (m : V.face.V z → V.face.Rep o),
    ∀ s, (game V.face x c k least weak).host (.inl o) s = .ask (.inr z) fun r => .ret (m r, s)
abbrev Foe (Φ : Face (signer ρ W)) := _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Act ρ W) (Replies Φ) (Output ρ W)
/-- The reduction of a view runs pre on the keys, then runs the adversary once on the keys that pre gives, with each call,
move and corruption answered by a host from the state that pre gives, and ends by fin. The host is pointwise on oracle
calls: it answers one by at most one oracle call below, draws nothing for it and keeps its state. The reduction makes
of a quantum adversary F the one whose tree is pre followed by F's tree under the same host (Hosted.tree), with F's
registers, first vector and acts, and with q quantum calls in d layers. The new adversary makes at most h + own N
classical calls, where h counts F's classical calls and N bounds its messages: on the branches that can happen if F's
shadow sends at most N messages, and on all branches if F's tree does. If F writes each answer by a code, so does the
new adversary. -/
def Lifted (V : View ρ W) (e : ∀ cs, V.face.O → (V.low cs).O) (back : ∀ cs z, (V.low cs).Rep (e cs z) → V.face.Rep z) : Prop :=
  ∀ x cs, ∃ (σ : Type)
    (pre : Keys ρ (recast W cs) → Prog ((V.low cs).O ⊕ Move ρ (recast W cs)) (Model.Replies (V.low cs)) (Keys ρ W × σ))
    (host : (y : V.face.O ⊕ Act ρ W) → σ →
      Prog ((V.low cs).O ⊕ Move ρ (recast W cs)) (Model.Replies (V.low cs)) (Replies V.face y × σ))
    (fin : Output ρ W → σ → Prog ((V.low cs).O ⊕ Move ρ (recast W cs)) (Model.Replies (V.low cs)) (Output ρ (recast W cs))),
  (∀ A vk, V.reduce x cs A vk = pre vk >>= fun z => (A z.1).serve host z.2 >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 host ∧ ∀ (F : Foe V.face) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : QuantumAdversary (V.low cs) :=
      ⟨F.S, F.start, fun vk => _root_.Quantum.after (pre vk) fun z => Model.Hosted.tree host fin (F.tree z.1) z.2⟩
    F'.shadow = V.reduce x cs F.shadow ∧ F'.Meets (fun _ => false) (Law.Plain Sum.isLeft · 1) q d 0 ∧
    (∀ N, Sends Sum.isLeft F.shadow N → ∀ i, (F'.tree i).Live Sum.isLeft F.start (h + V.own N)) ∧
    ∀ N, Sends Sum.isLeft (fun i => (F.tree i).skel) N →
      Sends Sum.isLeft (fun i => (F'.tree i).skel) N ∧ F'.Caps Sum.isLeft 1 q d (h + V.own N) ∧
      ∀ enc enc', (∀ z r, enc' (.inl (e cs z)) r = enc (.inl z) (back cs z r)) →
        F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d (h + V.own N)
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n),
  Lifted (points ρ W) (fun cs => Moves.mvOra cs) (fun cs => Moves.backOra cs) ∧ ∀ w : Encoding.Wire (setting ρ W),
    Lifted (streams w) (fun _ z => z) (fun _ _ r => r) ∧ Lifted (cutStreams w) (fun _ z => z) (fun _ => mask (code w))
def Lifting.Claims : Prop := Host ∧ Lifts
end Rime.Mldsa87.MaskedForm.Model.Adaptive
