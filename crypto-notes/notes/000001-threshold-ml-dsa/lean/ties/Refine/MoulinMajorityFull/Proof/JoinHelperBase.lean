import Refine.MoulinMajorityFull.Proof.JoinBase
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β γ : Type} (K : Kem)

def NoLastH (t : MoulinMajority.Task G) (i : Party G) : ℕ → PreCommit G γ → Prop
  | n, .send s k => (s.step matches .testValue _) = false ∧ (LastAt t i n = false → ∀ r l, NoLastH t i (n + 1) (k r l))
  | _, .done _ => False
  | _, _ => True

def MirrorEH (s : OnState G) (c : ℕ) (p : Paused G β) (rest : Last (PrepResult G) → Run G β) : Prop :=
  ∃ l e a kf lock, s.1.1.links[c]? = some l ∧ Same l p.H.l ∧ Secrets s.2.1 l p.H ∧ l.runBelow = .inl e ∧
    s.1.2.2.1.runs[e]? = some a ∧ EarlyIs a p.H ∧ a.wait = some kf ∧ p.Early K kf lock rest ∧
    lock = (a.log.head?.any fun y => y.1.step matches .commit) ∧
    (l.n = 0 → ∀ r lst ν, kf { r with nonces := ν } lst = kf r lst) ∧ (∀ r lst, NoLastH l.task l.party (l.n + 1) (kf r lst) ∧ PassAt l.task l.party (l.n + 1) (kf r lst)) ∧
    l.task.Ok ∧ l.isOpen = true ∧ l.attempts = 0 ∧ p.H.bare = false ∧ (l.party ∈ l.task.rounders → l.task.candidates ≤ l.seeds.length) ∧
    l.party ∈ l.task.partyList ++ l.task.receiverList ∧
    (l.n = 0 → ∀ j ∈ (l.fields.filter (l.party ∈ ·.senders l.task)).flatMap (·.targets l.task l.party),
      s.2.1.kems.getD (l.sent j).2 [] = List.ofFn (p.H.sent j).2)
end Refine.MoulinMajorityFull
