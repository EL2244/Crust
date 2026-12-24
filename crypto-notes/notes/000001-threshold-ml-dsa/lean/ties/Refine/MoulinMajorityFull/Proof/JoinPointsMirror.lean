import Refine.MoulinMajorityFull.Proof.JoinHelperBase
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} (K : Kem)

def MirrorE0 (s : OnState G) (c : ℕ) (p : Paused G β) (rest : Last (PrepResult G) → Run G β) : Prop :=
  ∃ l e a kf lock, s.1.1.links[c]? = some l ∧ Same l p.H.l ∧ Secrets s.2.1 l p.H ∧ l.runBelow = .inl e ∧
    s.1.2.2.1.runs[e]? = some a ∧ EarlyIs a p.H ∧ a.wait = some kf ∧ p.Early K kf lock rest ∧
    lock = (a.log.head?.any fun y => y.1.step matches .commit) ∧
    (l.n = 0 → ∀ r lst ν, kf { r with nonces := ν } lst = kf r lst) ∧ (∀ r lst, PassAt l.task l.party (l.n + 1) (kf r lst)) ∧
    l.task.Ok ∧ l.isOpen = true ∧ l.attempts = 0 ∧ p.H.bare = false ∧ (l.party ∈ l.task.rounders → l.task.candidates ≤ l.seeds.length) ∧
    l.party ∈ l.task.partyList ++ l.task.receiverList ∧
    (l.n = 0 → ∀ j ∈ (l.fields.filter (l.party ∈ ·.senders l.task)).flatMap (·.targets l.task l.party),
      s.2.1.kems.getD (l.sent j).2 [] = List.ofFn (p.H.sent j).2)
variable {K} {s : OnState G} {c : ℕ} {p : Paused G β} {rest : Last (PrepResult G) → Run G β}
theorem MirrorE.zero (h : MirrorE K s c p rest) : MirrorE0 K s c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun r lst => (h11 r lst).2, h12, h13, h14, h15, h16, h17, h18⟩
theorem MirrorEH.zero (h : MirrorEH K s c p rest) : MirrorE0 K s c p rest := by
  obtain ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  exact ⟨l, e, a, kf, lock, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun r lst => (h11 r lst).2, h12, h13, h14, h15, h16, h17, h18⟩
end Refine.MoulinMajorityFull
