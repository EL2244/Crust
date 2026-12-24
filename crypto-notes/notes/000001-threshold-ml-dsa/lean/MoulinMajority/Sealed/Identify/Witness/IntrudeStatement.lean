import MoulinMajority.Sealed.Identify.Statement
/-! # A control: the processes of the coordinator must get no other input

If the cheaters may give inputs to the processes of the coordinator, a finding can be false. Here they give each process a reply to
round 1 with a false hash before the coordinator's reply comes, and the coordinator names honest parties silent that missed no deadline.
No party is blamed or paired. The three parties are honest. H, ExpandA, the hash of the tie weights and the draws are chosen, and the run
exists at all values of the other oracles and for each false hash.

Limits. The claim shows a path and bounds no chance from below, beyond 0. In the proof each process drops the batch before its first step
under an identifier, the code is never read, and the caps leave room for one step alone, so the premise on room is not met. For cheaters
that give no such input, keep no state and see neither the public value nor the states of corrupt machines, the adversary of this file is
Cheaters.joined without its log of sums and tags. -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Common Common.Threshold
variable {G : Setup} {V : Type} (D : Form G V)

/-- The coordinator with cheaters that keep no state and may move each process. -/
def loosely (dec : Reader G) (act : Held G × Seen G V → Net D (Answer G)) (n : ℕ) : Threshold.Adversary (layered D) (RunSummary G) := fun z =>
  let p : Coordinator D _ := do
    let a ← askCorrupt {}; pure (a.key, ← lifetime dec z.1.1 a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {})
  (fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2.missed)) <$> (p.run {}).via fun
    | .inl x => call x
    | .inr x => do let y ← act x; x.2.salt.elim (pure y) fun _ => (fun v => { y with salt := v }) <$> sample (unif Dig)
/-- They answer a, and give process 0 of each machine a reply to round 1 with the hash bad each time that inputs are due. -/
def intruding (a : Answer G) (bad : Dig) (x : Held G × Seen G V) : Net D (Answer G) :=
  if ∃ j, x.2.given j ≠ none then (fun _ => a) <$> toAll D 0 fun _ => .first 0 fun _ => bad else pure a
/-- Then the one finding is not sound, for a kept key and within the budget: it names a party silent, while none is corrupt or missed a deadline. -/
def Intruded : Prop := ∃ (G : Setup) (D : Form G Unit) (dec : Reader G) (a : Answer G) (g : (z : Moulin.Proof.Box.Ora) → z.Ans),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Law.Calls Sessions.startsBatch D.driver 0 ∧ Reads D dec ∧ Reported D ∧ a.proc = (fun _ => 0) ∧
  ∀ o : (z : Oracle G) → Oracle.Ans G z, (∀ z, o (.inl z) = g z) → ∀ bad, bad ≠ o (.inr (.hash (.part 0 0 none))) →
    ∃ y ∈ (fixed o ((model D).play G.corrupt (loosely D dec (intruding D a bad) 1))).support,
    y.1.1 ∈ y.2.log.pub.1 ∧ Budget y.2.log ∧ y.1.2.2.2 = ∅ ∧ ∃ S z, y.1.2.2.1 = [(S, z)] ∧ z.blamed = [] ∧ z.disputes = [] ∧ z.silent ≠ [] ∧
      ¬ z.Sound y.1.1.committee G.corrupt (G.corrupt ∪ y.1.2.2.2) S
/-- For cheaters that keep apart from the processes of the coordinator, the adversary is that of the claims. -/
def SameGame : Prop := ∀ (G : Setup) (V : Type) (D : Form G V) (dec : Reader G) (act : Held G × Seen G V → Net D (Answer G)) apart n z,
  loosely D dec act n z = (·.1) <$> Cheaters.joined dec ⟨Unit, fun _ => (), fun x s => (·, s) <$> act x, apart⟩ n z
end MoulinMajority.Sealed.Identify
