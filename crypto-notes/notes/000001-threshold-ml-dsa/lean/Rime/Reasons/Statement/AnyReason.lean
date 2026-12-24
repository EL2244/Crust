import Rime.Reasons.Statement.Claims
import Rime.Reasons.Statement.Formulas
/-! # Rime with reasons: other reasons from the same values

The reasons of Rime/Reasons/Model/Reasons.lean are one function of the secrets, with one order of checks and six kinds of
reason. An implementation may order its checks in another way, or say more, such as the number of the check that failed.
A rule below is any code that computes what a refusal shows from the keys that the party's checks read at replies 3 and
4, the values that the refused step shows in the game with the tell secrets, and public data: the move, all earlier moves
with their replies and reasons, and the public part of the state. AnyReason says that the game with such a rule is the
game that shows secrets under the layer explainBy, and counts the calls of this layer. So each bound for that game holds
for each rule, at the larger count of calls. Rules gives two of them: the reasons of the model, and another order of the
checks at reply 3, which can name another party (Differ).

*Limits.* A rule reads the seed and the decapsulation key only through these keys and values, and it reads no nonce, mask
or share of a session. So Recover that tests the mac before Check is not covered, since the box is shown only if both
pass, and neither is a detail on a check of a session's secrets. A rule calls the oracles only at points where they give
the adversary what honest code reads (Fits), which is shown for the two rules alone. The reductions run the rule, so its
time adds to theirs, and a term has content only for a rule that runs fast. Timing is not covered. The claims stand in
the static game of the masked form alone. -/
open Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Function Common
variable {ρ : Row} {W : World ρ.n} {α D : Type}

/-- A run with zeros in place of its run key, its role key, its pair values and the payloads that it opened, and of the view
of round 3, which is public. -/
def publicRun : Run (setting ρ W) → Run (setting ρ W)
  | .one _ _ m => .one 0 0 m
  | .two _ _ v e m => .two 0 0 v e m
  | .three _ _ v v' e r s _ m => .three 0 0 v v' e r s 0 m
  | .four _ _ v _ r s e _ _ m => .four 0 0 v 0 r s e 0 (fun _ => []) m
/-- What a process keeps, cut down to the handles that are live, and to the signer set and the commitments of each
revealed session. -/
def publicStore (s : Store ρ W) : Store ρ W :=
  ⟨s.offered, fun h => (s.committed h).map fun _ => bare, fun h => (s.revealed h).map fun y => (bare, ⟨y.2.S, [], 0, y.2.commits, 0⟩)⟩
/-- The state with zeros in place of the seeds, the shares and all other secrets, and with no records. Of a process it keeps
the party, the group identifier and publicStore alone. The other public values follow from the moves and replies. -/
def publicPart (s : Model.State ρ W) : Model.State ρ W :=
  ⟨0, s.vk, s.description, s.runs.map fun y => (y.1, y.2.map publicRun), s.processes.map fun y => process y.1.gid y.2.i,
    fun m => publicStore (s.kept m), []⟩

/-- The keys that keysOf gives for the run to which the move delivers a reply, and no key for any other move. -/
def keysAt (keysOf : Party (setting ρ W) → Run (setting ρ W) → Reply (setting ρ W) → Y (signer ρ W) (List Key)) :
    Move ρ W → Model.State ρ W → X (signer ρ W) (List Key)
  | .deliver m r, s => (·.getD []) <$> (do test s.description.isSome; let (j, a) ← need s.runs[m]?; keysOf j (← need a) r).run
  | _, _ => pure []
/-- The moves so far, each with its reply and what stood beside it, the latest first. -/
abbrev History (ρ : Row) (W : World ρ.n) (D : Type) : Type := List ((y : Move ρ W) × Told D y)

/-- A rule: quiet stands beside a reply that is no refusal, and say computes what stands beside a refusal. It may call the
oracles and draw coins. -/
structure Rule (ρ : Row) (W : World ρ.n) (D : Type) where
  (quiet : D) (say : List Key → ShownValues → Move ρ W → Model.State ρ W → History ρ W D → X (signer ρ W) D)
namespace Rule
variable (g : Rule ρ W D)
/-- The tell of a rule after the history l. It runs say on the keys that the party computes from its own state (roundKeys),
the values that the refused move shows, the move, the public part of the state and l. -/
def tell (l : History ρ W D) : Tell ρ W D :=
  ⟨g.quiet, fun y s => do g.say (← keysAt roundKeys y s) (← (secrets W).tell y s) y (publicPart s) l⟩
variable (x : Tests) (Φ : Face (signer ρ W))
/-- The host of Rime/Reasons/Model/Game.lean, which also keeps the history. -/
def host : (y : Φ.O ⊕ Move ρ W) → Model.State ρ W × History ρ W D →
    Prog Φ.Z Φ.V (Replies Φ D y × Model.State ρ W × History ρ W D)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (fun r => (r.1, r.2, ⟨y, r.1⟩ :: s.2)) <$> (answer (g.tell s.2) x y s.1).via Φ.text
/-- The chance of the win with no cap on calls, in the game with the rule g. -/
def chance (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ D (Output ρ W)) : ℝ :=
  (Game.on Φ.ν ((fun y => (y.1, y.2, [])) <$> setup.via Φ.text) (g.host x Φ)
    fun f s => (final k least weak (f, 0) s.1).via Φ.text).chance A
end Rule
section
variable {Φ : Face (signer ρ W)} (read : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) (g : Rule ρ W D)
/-- The rule makes at most c calls, at points where the adversary's oracles give what honest code reads. The second part is
asked of states whose group name has under 256 bytes, as the game's have. -/
def Rule.Fits (c : ℕ) : Prop := ∀ k v y (s : Model.State ρ W) l, Law.Calls (fun _ => true) (g.say k v y s l) c ∧
  ((∀ p ∈ s.description, p.name.length < 256) → ((g.say k v y s l).via fun z => (read z).via Φ.shown) = (g.say k v y s l).via Φ.text)
/-- explains, with the rule in place of whyFrom. It gets the keys from the values shown, and keeps the history itself. -/
def explainsBy : (y : Φ.O ⊕ Move ρ W) → Model.State ρ W × History ρ W D →
    Prog (Φ.O ⊕ Move ρ W) (Replies Φ ShownValues) (Replies Φ D y × Model.State ρ W × History ρ W D)
  | .inl o, s => (·, s) <$> call (Sum.inl o)
  | .inr y, s => do
    let r : Told ShownValues y ← call (Sum.inr y)
    let w ← (if refuses y r.1 then here read (do g.say (← keysAt (keysFrom r.2) y s.1) r.2 y s.1 s.2) else pure g.quiet)
    (fun s' => ((r.1, w), s'.getD s.1, ⟨y, r.1, w⟩ :: s.2)) <$> here read (track y r.1 s.1).run
/-- The adversary of the game that shows secrets, which runs A once and applies the rule itself. -/
def explainBy (A : Player Φ D α) : Player Φ ShownValues α := fun vk => Prod.fst <$> (A vk).serve (explainsBy read g) (opened vk, [])
end

/-- On each face, where a point takes κ calls, let a rule make at most c calls. An adversary has the same chance in the
game with this rule as explainBy gives it in the game that shows secrets. The layer adds no move, and at most
κ (c + 50) calls for a move. Of a quantum adversary whose cap on moves holds on all branches, it makes one with the same
registers, first vector, acts, slots, layers and cap on moves, in the usual model too. -/
def AnyReason : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Readers fun (Φ : Face (signer ρ W)) read κ =>
  ∀ (D : Type) (g : Rule ρ W D) c, g.Fits read c →
  (∀ x k least weak A, g.chance x Φ k least weak A = chance (secrets W) x Φ k least weak (explainBy read g A)) ∧
  (∀ (A : Player Φ D (Output ρ W)) N, Sends Sum.isLeft A N → Sends Sum.isLeft (explainBy read g A) N ∧
    (∀ q, (∀ i, Law.Calls Sum.isLeft (A i) q) → ∀ i, Law.Calls Sum.isLeft (explainBy read g A i) (q + κ * (c + 50) * N)) ∧
    ∀ v : Gains, v.Bounds Sum.isLeft A → (v.under id (κ * (c + 50) * (N + 2))).Bounds Sum.isLeft (explainBy read g A)) ∧
  Law.Pointwise Sum.isLeft Sum.isLeft 1 (explainsBy read g) ∧ ∀ (F : QuantumAdversary Φ D) q d h N,
    F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft (fun i => (F.tree i).skel) N →
    let F' : QuantumAdversary Φ ShownValues :=
      ⟨F.S, F.start, fun vk => Hosted.tree (explainsBy read g) (fun a _ => .ret a) (F.tree vk) (opened vk, [])⟩
    F'.shadow = explainBy read g F.shadow ∧ F'.Caps Sum.isLeft 1 q d (h + κ * (c + 50) * N) ∧
    Sends Sum.isLeft (fun i => (F'.tree i).skel) N ∧ ∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) →
      F.Usual Sum.isLeft enc q d h → F'.Usual Sum.isLeft enc' q d (h + κ * (c + 50) * N)

/-- The reasons of the model, as a rule. It reads the keys k and the box. -/
def ownRule (W : World ρ.n) : Rule ρ W (Option Why) :=
  ⟨none, fun k v y s _ => (whyWith W.C (fun _ _ _ => pure k) (fun _ _ _ => do test (v.box ≠ []); pure v.box) y s).run⟩
/-- Why party i refuses reply 3, if it checks the tag and then the deal of each sender in turn, as the step of
Rime/Model/Game.lean does. A failed check on the lengths of the entries comes last here. -/
def senderWhy (p : Description (setting ρ W)) (i : Party (setting ρ W)) (sec : List Key) :
    Run (setting ρ W) → Reply (setting ρ W) → Y (signer ρ W) Why
  | .three _ _ _ vw₂ e₁ _ _ _ mine, .three e parcel => firstOf [
    orSay .coordinator (test (e i = mine ∧ ∀ j ∈ Rime.below i, (parcel j).2.length = (sent j i).length)),
    naming (Rime.below i) fun j => do
      let ps ← H (.pair (sec.getD ((Rime.below i).idxOf j) 0) vw₂ (number j) (number i) (parcel j).1)
      test ((e j).tags[(above j).idxOf i]? = some (← H (.tag ps (parcel j).2)))
      test ((e₁ j).deal j i = some (← H (.dealDigest (← H (.description p)) j i (hide (parcel j).2 (← H (.pad ps))))))]
    (pure .coordinator)
  | _, _ => pure .coordinator
/-- The rule with this order at reply 3, and with the reasons of the model elsewhere. -/
def bySender (W : World ρ.n) : Rule ρ W (Option Why) := ⟨none, fun k v y s l => match y with
  | .deliver m (.three e parcel) =>
    (do let p ← need s.description; let (i, a) ← need s.runs[m]?; senderWhy p i k (← need a) (.three e parcel)).run
  | y => (ownRule W).say k v y s l⟩
/-- Both are rules with at most 12,800 calls, and the game with the first is the game with reasons. -/
def Rules : Prop := ∀ ρ ∈ allowed, ∀ W : World ρ.n, Readers fun (Φ : Face (signer ρ W)) read _ =>
  (ownRule W).Fits read 12800 ∧ (bySender W).Fits read 12800 ∧
  ∀ x k least weak A, (ownRule W).chance x Φ k least weak A = chance (reasons W) x Φ k least weak A
/-- The two orders differ. With 3 parties or more, at each table of the oracles, some reply 3 names party 2 in the model's
order and party 1 in the other. No claim says that a play reaches this reply. -/
def Differ : Prop := ∀ (ρ : Row) (W : World ρ.n) (t : (z : Ora (signer ρ W)) → z.Ans) p, 3 ≤ ρ.n → ∃ i k a r,
  Live.val t (roundWhy p i k a r) = some (.party 2) ∧ Live.val t (senderWhy p i k a r) = some (.party 1)
end Rime.Reasons
