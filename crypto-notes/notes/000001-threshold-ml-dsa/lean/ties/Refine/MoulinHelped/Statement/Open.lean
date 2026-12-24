import Refine.MoulinHelped.Statement.Game
open MoulinHelped
/-! # What the game on the code lets through, and what it excuses

The bounds would also hold in a game that bars calls or excuses more messages. These claims narrow both ends.
Those on calls read the answer of a move and not the state after it, and leave out stop and the last echo of a key run. -/
noncomputable section
namespace Refine.Helped
open Rust hiding le
open Classical Finset Common Aeneas.Std moulin_majority
variable {G : Setup} (k : Kit G) (X : Tables) (u : Fin 2 → Fin 64 → Fin 256) (w : World G)

/-- The call returns a state and a message, and the attacker gets this message as the answer. -/
def FirstGives {σ : Type} (answer : Option Bytes) (r : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort)) : Prop :=
  ∀ s m, r = .ok (.Ok (s, m)) → answer = some (bytes m.val)
/-- The same for a round. -/
def RoundGives {σ τ : Type} (answer : Option Bytes) (r : Result (core.result.Result (moulin_majority.Step τ) Abort × σ)) : Prop :=
  ∀ s m, (r = .ok (.Ok (.Send m), s) ∨ ∃ x, r = .ok (.Ok (.Done x m), s)) → answer = some (bytes m.val)
/-- The same for a first call that also gives the batch back. -/
def StartGives {σ τ : Type} (answer : Option Bytes) (r : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort × τ)) : Prop :=
  ∀ s m b, r = .ok (.Ok (s, m), b) → answer = some (bytes m.val)
/-- A new committee that the code reads is taken, whatever keys its corrupt members list, but for those of honest hosts. -/
def TakesCommittees : Prop := ∀ ρ y c, let own (i : Party G) := (k.K.gen (w.seeds (k.host i))).1
  Formed (G.threshold ρ) #(G.members ρ) (G.f ρ) y → (∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2.1 ≠ y) → (G.members ρ).Nonempty →
  (∀ j ∈ G.members ρ \ G.corrupt, keyIn y j = own j) → (∀ j ∈ G.members ρ ∩ G.corrupt, ∀ i, keyIn y j ≠ own i) →
  moulin_helped.committee.read (slice y) = .ok (some c) → (World.move k X u (.committee ρ y) w).1 = some []
/-- A task goes to the first call of its kind: key generation, a batch (plain or packed, at a signer or a helper), or either side of a resharing
to another committee. It must name a registered committee and, but for key generation, a stored share. Only key generation and resharing meet caps. -/
def TakesTasks : Prop := letI := X.ext; ∀ j ∉ G.corrupt, ∀ task : Bytes, task.length < 2 ^ 60 → ∀ ρ y c, w.named X (part task 3) = some (ρ, y, c) →
  let kem := arr 64#usize (w.seeds (k.host j)); let seeds := Array.make 2#usize [arr 64#usize (u 0), arr 64#usize (u 1)]
  let answer := (World.move k X u (.start j task) w).1; let room := 256 * (w.count.keying + 1) ≤ k.m
  (part task 1 = [1] → room → w.count.led < G.maxKeys → G.committee j = ρ → FirstGives answer (moulin_helped.keygen.KeyGen.start c kem (slice task) seeds)) ∧
  ∀ x, w.shares.find? (fun x => bytes x.share.public.name.val = part task 5 ∧ G.committee x.party = ρ ∧ (G.committee j = ρ → x.party = j)) = some x →
    (part task 1 ≠ [1] → part task 1 ≠ [3] → G.committee j = ρ → FirstGives answer (moulin_helped.deposit.Prepare.start x.share (slice task) (arr _ (u 0)))) ∧
    ∀ ρ' y' c', part task 1 = [3] → room → w.named X (part task 6) = some (ρ', y', c') → ρ' ≠ ρ →
      (G.committee j = ρ → FirstGives answer (moulin_helped.reshare.Reshare.give x.share c' kem (slice task) seeds)) ∧
      (G.committee j = ρ' → FirstGives answer (moulin_helped.reshare.Reshare.take x.share.public c' kem (slice task) seeds))
/-- A reply goes to the round of its session, the deposit included, unless it is a first reply that repeats an identifier of the party.
A round of a phase needs its ready batch. -/
def TakesReplies : Prop := letI := X.ext; ∀ c e, w.sessions[c]? = some e → ∀ y : Bytes, y.length < 2 ^ 60 →
  (e.id = none → ∀ e' ∈ w.sessions, e'.party = e.party → e'.id ≠ some (List.ofFn (X.call (.hash (sessionInput e.task y))))) →
  let answer := (World.move k X u (.reply c y) w).1; let batch (b : ℕ) (p) := ∃ e' ∈ w.sessions[b]?, e'.stands = .ready p
  match e.stands with
  | .key s => RoundGives answer (moulin_helped.keygen.KeyGen.round s (slice y) (arr _ (u 0)))
  | .move s => RoundGives answer (moulin_helped.reshare.Reshare.round s (slice y))
  | .batch s => RoundGives answer (moulin_helped.deposit.Prepare.round s (slice y))
  | .signs b s => ∀ p, batch b p → RoundGives answer (moulin_helped.deposit.Long.round s p (slice y))
  | .briefs b s => ∀ p, batch b p → RoundGives answer (moulin_helped.short.Short.round s p (slice y))
  | _ => True
/-- A request on any list of attempts and any message goes to the call that starts its kind of phase, in the party's role. -/
def TakesRequests : Prop := letI := X.ext; ∀ c e b, w.sessions[c]? = some e → e.stands = .ready b → ∀ request : Bytes, request.length < 2 ^ 60 →
  let answer := (World.move k X u (.sign c request) w).1; let y := slice request; let m := slice (part request 2)
  if part request 3 = [1] then StartGives answer (moulin_helped.deposit.Ready.sign_short b y m)
  else if e.party ∈ World.keepers e then StartGives answer (moulin_helped.deposit.Ready.sign_long b y m)
  else StartGives answer (moulin_helped.deposit.Ready.help_long b y m)
/-- In each world the game answers these calls with the message of the code, with no regard to roles, kinds of batch or corrupt members. -/
def Hands : Prop := ∀ (G : Setup) (k : Kit G) X u w, TakesCommittees k X u w ∧ TakesTasks k X u w ∧ TakesReplies k X u w ∧ TakesRequests k X u w
/-- On a batch with the signers i and j and the helper h, a valid signature wins after h and i have begun on its message, and does not after i and j have.
No party is corrupt. The record of starts is set by hand, and in the proof T = 3 and the task is not one that the code takes. -/
def Unexcused : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (k : Kit G) (r : Rest) (d : Drawn) (w : World G) (x : Owned G) (no : ℕ)
    (task request : Bytes) (σ : Sig) (h i j : Party G), let seat (p : Party G) : Session G := ⟨p, task, some x, .ended, none⟩
  let wins (l : List (Party G)) (b : Bool) := World.Won (Tables.of k r d) { w with signed := l.map fun p => (seat p, request) } b (.forged no (part request 2) σ)
  k.Ok ∧ Laid G ∧ G.corrupt = ∅ ∧ w.shares[no]? = some x ∧ (∀ p, World.keepers (seat p) = {i, j}) ∧ h ≠ i ∧ h ≠ j ∧ i ≠ j ∧ ∀ b, wins [h, i] b ∧ ¬ wins [i, j] b
/-- Outside the event on key consistency, each line of shares has one secret. Naming it wins under each reported share of the line, and more than f honest members
of that share's committee, from the same session, hold points that give it with its autocorrelation. The key test and the tags are not read. -/
def Whole : Prop := ∀ (G : Setup) (X : Tables) (w : World G), G.Ok → ¬ w.Broken X () → ∀ root, ∃ s, ∀ n ∈ w.reported, ∀ x ∈ w.shares.reverse[n]?, x.root = root →
  (∀ no b, w.shares[no]? = some x → w.Won X b (.key no s)) ∧ ∃ key v, (∃ y, World.Reads X x key y) ∧ ∀ S ⊆ G.members key.committee \ G.corrupt, G.f key.committee < #S →
    (∀ j ∈ S, ∃ z ∈ w.shares, z.party = j ∧ z.made = x.made ∧ World.Reads X z key (v j)) ∧
    MoulinMajority.cut (2944, 1280) (MoulinMajority.through G.point S v 0) = keyAndGram (G.params key.committee).row s
end Refine.Helped
