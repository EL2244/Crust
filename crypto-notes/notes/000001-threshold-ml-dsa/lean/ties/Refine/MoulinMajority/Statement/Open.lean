import Refine.MoulinMajority.Statement.Game
open MoulinMajority
/-! # What the game on the code lets through, what it keeps, and what it excuses

The bounds would also hold in a game that bars calls, forgets shares or excuses more messages. These claims fix these ends. -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le
open Classical Finset Common Aeneas.Std moulin_majority
variable {G : Setup} (k : Kit G) (X : Tables) (u : Fin 2 → Fin 64 → Fin 256) (w : World G)

/-- The move r shows an abort of the call as heard says, and the world breaks if the call does not return. -/
def ShowsAborts {β : Type} (r : Option Bytes × World G) (call : Result β) (abort : β → Option Abort) : Prop :=
  (∀ x a, call = .ok x → abort x = some a → r.1 = heard a) ∧ ((∀ x, call ≠ .ok x) → r.2.broke)
/-- Complaints are shown with their index, and only six kinds of abort are shown as silence. -/
def Hears : Prop := (∀ i, heard (.Complaint i) = some [_root_.Rust.byte i]) ∧
  ∀ a, heard a = none → a ∈ [Abort.Task, .OutOfTurn, .Malformed, .OwnEntryChanged, .FalseTag, .Missing]
/-- If the first call returns a state and a message, the attacker gets the message and the session e opens on this state. -/
def FirstGives {σ : Type} (r : Option Bytes × World G) (e : σ → Session G) (call : Result (core.result.Result (σ × alloc.vec.Vec U8) Abort)) : Prop :=
  (∀ s m, call = .ok (.Ok (s, m)) → r.1 = some (bytes m.val) ∧ r.2.sessions = w.sessions ++ [e s]) ∧ ShowsAborts r call fun | .Err a => some a | _ => none
/-- The same for a round of session c, which goes on as e says. After a last round P holds of the state and the value. -/
def RoundGives {σ τ : Type} (r : Option Bytes × World G) (c : ℕ) (e : σ → Session G) (P : σ → τ → Prop) (call : Result (core.result.Result (moulin_majority.Step τ) Abort × σ)) : Prop :=
  (∀ s m, (call = .ok (.Ok (.Send m), s) → r.1 = some (bytes m.val) ∧ r.2.sessions[c]? = some (e s)) ∧ ∀ x, call = .ok (.Ok (.Done x m), s) → r.1 = some (bytes m.val) ∧ P s x) ∧
  ShowsAborts r call fun | (.Err a, _) => some a | _ => none
/-- A new committee with the T and N of the setup, the small parameter set and distinct keys, whose honest places hold their own keys, is taken if the code reads it, whatever keys its
corrupt members list, but for keys that the game drew for a host. -/
def TakesCommittees : Prop := ∀ ρ y c, let own (i : Party G) := (k.K.gen (w.seeds (k.host i))).1
  Formed (G.threshold ρ) #(G.members ρ) y → (∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2.1 ≠ y) → (G.members ρ).Nonempty →
  (∀ j ∈ G.members ρ \ G.corrupt, keyIn y j = own j) → (∀ j ∈ G.members ρ ∩ G.corrupt, ∀ i, keyIn y j ≠ own i) →
  committee.Committee.read (slice y) = .ok (some c) → let r := World.move k X u (.committee ρ y) w; r.1 = some [] ∧ r.2.committees = (ρ, y, c) :: w.committees
/-- A task goes to the first call of its kind: key generation, a batch (plain or packed, at a signer or a helper), or either side of a resharing.
Only key generation and resharing meet caps. -/
def TakesTasks : Prop := letI := X.ext; ∀ j ∉ G.corrupt, ∀ task : Bytes, task.length < 2 ^ 60 → ∀ ρ y c, w.named X (part task 3) = some (ρ, y, c) →
  let kem := arr 64#usize (w.seeds (k.host j)); let seeds := Array.make 2#usize [arr 64#usize (u 0), arr 64#usize (u 1)]
  let r := World.move k X u (.start j task) w; let room := 256 * (w.count.keying + 1) ≤ k.m
  (part task 1 = [1] → room → w.count.led < G.maxKeys → G.committee j = ρ → FirstGives w r (⟨j, task, none, .key ·, none⟩) (keygen.KeyGen.start c kem (slice task) seeds)) ∧
  ∀ x, w.shares.find? (fun x => bytes x.share.public.name.val = part task 5 ∧ G.committee x.party = ρ ∧ (G.committee j = ρ → x.party = j)) = some x →
    (part task 1 ≠ [1] → part task 1 ≠ [3] → G.committee j = ρ → FirstGives w r (⟨j, task, x, .batch ·, none⟩) (prepare.PrepareEither.start x.share (slice task) (arr _ (u 0)))) ∧
    ∀ ρ' y' c', part task 1 = [3] → room → w.named X (part task 6) = some (ρ', y', c') → ρ' ≠ ρ →
      (G.committee j = ρ → FirstGives w r (⟨j, task, x, .move ·, none⟩) (reshare.Reshare.give x.share c' kem (slice task) seeds)) ∧
      (G.committee j = ρ' → FirstGives w r (⟨j, task, x, .move ·, none⟩) (reshare.Reshare.take x.share.public c' kem (slice task) seeds))
/-- A reply goes to the round of its session, unless it is a first reply that repeats an identifier of the party. A share that a last round returns is stored, under the identifier
of its key generation or the origin of the share that the resharing started on, and a last echo that passes reports it. -/
def TakesReplies : Prop := letI := X.ext; ∀ c e, w.sessions[c]? = some e → ∀ y : Bytes, y.length < 2 ^ 60 →
  let id := e.id.getD (List.ofFn (X.call (.hash (sessionInput e.task y)))); (e.id = none → ∀ e' ∈ w.sessions, e'.party = e.party → e'.id ≠ some id) →
  let r := World.move k X u (.reply c y) w; let at' (s : Stands) : Session G := { e with stands := s, id := some id }
  let kept (x) (s : ℕ → Stands) := r.2.shares = ⟨e.party, x, (e.base.map (·.origin)).getD id, (e.base.map (·.root)).getD w.shares.length, id⟩ :: w.shares ∧
    r.2.sessions[c]? = some (at' (s w.shares.length))
  let confirms (n) (call : Result (core.result.Result Unit Abort)) := (call = .ok (.Ok ()) → n ∈ r.2.reported) ∧ ShowsAborts r call fun | .Err a => some a | _ => none
  match e.stands with
  | .key s => RoundGives r c (at' <| .key ·) (fun s x => kept x (.confirmKey s)) (keygen.KeyGen.round s (slice y) (arr _ (u 0)))
  | .move s => RoundGives r c (at' <| .move ·) (fun s x => ∀ z ∈ x, kept z (.confirmMove s)) (reshare.Reshare.round s (slice y))
  | .batch s => RoundGives r c (at' <| .batch ·) (fun _ x => ∀ b ∈ x, r.2.sessions[c]? = some (at' (.ready b)))
      (prepare.Prepare.round prepare.Either.Insts.Moulin_majorityPrepareProgram s (slice y))
  | .confirmKey s n => confirms n (keygen.KeyGen.confirm s (slice y))
  | .confirmMove s n => confirms n (reshare.Reshare.confirm s (slice y))
  | .signs b s => ∀ p, (∃ e' ∈ w.sessions[b]?, e'.stands = .ready p) → RoundGives r c (at' <| .signs b ·) (fun _ _ => True) (sign.Signing.round s p (slice y))
  | _ => True
/-- A batch that is told to stop shows what the code discloses. -/
def TakesStops : Prop := letI := X.ext; ∀ c e s, w.sessions[c]? = some e → e.stands = .batch s →
  let r := World.move k X u (.stop c) w; let call := prepare.Prepare.disclose prepare.Either.Insts.Moulin_majorityPrepareProgram s
  (∀ m, call = .ok (some m) → r.1 = some (bytes m.val)) ∧ ShowsAborts r call fun _ => none
/-- A request on any list of attempts and any message goes to the call that starts a phase, and the batch stays with what the call leaves of it. -/
def TakesRequests : Prop := letI := X.ext; ∀ c e b, w.sessions[c]? = some e → e.stands = .ready b → ∀ request : Bytes, request.length < 2 ^ 60 →
  let r := World.move k X u (.sign c request) w; let call := sign.Batch.sign b (slice request) (slice (part request 2))
  (∀ s m b', call = .ok (.Ok (s, m), b') → r.1 = some (bytes m.val) ∧ r.2.sessions = w.sessions.set c { e with stands := .ready b' } ++ [{ e with stands := .signs c s }]) ∧
  (∀ a b', call = .ok (.Err a, b') → r.2.sessions[c]? = some { e with stands := .ready b' }) ∧ ShowsAborts r call fun | (.Err a, _) => some a | _ => none
/-- The caps count starts of key generation and resharing alone, one at a time, and keys at the least honest member alone. -/
def CountsStarts : Prop := ∀ x, let n := (World.move k X u x w).2.count
  n.keying ≤ w.count.keying + 1 ∧ n.led ≤ w.count.led + 1 ∧ (n.keying ≠ w.count.keying → ∃ j task, x = .start j task ∧ (part task 1 = [1] ∨ part task 1 = [3])) ∧
  (n.led ≠ w.count.led → ∃ j task, x = .start j task ∧ part task 1 = [1] ∧ ∀ i ∈ G.members (G.committee j) \ G.corrupt, j ≤ i)
/-- No move drops a committee, a share, a report or a break, a move changes no session but the one that it names, and only a request that the code takes adds a start of a phase. -/
def KeepsRecords : Prop := letI := X.ext; ∀ x, let w' := (World.move k X u x w).2
  w.committees <:+ w'.committees ∧ w.shares <:+ w'.shares ∧ w.reported <:+ w'.reported ∧ (w.broke → w'.broke) ∧
  (∀ c < w.sessions.length, (∀ y, x ≠ .reply c y ∧ x ≠ .stop c ∧ x ≠ .sign c y) → w'.sessions[c]? = w.sessions[c]?) ∧
  ∀ p ∈ w'.signed, p ∈ w.signed ∨ ∃ c b s b', x = .sign c p.2 ∧ w.sessions[c]? = some p.1 ∧ p.1.stands = .ready b ∧ sign.Batch.sign b (slice p.2) (slice (part p.2 2)) = .ok (.Ok s, b')
/-- In each world the game hands each call to the code, with no regard to roles, kinds of batch or corrupt members. -/
def Hands : Prop := Hears ∧ ∀ (G : Setup) (k : Kit G) X u w, TakesCommittees k X u w ∧ TakesTasks k X u w ∧ TakesReplies k X u w ∧ TakesStops k X u w ∧ TakesRequests k X u w ∧
  CountsStarts k X u w ∧ KeepsRecords k X u w
/-- j is a member that the task of e lists, and in a packed batch with w signers fewer than w listed members lie below it. -/
def Signer (e : Session G) (j : Party G) : Prop := let S := {i ∈ G.members (G.committee e.party) | Fin.ofNat 256 (G.point i) ∈ (part e.task 4).tail}
  j ∈ S ∧ (part e.task 1 = [4] → #{i ∈ S | i < j} < ((part e.task 6).getD 1 0).val)
/-- In the goal on messages, a valid signature wins if each phase on its message, under a key of this origin, has an honest signer that has not begun this request, whoever else has. -/
def Unsigned : Prop := ∀ (G : Setup) (X : Tables) (w : World G) no m σ key v, ∀ x ∈ w.shares[no]?, World.Reads X x key v →
  fixed X.ora (verify MoulinMajority.hash (key.pk (X.ora (.a key.rho))) m σ) = .pure True →
  (∀ e ∈ w.signed, ∀ z ∈ e.1.base, z.origin = x.origin → part e.2 2 = m → ∃ j ∉ G.corrupt, Signer e.1 j ∧ ∀ e' ∈ w.signed, e'.1.party = j → e'.2 ≠ e.2) →
  w.Won X false (.forged no m σ)
/-- Each half of a stored share wins. -/
def Named : Prop := ∀ (G : Setup) (X : Tables) (w : World G) no b key v, ∀ x ∈ w.shares[no]?, World.Reads X x key v →
  w.Won X b (.shareModP no (MoulinMajority.both fun i => (v i).1)) ∧ w.Won X b (.shareModQ no fun i => (v i).2)
/-- Among three honest parties h, i and j, a valid signature wins after h and i have begun on its message. On a plain batch it also wins after i and j have, and does not after all three have.
On a packed batch whose helper is h it does not after i and j have. The proof takes the key, the share and the signature from a run of the code. The tasks and the record of starts are set by hand. -/
def Unexcused : Prop := System.Platform.numBits = 64 → ∃ (G : Setup) (k : Kit G) (r : Rest) (d : Drawn) (w : World G) (x : Owned G) (no : ℕ)
    (task : Bool → Bytes) (request : Bytes) (σ : Sig) (h i j : Party G), let seat (c : Bool) (p : Party G) : Session G := ⟨p, task c, some x, .ended, none⟩
  let wins (c : Bool) (l : List (Party G)) (b : Bool) := World.Won (Tables.of k r d) { w with signed := l.map fun p => (seat c p, request) } b (.forged no (part request 2) σ)
  k.Ok ∧ Laid G ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ w.shares[no]? = some x ∧ h ≠ i ∧ h ≠ j ∧ i ≠ j ∧ part (task false) 1 = [2] ∧ part (task true) 1 = [4] ∧
  (∀ c p a, Signer (seat c p) a ↔ c = false ∨ a ≠ h) ∧
  ∀ b, (∀ c, wins c [h, i] b) ∧ wins false [i, j] b ∧ ¬ wins false [h, i, j] b ∧ ¬ wins true [i, j] b
/-- Outside the event on key consistency, each line of shares has one secret. It passes the key test, naming it wins under each reported share of the line, and each set of more than f honest
members of that share's committee holds points, from the same session, that give it with its autocorrelation. -/
def Whole : Prop := ∀ (G : Setup) (X : Tables) (w : World G), G.Ok → ¬ w.Broken X () → ∀ root, ∃ s, ∀ n ∈ w.reported, ∀ x ∈ w.shares.reverse[n]?, x.root = root →
  (∀ no b, w.shares[no]? = some x → w.Won X b (.key no s)) ∧ ∃ key v, (∃ y, World.Reads X x key y) ∧ Moulin.Proof.Passes (G.params key.committee).row s ∧ ∀ S ⊆ G.members key.committee \ G.corrupt, G.f key.committee < #S →
    (∀ j ∈ S, ∃ z ∈ w.shares, z.party = j ∧ z.made = x.made ∧ World.Reads X z key (v j)) ∧
    MoulinMajority.through G.point S v 0 = MoulinMajority.keyAndGram (G.params key.committee).row s
end Refine.Moulin
