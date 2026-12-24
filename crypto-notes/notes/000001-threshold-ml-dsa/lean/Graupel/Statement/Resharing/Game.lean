import Graupel.Statement.Game
import Graupel.Statement.Resharing.Steps
/-! # Graupel across resharing in the security game for threshold signatures

The scheme puts the dealer, the lasting keys and the parties' steps into the game of Common.Threshold. Corruption is
static, and the committees are fixed at the start. The goal covers the key as long as each committee toward which a
move was agreed has fewer corrupt parties than its threshold. A move is agreed once the parties that were asked for it
in one request reach the threshold together with the corrupt ones, also if they refuse the request, hold no share or are asked toward a committee off
the line. A forgery after such a loss does not count. A message counts as signed as in the claims on signing, once
all honest signers of one request have reached the moment with the same inputs, and only if this request names a
committee on the key's line: each move toward it was agreed by the committee before it, and ended at an honest new party.

A party that serves two committees is two machines, each with its own keys. Machines with one number share one build
(see Evaluator). The set-up makes the ML-KEM keys of corrupt
parties too, and each new party has the table from the start. A machine refuses to store a second share, so a move that
failed at some parties is repeated toward a new committee. The specification asks for this check, and the crate makes
it on the names of stored records that its caller lists. The checks at admission on ML-KEM keys (valid, and none twice), and on the threshold and size of the old
group key at a new party, are not modelled. A party may run one request many times, which the specification does not
allow. A new party's other runs go on after it stores a share, while the specification ends them. Old shares are not erased. The tags on the new handle are
sent, and their test, with the mark that it leads to, is left out.
Reshare/Last has this test. -/
noncomputable section
namespace Graupel.Reshare
open Classical Finset Function Common Common.Threshold
open Common (Closed)
variable {E : Evaluator} {L : Line} {kem : Kem} {CT EK : Type}

/-- A command names a task or a batch with some attempts, or the old signers with the name of their group key, which is its
hash. Request.handle and Secrets.handle hold this name, and not the handle of round 7. -/
abbrev types (L : Line) (EK : Type) : Types where
  Id := Seat L
  Card := Seat L
  Pub := Table × (Seat L → EK)
  Key := PK
  Msg := Bytes
  Sig := Sig
  Aux := (Task ⊕ Digest × Finset Attempt) ⊕ Finset Party × Digest
  Mark := Digest
/-- Any t r of the parties 0 to n r - 1 of committee r sign. The label is the order number. -/
def committee (r : L.Place) : Committee (types L EK) := ⟨L.t r, {s | s.1 = r ∧ s.2.val < L.n r}, r⟩
/-- What a step reads: an input of signing, a request to reshare, or a message of a run of resharing. -/
inductive Action (L : Line) (CT : Type) | sign (x : Input) | start (q : Request L) | msg (x : Msg CT)
/-- A request to sign must name the party's key and committee, and a request to reshare two committees of the line. -/
def action (c : Core E L) : Command (types L EK) ⊕ Input ⊕ Msg CT → Option (Action L CT)
  | .inl (.other (.inl (.inl t))) => some (.sign (.start t))
  | .inl (.sign ⟨h, signers, msg, .inl (.inr (rid, I))⟩) =>
      if h = ⟨c.table.pk, committee c.seat.1⟩ ∧ ∀ s ∈ signers, s.1 = c.seat.1 then
        some (.sign (.sign (signers.image (·.2)) rid I msg)) else none
  | .inl (.reshare h new (.inr (S, d))) => let q : Request L := ⟨.ofNat _ h.com.label, d, S, .ofNat _ new.label⟩
      if h = ⟨c.table.pk, committee q.old⟩ ∧ new = committee q.new then some (.start q) else none
  | .inl _ | .inr (.inl (.start _)) | .inr (.inl (.sign ..)) => none
  | .inr (.inl x) => some (.sign x)
  | .inr (.inr x) => some (.msg x)
/-- The calls of the signing code. -/
def signing : (x : Call E) → Steps E L CT x.Ans
  | .oracle z => call (Ask.oracle (.inl z)) | .hash x => call (Ask.hash (.inl x)) | .prf j x => keys (.sign j x)
/-- An old signer deals from the sharing that the request names, and a new party joins while it holds no share. -/
def Core.role (c : Core E L) (q : Request L) : Option Number :=
  if c.seat.1 = q.old ∧ c.seat.2 ∈ q.signers ∧ c.held.map (·.secrets.handle) = some q.handle then some (oldNo c.seat.2)
  else if c.seat.1 = q.new ∧ c.seat.2.val < L.n q.new ∧ c.held.isNone then some (newNo c.seat.2) else none
/-- One step of run r. -/
def Core.step (c : Core E L) (r : ℕ) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) :
    Steps E L CT ((Output ⊕ Reply CT) × Core E L) :=
  let refuse := pure (.inr .refused, c)
  match action c x with
  | none => refuse
  | some (.sign x) => c.held.elim refuse fun s =>
      (fun y => (.inl y.1, { c with held := some y.2 })) <$> (Graupel.step s r x).via signing
  | some (.start q) => if q.Admits then (c.role q).elim refuse fun me => Prod.map .inr id <$> greet c r q me else refuse
  | some (.msg x) => Prod.map .inr id <$> advance c r x
/-- A party notes a release when it opens its commitments to w, and the key when it stores a share. -/
def notes (pk : PK) : Output ⊕ Reply CT → List (Note (types L EK))
  | .inl (.openers view ..) => [.release view] | .inr (.stored _) => [.key pk] | _ => []
variable (F : Prims E L kem.CT)
/-- Committee r with the encapsulation keys of its parties. -/
def roster (ek : Seat L → kem.EK) (r : L.Place) : RunInput L :=
  .committee (L.t r) (L.n r) r (((List.finRange 128).take (L.n r)).map fun i => kem.encode (ek (r, i)))
/-- The machines at the start, where committee 0 holds the shares x. -/
def cores (ek : Seat L → kem.EK) (table : Table) (x : Party → RQ) (s : Seat L) : Core E L :=
  ⟨s, table, fun r => F.hash (.inr (roster ek r)), if s.1 = 0 then some ⟨⟨s.2, L.t 0, L.n 0, table, F.hash (.inl (.sharing table.toPublished (L.t 0) (L.n 0))),
    x s.2, 0⟩, fun _ => .idle, fun _ => none⟩ else none, fun _ => .idle⟩
variable (L) in
/-- The dealer's table, and its shares of the opening key on a random polynomial of degree t 0 - 1. -/
def dealt : Prog Oracle Oracle.Ans (Table × (Party → RQ)) := do
  let κ ← keyGen; let a ← sample (unif (Fin (L.t 0 - 1) → RQ))
  pure (κ.table, fun i => ringElement κ.ok + ∑ k, point i ^ (k.val + 1) • a k)
variable (L kem) in
/-- Each machine's ML-KEM keys and secret hk, and a key for each pair i ≤ j of committee 0. Until a later machine stores
a share, hk fills the places of its stored keys, which no step reads. -/
def rings : Closed ((Seat L → kem.EK) × (Seat L → Ring kem)) := do
  let k ← each (L.last + 1) fun _ => each 128 fun _ => sample kem.keygen
  let hk ← sample (unif (Seat L → Key)); let K ← sample (unif (Party × Party → Key))
  pure (fun s => (k s.1 s.2).1, fun s => ⟨(k s.1 s.2).2, hk s,
    fun j => if s.1 = 0 then K (min s.2 j, max s.2 j) else hk s, fun _ _ => none, fun _ _ => 0⟩)
/-- How the calls of a party's code are answered. -/
def answer (ek : Seat L → kem.EK) (i : Party) :
    (x : Ask E L kem.CT) → Ring kem → Prog Oracles Oracles.Ans (x.Ans × Ring kem)
  | .oracle z, g => (·, g) <$> call z
  | .hash x, g => pure (F.hash x, g)
  | .key x, g => pure (Ring.answer F ek i x g)
/-- The scheme. A machine's state holds its core, its key store and all encapsulation keys, and a step that starts a batch
or a run of resharing draws its fresh string itself. -/
def scheme : Scheme (types L kem.EK) Oracles Oracles.Ans where
  In := Input ⊕ Msg kem.CT
  Out := Output ⊕ Reply kem.CT
  State := Core E L × Ring kem × (Seat L → kem.EK)
  setup := do
    let k ← (rings L kem).via (·.elim); let d ← (dealt L).via fun z => call (Sum.inl z)
    pure ((d.1, k.1), fun s => (cores F k.1 d.1 d.2 s, k.2 s, k.1), ())
  card _ s := s
  given pub h := h = ⟨pub.1.pk, committee 0⟩
  coins := pure ()
  step _ r x _ m := onOracles <| (fun y => ((y.1.1, notes m.1.table.pk y.1.1), y.1.2, y.2, m.2.2)) <$>
    (m.1.step r x).serve (answer F m.2.2 m.1.seat.2) m.2.1
  ideal _ _ x := x.elim
  verify _ pk msg σ := accepts (fun x => call (Sum.inl (Oracle.H x))) 55 pk msg σ

/-! ## The model -/
variable {F} (w : Log (scheme F))
/-- Blocks and attempts are counted as in the claim on signing, over all committees. -/
def blocks : ℕ := (w.events.map fun | .step _ _ (.inl (.other (.inl (.inl t)))) .. => t.extra.val + 1 | _ => 0).sum
/-- The attempts that honest parties were asked to open, each named by its batch and number. -/
def attempts : Set (Digest × Attempt) :=
  {x | ∃ i run r I, w.Started i run (.sign r) ∧ r.aux = .inl (.inr (x.1, I)) ∧ x.2 ∈ I}
/-- The requests to reshare, counted at each honest party. -/
def requests : ℕ := (w.events.map fun | .step _ _ (.inl (.reshare ..)) .. => 1 | _ => 0).sum
variable (F)
/-- Static corruption, with at most 2 ^ 64 blocks, 2 ^ 60 attempts and 2 ^ 32 requests to reshare. -/
def model : Model (scheme F) where
  tolerates c B := #B < c.T
  allows w i run x := let w' := w.add (.step i run x (Sum.inr Reply.refused) [])
    blocks w' ≤ 2 ^ 64 ∧ (attempts w').ncard ≤ 2 ^ 60 ∧ requests w' ≤ 2 ^ 32
/-- An adversary of the game, which ends with a forgery. -/
abbrev Adversary := Threshold.Adversary (scheme F) (Forgery (types L kem.EK))
variable {F} in
/-- In one run on the request r, the machine c opened its commitments on the view y.1, answered the openers y.2.1 in
step W2, and answered the values y.2.2 in step W3 for one attempt or more. -/
def Finished (w : Log (scheme F)) (y : Digest × (Attempt → ByParty Opener) × ByAttempt (Fin P4)) (c : Seat L)
    (r : Threshold.Request (types L kem.EK)) : Prop := (∃ a, (y.2.2 a).isSome) ∧ ∃ run x x', w.Started c run (.sign r) ∧
  w.Noted c run (.release y.1) ∧ .step c run (.inr (.inl (.openers y.2.1))) (.inl (.valueShares x)) [] ∈ w.events ∧
  .step c run (.inr (.inl (.values y.2.2))) (.inl (.responseShares x')) [] ∈ w.events
/-- In no committee on the key's line did a request for the message reach the moment at all its honest signers with the
same inputs (level 4 of the hierarchy). -/
def Unsigned : Moment → Log (scheme F) → Forgery (types L kem.EK) → Prop
  | .opened, w, f => ∀ y, (model F).New w (w.Released y) true 4 f
  | .answered, w, f => ∀ y, (model F).New w (Finished w y) true 4 f
/-- A valid signature on a message that does not count as signed. -/
def goal (moment : Moment) : Goal (scheme F) (Forgery (types L kem.EK)) := (model F).forged 4 (Unsigned F moment)
/-- The chance that `A` forges, with the machines of `C` corrupt. -/
def forge (moment : Moment) (C : Finset (Seat L)) (A : Adversary F) : ℝ :=
  (model F).adv (.random Oracles.dist) C (goal F moment) A
end Graupel.Reshare
