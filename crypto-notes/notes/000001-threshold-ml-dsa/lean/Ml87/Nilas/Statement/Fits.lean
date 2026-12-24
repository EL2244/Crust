import Ml87.Nilas.Statement.Blame
-- A copy of `Nilas.Statement.Fits` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas: the coordinator's tests of its ledger, along real steps

An honest party refuses to answer if its ledger is too full, and a coordinator reads a refusal as silence. So the
coordinator must ask only for answers that an honest party gives. It keeps a ledger of the sessions that it combined and
makes two tests (`specs/nilas.md`, the coordinator's steps and Schedules). Before it sends the request of Answer, the
challenge must fit its ledger with each other session that it has not combined charged `worst` (`KeyState.Fits`, the crate's
`Key::fits`). Before it sends a further Reveal, there must be room, and each session that it has tested and not combined
must pass that test again with the new session counted (`Joined.MayReveal`), since that Reveal may overtake an Answer.

`Joined.Step` joins the steps of one honest party (`Nilas.Statement.Game`) to those of an honest coordinator
(`Nilas.Statement.Coordinator`), under any fixed hash functions, any replies of the other parties and any order of
delivery. `AnswersAsked` says that along such steps the party answers each request of Answer when it arrives, that its ledger is
the coordinator's plus the charges that wait to be combined, and that `combine`'s own test of the ledger, which the
specification does not have, never stops it.

**Premises.** The run takes requests from this coordinator alone, as they were sent, and a request of Reveal passes at
most once. A request of Answer reaches the nonce that its session's Reveal bound, which the specification leaves to the
transport: one that reaches another bound nonce uses that nonce up. The coordinator counts each Reveal that it sent as open until it combines the session, also one that a party
refused or that it dropped, and it combines a session only after this party's response. A refusal at Reveal, on the cap, is
outside the claim. -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Finset Function
variable {IK : Type} {b : ℕ}

/-- **KeyState.Fits.** The challenge fits the coordinator's ledger beside `n` other open sessions, each charged `worst`. The
test `n ≤ cap` is the crate's; the specification does not have it, and the proof does not use it. -/
def KeyState.Fits (P : Params) (k : KeyState) (c : Fin 256 → ℤ) (n : ℕ) : Prop :=
  n ≤ P.cap ∧ ∀ ζ, k.ledger ζ + worst * n + charge c ζ ≤ P.B * 2 ^ 32
/-- A request of Reveal, as the coordinator keeps it. -/
structure Job (b : ℕ) where (e : Session b) (salt : Salt) (ctx M : Bytes)
/-- One party's run and the coordinator. Sessions are numbered from 0 in the order of their Reveals. The coordinator holds
its key, the number of Reveals sent, their requests, the challenge and the request of Answer of each tested session, and
the sessions combined. Beside the run stand the nonce that it bound for a session and the sessions that it answered. -/
structure Joined (IK : Type) (b : ℕ) where
  (r : Run IK b) (k : KeyState) (sent : ℕ) (job : ℕ → Option (Job b)) (asked : ℕ → Option (Asked b × List Seed))
  (combined : Finset ℕ) (nonce : ℕ → Option ℕ) (answered : Finset ℕ)
/-- The sessions whose Reveal was sent and that were not combined. -/
def Joined.open (x : Joined IK b) : ℕ := x.sent - #x.combined
/-- The charge of a tested session. -/
def Joined.charge (x : Joined IK b) (s : ℕ) (ζ : Fin 128) : ℕ := (x.asked s).elim 0 fun q => ShortLived.charge q.1.c ζ
/-- **The rule on a further Reveal.** There is room beside the open sessions, and each session that was tested and not
combined passes the test again with one more open. The second part is left out if `again` is false, for a control. -/
def Joined.MayReveal (P : Params) (again : Bool) (x : Joined IK P.b) : Prop := x.k.RoomBeside P x.open ∧
  (again → ∀ s q ops, x.asked s = some (q, ops) → s ∉ x.combined → x.k.Fits P q.c x.open)
/-- A run that has revealed and answered nothing. -/
def Run.Fresh (r : Run IK b) : Prop := r.Tidy ∧ r.count = 0 ∧ r.answered = 0 ∧ r.ledger = 0
/-- The start: a fresh run holds the coordinator's new key of `T` signers, and no session has begun. -/
def Joined.Start (P : Params) (O : Oracles IK P.b) (x : Joined IK P.b) : Prop := ∃ r k i s,
  x = ⟨r, k, 0, fun _ => none, fun _ => none, ∅, fun _ => none, ∅⟩ ∧ Holds O k i s r ∧ r.Fresh ∧ k.ledger = 0 ∧ k.S.length = P.T
/-- One step. The coordinator sends a Reveal, tests a challenge and sends the request of Answer, or combines; a session
counts as combined if `combine` did not stop on the coordinator's own input or ledger. The party takes a request of Reveal
with the nonce that its application names, takes a request of Answer, or makes a nonce. -/
inductive Joined.Step (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (Bd : Bounds) (again : Bool) (x : Joined IK P.b) :
    Joined IK P.b → Prop
  | send cms salt ctx M e req : x.MayReveal P again → x.k.reveal P O a cms salt ctx M = .ok (e, req) →
      Step P O a Bd again x { x with sent := x.sent + 1, job := update x.job x.sent (some ⟨e, salt, ctx, M⟩) }
  | test s j ops q : x.job s = some j → x.asked s = none → Session.answer P O a x.k j.e ops = .ok q →
      x.k.Fits P q.1.c (x.open - 1) → Step P O a Bd again x { x with asked := update x.asked s (some q) }
  | combine s q ops zs : x.asked s = some (q, ops) → s ∈ x.answered → s ∉ x.combined →
      Step P O a Bd again x { x with k := (x.k.combine P a Bd q zs).1, combined :=
        if ∃ why, (x.k.combine P a Bd q zs).2 = .error (unblamed why) then x.combined else insert s x.combined }
  | reveal s j n y : x.job s = some j → x.nonce s = none →
      Gives O (reveal P a n j.salt j.e.ds j.e.sum j.ctx j.M x.r) y →
      Step P O a Bd again x { x with r := y.2, nonce := if y.1.isOk then update x.nonce s (some n) else x.nonce }
  | answer s n q ops y : x.asked s = some (q, ops) → x.nonce s = some n → Gives O (answer P a n ops x.r) y →
      Step P O a Bd again x { x with r := y.2, answered := if y.1.isOk then insert s x.answered else x.answered }
  | commit y op z : Gives O (commit P a y op x.r) z → Step P O a Bd again x { x with r := z.2 }
/-- The states that steps reach from a start. -/
def Joined.Reached (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (Bd : Bounds) (again : Bool) (x : Joined IK P.b) : Prop :=
  ∃ x₀, Joined.Start P O x₀ ∧ Relation.ReflTransGen (Joined.Step P O a Bd again) x₀ x

/-- **The start is met.** A run is fresh at Offer and stays so through Open, Finish and Commit, and a new key's ledger is
empty. (`OneHonestKey` gives `Holds`, and `Forms` the length of the signer set.) -/
def Begins : Prop := ∀ (IK : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat),
  (∀ p (L : Committee IK) i s op x, Gives O (offer P a p L i s op) x → x.1.Fresh) ∧
  (∀ r : Run IK P.b, r.Fresh → (∀ S ds salt sum terms x, Gives O («open» P S ds salt sum terms r) x → x.2.Fresh) ∧
    (∀ ops x, Gives O (finish P a ops r) x → x.2.Fresh) ∧ ∀ y op x, Gives O (commit P a y op r) x → x.2.Fresh) ∧
  ∀ (L : Committee IK) (o : Opening) ops k ops', o.finish P O L ops = .ok (k, ops') → k.ledger = 0
/-- **An honest party answers what an honest coordinator asks.** In each state that the steps reach, with the rule on
further Reveals: the party's ledger is the coordinator's plus the charges of the sessions that it answered and that were
not combined; the party answers each tested session that it revealed and has not answered; and `combine` does not stop on
the ledger. -/
def AnswersAsked : Prop := ∀ (IK : Type) (P : Params) (O : Oracles IK P.b) (a : Rho × Mat) (Bd : Bounds) (x : Joined IK P.b),
  x.Reached P O a Bd true →
  (∀ ζ, x.r.ledger ζ = x.k.ledger ζ + ∑ s ∈ x.answered \ x.combined, x.charge s ζ) ∧
  ∀ s q ops, x.asked s = some (q, ops) →
    (∀ n, x.nonce s = some n → s ∉ x.answered → ∃ z r', Gives O (answer P a n ops x.r) (.ok z, r')) ∧
    (s ∉ x.combined → ∀ zs, (x.k.combine P a Bd q zs).2 ≠ .error (unblamed .budget))
/-- Both claims. -/
def CoordinatorFits : Prop := Begins ∧ AnswersAsked
end Nilas
