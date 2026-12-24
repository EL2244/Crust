import Rime.Model.Signing
/-! # Rime in turns: the signer

The steps of proofs/rime-in-turns.md, section 2, on Rime's own keys for f + 1 of N, as a signing form for the inner game
of Rime/Model/Protocol.lean. The row's threshold t is f + 1. A set of t parties, the workers W, runs Rime's session. A
signer set S has T parties and holds W, and each other party of S approves the message by one key for each worker.

* Offer, Commit and all other steps call Rime's own step (Rime/Model/Signing.lean), with W as its signer set.
* A link is a slot that the adversary names, and it serves one session: a second Commit on it is refused. So the handle
  that Commit returns serves nothing here, and the adversary takes the next one from Offer on another link, where it
  has the same law. Each Commit thus counts one offer more than the specification needs.
* The purpose APPROVE = 15 of F at the counter p is read here as the purpose 4 at the counter 4 + p, which no other
  step reads (renamed below gives the real bytes).
* The number K of attempts is fixed with the row, and the Commit request does not name it. -/
open Common
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common
open Rime.Masked (setting Wraps Session)

/-- With gates the approval keys hide a worker's opening sd. With tags sd goes in the clear, and Sign tests the keys. -/
inductive Form | gates | tags deriving DecidableEq
variable (ρ : Row) (W : World ρ.n) (T : ℕ)
/-- A worker set: f + 1 parties. On Rime's own key each such set holds every piece. -/
abbrev Workers := SignerSet (setting ρ W)
/-- A signer set: T parties. -/
abbrev Signers := {S : Finset (Fin ρ.n) // #S = T}
/-- The input of the hash gate: gid, μ, ssid, the worker i, S, W and one key for each party of S outside W. -/
structure Gate where
  (gid : Dig) (mu : Bytes) (ssid : Dig) (i : Fin ρ.n) (S : Signers ρ T) (Wk : Workers ρ W) (keys : ↥(S.1 \ Wk.1) → Key)
/-- The inputs of the hash that sessions use: Rime's, ap = H("approval", [gid, μ]) and the gate of 48 bytes. -/
inductive Point | base (x : Masked.Point ρ W) | approval (gid : Dig) (mu : Bytes) | gate (x : Gate ρ W T)
/-- The requests: Offer, Commit, Approve with the workers and the pair, Reveal with S and W, and Sign with the workers'
openings and, with tags, the keys of the approvers. -/
inductive Req
  | offer | commit (u : Dig) (salt : Key) | approve (Wk : Workers ρ W) (ctx M : Bytes)
  | reveal (u : Dig) (S : Signers ρ T) (Wk : Workers ρ W) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx M : Bytes)
  | sign (u : Dig) (sd : Fin ρ.n → Seed) (ak : Fin ρ.n → Key)
/-- The state under a link: Rime's, whether a Commit was served, and the kept set S. -/
structure Link where (base : Masked.Link ρ W) (used : Bool) (S : Option (Signers ρ T))
variable {ρ W T}
abbrev Point.Ans : Point ρ W T → Type | base x => x.Ans | approval .. => Dig | gate _ => Seed
def Point.law : (x : Point ρ W T) → PMF x.Ans | base x => x.law | approval .. => unif _ | gate _ => unif _
abbrev Req.Rep : Req ρ W T → Type
  | offer => Dig | commit .. => Dig × Wraps ρ × Dig | approve .. => Fin ρ.n → Key | reveal .. => Seed
  | sign .. => Fin ρ.K → Option (Vec 5 Fq)
abbrev Z (ρ : Row) (W : World ρ.n) (T : ℕ) := Prog (Ask (setting ρ W) (Point ρ W T)) (Ask.Reply Point.Ans)
def H (x : Point ρ W T) : Z ρ W T x.Ans := call (Ask.h x)
def fips (y : Bytes) : Z ρ W T Out := call (Ask.f y)
/-- Rime's calls of the hashes and of F, unchanged. -/
def lift : (x : Ask (setting ρ W) (Masked.Point ρ W)) → Z ρ W T (x.Reply Masked.Point.Ans)
  | .h x => call (Ask.h (Point.base x)) | .f y => call (Ask.f y) | .own u => call (Ask.own u) | .pair j u => call (Ask.pair j u)

/-- The exchange of (purpose, counter) = (4, 4 + p) with (15, p), for p ≥ 1. -/
def exchange (x : ℕ × ℕ) : ℕ × ℕ := if x.1 = 4 ∧ 4 < x.2 then (15, x.2 - 4) else if x.1 = 15 ∧ 0 < x.2 then (4, x.2 + 4) else x
/-- F read through the exchange. A world with this function runs the real bytes. -/
def renamed (F : Prf) : Prf := fun K purpose c lab => F K (exchange (purpose, c)).1 (exchange (purpose, c)).2 lab
/-- ak = F(κ, APPROVE, p, ap)[0..32], under the key that this party shares with j. -/
def key (j p : Fin ρ.n) (ap : Dig) : Z ρ W T Key :=
  (fun b : B 80 => b.take 32) <$> call (Ask.pair j (.tag (4 + number (G := setting ρ W) p) ap))
/-- The record of a reply to Approve. It has the shape of an answer, at the place K that no attempt has. -/
def approved (msg : Bytes) : Note (setting ρ W) := .answer 0 [(ρ.K, msg)]

variable (form : Form) (g : Group (setting ρ W)) (a : Share (setting ρ W)) (room : Room)
/-- Rime's step on the link. -/
def rime (x : Masked.Req ρ W) (s : Link ρ W T) : Z ρ W T (Option x.Rep × Link ρ W T × List (Note (setting ρ W))) :=
  (fun r => (r.1, { s with base := r.2.1 }, r.2.2)) <$> (Masked.step g a room x s.base).via lift
/-- The input of the gate on the keys that the worker derives itself, one for each party of S outside W. -/
def derived (S : Signers ρ T) (c : Session ρ W) : Z ρ W T (Gate ρ W T) := do
  let ap ← H (.approval g.gid c.mu)
  let ak ← each ρ.n fun p => if p ∈ (S.1 \ c.S.1).erase a.i then key p p ap else pure 0
  pure ⟨g.gid, c.mu, c.ssid, a.i, S, c.S, (ak ·)⟩
/-- One step. Approve tests (A1), takes no state and counts as the approval (A2). Reveal tests that S holds W (V12), runs
Rime's Reveal on W, keeps S, and with gates sends sd xor gate. With tags Sign uses up its state unless each key of an
approver is the derived one. -/
def step : (x : Req ρ W T) → Link ρ W T → Z ρ W T (Option x.Rep × Link ρ W T × List (Note (setting ρ W)))
  | .offer, s => rime g a room .offer s
  | .commit u salt, s => if s.used then pure (none, s, []) else
      (fun r => (r.1, { r.2.1 with used := !r.2.2.isEmpty }, r.2.2)) <$> rime g a room (.commit u salt) s
  | .approve Wk ctx M, s => if a.i ∉ Wk.1 ∧ ctx.length < 256 then do
      let mu ← digest fips g.pk (format ctx M); let ap ← H (.approval g.gid mu)
      let ak ← each ρ.n fun i => if i ∈ Wk.1 then key i a.i ap else pure 0
      pure (some ak, s, [approved (format ctx M)])
    else pure (none, s, [])
  | .reveal u S Wk cms sum ctx M, s => if Wk.1 ⊆ S.1 then do
      let r ← rime g a room (.reveal u Wk cms sum ctx M) s
      match r.1, r.2.1.base.other with
      | some sd, some (_, some c) => do
        let gate ← if form = .gates then derived g a S c >>= fun x => H (.gate x) else pure 0
        pure (some (xor sd gate), { r.2.1 with S := some S }, r.2.2)
      | _, _ => pure r
    else pure (none, s, [])
  | .sign u sd ak, s => match form, s.base.other, s.S with
    | .tags, some (k, some c), some S => if k.1 = u then do
        let x ← derived g a S c
        if ∀ p : ↥(x.S.1 \ x.Wk.1), ak p = x.keys p then rime g a room (.sign u sd) s
        else pure (none, { s with base := { s.base with other := none } }, [])
      else pure (none, s, [])
    | _, _, _ => rime g a room (.sign u sd) s

/-- Party j replied to a Reveal or an Approve on the formatted message. -/
def Approved (l : List (Fin ρ.n × Note (setting ρ W))) (j : Fin ρ.n) (msg : Bytes) : Prop :=
  (∃ Wk ct, (j, .bind Wk ct msg) ∈ l) ∨ (j, approved msg) ∈ l
/-- At least T parties are corrupt or approved the message. The quorum win is a forgery where this fails. -/
def Quorate (T : ℕ) (l : List (Fin ρ.n × Note (setting ρ W))) (msg : Bytes) : Prop := T ≤ #{j | j ∈ W.C ∨ Approved l j msg}
/-- Rime's released attempt, with W as the signer set: some honest worker bound a session on the message, and each honest
worker answered attempt k of it on the point x. -/
def Released (l : List (Fin ρ.n × Note (setting ρ W))) (msg x : Bytes) : Prop := ∃ (Wk : Workers ρ W) (ct : Dig) (k : ℕ),
  k < ρ.K ∧ (∃ j, (j, .bind Wk ct msg) ∈ l) ∧ ∀ j ∈ Wk.1, j ∉ W.C → ∃ pts, (j, .answer ct pts) ∈ l ∧ (k, x) ∈ pts
variable (ρ W T)
/-- Rime in turns as a signing form. The last field says what excuses a forgery: a quorum, or a released attempt. -/
abbrev signer (quorum : Bool) : Signer (setting ρ W) :=
  ⟨Point ρ W T, Point.Ans, Point.law, Req ρ W T, Req.Rep, Link ρ W T, ⟨⟨none, none⟩, false, none⟩, step form,
    fun l msg x => if quorum then Quorate T l msg else Released l msg x⟩
end Rime.Turns
