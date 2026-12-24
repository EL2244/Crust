import Selection.Proof.Threshold.Algebra
/-! The game between the two layers of the simulator, and the two hops. -/
namespace Selection.Thr
open Faest
open Faest.Prog hiding pure bind
open Protocol
variable {G : Protocol}

structure Office (G : Protocol) where
  sessions : List (Sid G × G.S.Presig × Vector (Coins G) G.n) := []
  owned : List Bits := []
  released : List (Sid G × Bits × G.Digest) := []
  /-- the messages of all tickets and MACs that were asked for, with their digests -/
  log : List (Bits × G.Digest) := []

/-- A trusted party holds the presignatures and the MAC keys. -/
def office (pk : G.S.PK) (w : G.S.Key) : (q : TicketQ G) → Office G → Prog G.S.All (G.TicketApi.R q × Office G)
  | .fn q, s => .query q fun r => pure (r, s)
  | .sign msg, s => do pure (← G.ownerSign pk w msg, { s with owned := msg :: s.owned })
  | .presign sid given, s =>
    if (s.sessions.lookup sid).isSome then pure (none, s) else do
    let pre ← G.S.others (G.S.pre pk w)
    let fresh ← vec G.randomCoins G.n
    pure (some pre.1, { s with sessions := (sid, pre, G.merge sid fresh given) :: s.sessions })
  | .ticket sid msg Y, s =>
    match s.sessions.lookup sid with
    | none => pure (zeros, s)
    | some e => pure (G.eval (G.ticket e.1.2.1 e.2) Y,
        { s with released := (sid, msg, Y) :: s.released, log := (msg, Y) :: s.log })
  | .redeem sid i msg Y a m, s =>
    match s.sessions.lookup sid with
    | none => pure (none, s)
    | some e =>
      if (i ∈ sid.signers ∧ i ∉ G.corrupt) ∧ m = G.mac e.2[i] a Y then do
        let r ← G.S.challenge e.1.1 a (← G.S.others (G.mu msg))
        pure (some (r.2, G.S.phi r.2 e.1.2.2), { s with log := (msg, Y) :: s.log })
      else pure (none, s)

def TicketQ.isRedeem : TicketQ G → Bool | .redeem .. => true | _ => false

variable (F : G.S.Functions) (pk : G.S.PK)

/-- One digest for each session, and one message for each digest. -/
def Legal (s : Office G) : Prop :=
  (∀ x ∈ s.released, ∀ y ∈ s.released, x.1 = y.1 → x.2.2 = y.2.2) ∧ ∀ x ∈ s.log, ∀ y ∈ s.log, x.2 = y.2 → x.1 = y.1

/-- `W` holds for every list of strings `μ` of messages in `M`. -/
def Over (M : Bits → Prop) (W : List Bits → Prop) : Prop := ∀ L : List Bits, (∀ μ ∈ L, ∃ msg, M msg ∧ μ = muOf F msg) → W L

def WinsOffice (s : Office G) (W : List Bits → Prop) : Prop :=
  Legal s ∧ Over F (fun msg => msg ∈ s.owned ∨ ∃ x ∈ s.released, x.2.1 = msg) W

def WinsReal (s : State G) (W : List Bits → Prop) : Prop :=
  G.singleUse s.votes = true ∧ (∀ m ∈ s.hashed, ∀ m' ∈ s.hashed, digestOf F pk m = digestOf F pk m' → m = m') ∧
    Over F (fun msg => msg ∈ s.hashed ∧ (msg ∈ s.owned ∨ G.signed s.votes msg = true)) W

variable (G)

def OuterHop : Prop := ∀ {α : Type} (F : G.S.Functions) (pk w) (A : Prog G.Api α) (W : α → List Bits → Prop),
  ex F (G.withRandom (A.simulate (G.oracles pk w) {})) (fun r => ind (WinsReal F pk r.2 (W r.1))) ≤
    ex F ((A.simulate (G.outer pk) {}).simulate (office pk w) {}) fun r => ind (WinsOffice F r.2 (W r.1.1))

def InnerHop : Prop := ∀ {α : Type} (F : G.S.Functions) (pk w) (B : Prog G.TicketApi α) (n : Nat),
  B.AtMost TicketQ.isRedeem n → ∀ W : α → List Bits → Prop,
  ex F (B.simulate (office pk w) {}) (fun r => ind (WinsOffice F r.2 (W r.1))) ≤
    ex F ((B.simulate G.inner {}).simulate (G.S.preOracles pk w) {}) (fun r => ind (W r.1.1 r.2.signed))
      + (n : Rat) / 2 ^ G.S.lam

end Selection.Thr
