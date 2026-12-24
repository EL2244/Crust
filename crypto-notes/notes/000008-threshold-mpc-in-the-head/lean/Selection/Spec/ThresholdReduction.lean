import Selection.Spec.Threshold
import Selection.Spec.PreGame
/-!
# The reductions of part (a) of `thm:main`

The outer layer shares zeros and answers round 1 with random words until a request is complete. The inner layer then makes
the ticket from one call of `Fin`. Round 2 needs no linear solving: with `P` the polynomial that is 1 at 0 and vanishes on
the corrupt holders, the answer is `φ(pad) + P(i) z`. Lists stand for dictionaries.
-/
namespace Selection.Protocol
open Faest
open Faest.Prog hiding pure bind
open Faest.Group (lazily)
variable (G : Protocol) {α : Type}

/-- The interface between the layers. -/
inductive TicketQ (G : Protocol) where
  | fn (q : G.S.Query)
  | sign (msg : Bits)
  | presign (sid : Sid G) (given : Vector (Coins G) G.n)
  /-- the ticket at the digest `Y` of `msg` -/
  | ticket (sid : Sid G) (msg : Bits) (Y : G.Digest)
  /-- the challenge and the opening, if `m` is the honest signer's MAC -/
  | redeem (sid : Sid G) (i : G.Party) (msg : Bits) (Y : G.Digest) (a : G.S.Hidden) (m : G.K)

abbrev TicketApi : Sig := ⟨TicketQ G, fun
  | .fn q => G.S.All.R q
  | .sign .. => G.S.Signature
  | .presign .. => Option G.S.Pub
  | .ticket .. => G.Word
  | .redeem .. => Option (Option G.S.Ch × List G.K)⟩

/-- The entries of `fresh` for the honest signers, and those of `given` for the other holders. -/
def merge (sid : Sid G) (fresh given : Vector α G.n) : Vector α G.n :=
  .ofFn fun i => if i ∈ sid.signers ∧ i ∉ G.corrupt then fresh[i] else given[i]

/-- `P(i)` -/
def vanishing (i : G.Party) : G.K := G.corrupt.foldr (fun o acc => (1 + G.point i * (G.point o).inverse) * acc) 1

abbrev Request := Sid G × G.Quorum × G.Digest

structure Outer (G : Protocol) where
  sessions : List (Sid G × Vector (Coins G) G.n) := []
  /-- for each request, additive shares of the ticket among the honest members of its quorum -/
  parts : List ((G.Request × G.Party) × G.Word) := []

def newPart (parts : List ((G.Request × G.Party) × G.Word)) (r : G.Request) (i : G.Party) (msg : Bits) :
    Prog G.TicketApi G.Word :=
  if (G.peers r.2.1 i).all fun j => (parts.lookup (r, j)).isSome then
    .query (.ticket r.1 msg r.2.2) fun w => pure (((G.peers r.2.1 i).map fun j => (parts.lookup (r, j)).getD zeros).foldr plus w)
  else vec GF.random _

def outer (pk : G.S.PK) : (q : Call G) → Outer G → Prog G.TicketApi (G.Api.R q × Outer G) :=
  let digest msg := (G.S.others (G.digest pk msg)).lift (S := G.S.All) fun q => ask (S := G.TicketApi) (.fn q)
  fun
  | .fn q, s => .query (.fn q) fun r => pure (r, s)
  | .sign msg, s => .query (.sign msg) fun r => pure (r, s)
  | .presign sid given, s =>
    if (s.sessions.lookup sid).isSome ∨ ¬ sid.wellFormed then pure (none, s) else
    .query (.presign sid given) fun
      | none => pure (none, s)
      | some pub => do
        let coins := G.merge sid (← vec G.randomCoins G.n) given
        let sHat ← G.maskedShares sid zeros (coins[·].s)
        let xHat ← G.maskedShares sid zeros (coins[·].p)
        pure (some ⟨pub, sHat, xHat⟩, { s with sessions := (sid, coins) :: s.sessions })
  | .round1 sid i Q msg known, s =>
    match s.sessions.lookup sid with
    | none => pure (none, s)
    | some coins =>
      if i ∈ G.corrupt ∨ ¬ Q[i] ∨ ¬ G.isQuorum sid Q then pure (none, s) else do
      let Y ← digest msg
      let w ← lazily (G.newPart s.parts (sid, Q, Y) i msg) ((sid, Q, Y), i) s.parts
      pure (some (G.answer coins[i] i Q Y [known, w.1]), { s with parts := w.2 })
  | .round2 sid i msg a m, s =>
    match s.sessions.lookup sid with
    | none => pure (none, s)
    | some coins =>
      if i ∈ G.corrupt ∨ i ∉ sid.signers then pure (none, s) else do
      let Y ← digest msg
      .query (.redeem sid i msg Y a m) fun
        | none => pure (none, s)
        | some (ch, z) => pure (some (List.zipWith (· + G.vanishing i * ·) (G.S.phi ch coins[i].p) z), s)

structure Issued (G : Protocol) where
  Y : G.Digest
  a : G.S.Hidden
  macs : Vector G.K G.n
  ch : Option G.S.Ch
  z : List G.K

structure Inner (G : Protocol) where
  /-- the number of calls of `Pre` -/
  next : Nat := 0
  /-- the number of each session's presignature, its public part, and the inputs of the corrupt holders -/
  sessions : List (Sid G × Nat × G.S.Pub × Vector (Coins G) G.n) := []
  issued : List (Sid G × Issued G) := []

def compute (p : Prog G.S.All α) : Prog G.S.PreSig α := p.lift (S := G.S.All) fun q => ask (S := G.S.PreSig) (.fn q)

def inner : (q : TicketQ G) → Inner G → Prog G.S.PreSig (G.TicketApi.R q × Inner G)
  | .fn q, s => .query (.fn q) fun r => pure (r, s)
  | .sign msg, s => .query (.pre true) fun (pub : G.S.Pub) => do
    let μ ← G.compute (G.S.others (G.mu msg))
    .query (.fin s.next μ) fun r => do
      let (a, z) := Option.getD r (zeros, [])
      let (row, _) ← G.compute (G.S.challenge pub a μ)
      pure (← G.compute (G.S.others (G.S.enc pub a μ row z)), { s with next := s.next + 1 })
  | .presign sid given, s =>
    if (s.sessions.lookup sid).isSome then pure (none, s) else .query (.pre false) fun (pub : G.S.Pub) =>
    pure (some pub, { s with next := s.next + 1, sessions := (sid, s.next, pub, given) :: s.sessions })
  | .ticket sid msg Y, s =>
    match s.issued.lookup sid, s.sessions.lookup sid with
    | some x, _ => pure (x.a ++ x.macs, s)
    | none, none => pure (zeros, s)
    | none, some (j, pub, given) => do
      let μ ← G.compute (G.S.others (G.mu msg))
      .query (.fin j μ) fun r => do
        let (a, z) := Option.getD r (zeros, [])
        let (_, ch) ← G.compute (G.S.challenge pub a μ)
        let macs := G.merge sid (← vec GF.random G.n) (given.map (G.mac · a Y))
        pure (a ++ macs, { s with issued := (sid, ⟨Y, a, macs, ch, z⟩) :: s.issued })
  | .redeem sid i _ Y a m, s =>
    pure ((s.issued.lookup sid).bind fun x =>
      if (i ∈ sid.signers ∧ i ∉ G.corrupt) ∧ Y = x.Y ∧ a = x.a ∧ m = x.macs[i] then some (x.ch, x.z) else none, s)

/-- The forger in the game pre. -/
def reduction (A : G.Forger) : G.S.PreForger := fun pk => do
  let (((msg, σ), _), _) ← ((A pk).simulate (G.outer pk) {}).simulate G.inner {}
  pure (← G.compute (G.S.others (G.mu msg)), σ)

/-- Two values under one key, found in one pass: `seen` holds the first value of each key and is read once for an entry. -/
def conflict {κ β : Type} [DecidableEq κ] [DecidableEq β] : (entries seen : List (κ × β)) → Option (β × β)
  | [], _ => none
  | (k, x) :: entries, seen =>
    match seen.lookup k with
    | none => conflict entries ((k, x) :: seen)
    | some y => if x = y then conflict entries seen else some (x, y)

/-- Play the game with a key of one's own and random functions, and look for two of the messages that occurred under one
string `μ` or one digest. -/
def collisionFinder (A : G.Forger) : Prog G.S.All (G.S.PK × Bits × Bits) := do
  let (pk, (msg, _), s) ← G.withRandom (G.play A)
  let l ← mapList (fun m => do pure (m, ← G.S.others (G.mu m), ← G.S.others (G.digest pk m))) (msg :: s.hashed)
  let hit := (conflict (l.map fun (m, μ, _) => (μ, m)) []).or (conflict (l.map fun (m, _, Y) => (Y, m)) [])
  pure (pk, hit.getD ([], []))

end Selection.Protocol
