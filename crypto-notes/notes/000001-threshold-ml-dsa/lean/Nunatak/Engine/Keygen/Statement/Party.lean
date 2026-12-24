import Nunatak.Engine.Keygen.Statement.Basic
/-! # An honest party of key generation

This file holds what an honest party does in one run of key generation (specs/nunatak.md, section 7), round by round, as a
program of the party (`PProg`) that calls the oracles, ML-KEM and `F` under its keys, and may stop.

**The party.** It knows its number and the roles of the run, and draws a fresh string; ML-KEM runs in the game (`kem`), with
coins of the party that the game draws. In round 0 each party broadcasts its fresh string and an encapsulation key for each
party of a higher number; in round 1 each party encapsulates to each party of a lower number and broadcasts the
ciphertexts. The run's name `sid` hashes the roles and all six broadcasts, and the pair key of two parties is the record of
`F` under their shared secret at `sid` (`derive`). Rounds 2 to 4 deal the digits and run the three proofs (`prove`,
`final₁`, `final₂`); rounds 5 to 7 open `ρ` and `t` piece by piece; round 8 sends the echoes and piece hashes; the last
delivery checks them and keeps the share. A message from round 2 on is a body with its heads (`Heads`: a signer's digest of
the dealing, and a proof's six digests if the message carries a final of it), which the receiver checks against its own, as
the design's tags do (`take`); the game carries the messages between the two honest parties on a private link.

**Pieces of `ρ` and `t` given from outside.** Each round takes a map `ext` that may give, for a piece, its part of `ρ` and
of `t`. A party of the real game gets none, and reads its own. The simulator of `Statement.Game` gives the honest parties
the parts of the piece that the corrupt party lacks, taken from the public key of the ideal game.

**Modelling choices, each the model's and not the specification's.** A party's own randomness, which the design draws from
its seed by `Own` (the seed a digest of the party's lasting identity secret and its fresh bytes) and hedges with the caller's
clock, is drawn fresh for the run: its fresh string, and its coins for each key pair and encapsulation, which the game
keeps. The party keeps `ρ`, its matrix and `t` as its public key, from which `pk` and `t₀` follow by Power2Round, and its
two pieces; the pair keys stay in its state, and the salts and the piece hash of its missing piece, which only a repair
reads, are not kept. Abort reasons are not told apart: a party that refuses an input stops. -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem}

/-- What an honest party keeps: its two pieces of the key, listed by the party that lacks them, and the public key:
`ρ`, its matrix and `t`. -/
structure Share where (pieces : Party → ModPair) (key : Nunatak.Key)

/-- The calls of an honest party: the oracles; its pair key `K_p` from the shared secret `ss` at the run's name `s`; the
record of its pair key `K_p`, whose value is `k`, at `s`; and ML-KEM with its own coins toward party `j`: its
encapsulation key for `j`, an encapsulation to `ek`, and the decapsulation of `ct` with its key for `j`. -/
inductive PCall (G : FieldQ) (κ : Kem)
  | oracle (x : Call G κ)
  | derive (p : Party) (ss : Str32) (s : Str64)
  | seed (p : Party) (k : Str32) (s : Str64)
  | keypair (j : Party)
  | encaps (j : Party) (ek : κ.EK)
  | decaps (j : Party) (ct : κ.CT)
/-- The answers to a party's calls. The real game answers `derive` by the field `pair` of `F` under `ss` at `s`, and `seed`
by `F` under `k` at `s`. -/
abbrev PCall.Reply : PCall G κ → Type
  | .oracle x => x.Reply
  | .derive .. => Str32
  | .seed .. => KRec G
  | .keypair _ => κ.EK
  | .encaps .. => κ.CT × Str32
  | .decaps .. => Str32
/-- A program of an honest party, which may stop (`failure`). -/
abbrev PProg (G : FieldQ) (κ : Kem) := OptionT (Prog (PCall G κ) PCall.Reply)
/-- One call of an oracle. -/
def ask (x : Call G κ) : PProg G κ x.Reply := OptionT.lift (call (R := PCall.Reply) (.oracle x))
/-- One call of ML-KEM or of `F`. -/
def kem (x : PCall G κ) : PProg G κ x.Reply := OptionT.lift (call (R := PCall.Reply) x)
/-- Stops unless the condition holds. -/
def need (b : Prop) : PProg G κ Unit := if b then pure () else failure

/-- The third party: `3 - i - j` for two distinct parties. -/
def third (i j : Party) : Party := -i - j
/-- The digest of the dealing at the head of a signer's first body to the other signer. -/
def Body.head : Body G → Option Str64
  | .signer δ .. => some δ
  | .signerFinal δ .. => some δ
  | _ => none

/-- What an honest party holds in one run. -/
structure PState (G : FieldQ) (κ : Kem) where
  /-- Its number, and the roles of the run. -/
  me : Party
  roles : Roles
  /-- Its fresh string. -/
  fresh : Str32
  /-- The rounds that it has answered: 9 after round 8, and 10 once it has kept its share. -/
  stage : ℕ
  /-- Whether it has stopped, at a refused input. -/
  stopped : Bool
  /-- The broadcasts of rounds 0 and 1, its own among them. -/
  heard₀ : Party → Option (Hello κ)
  heard₁ : Party → Option (Cts κ)
  /-- The run's name, and the pair keys listed by the party that lacks them, from round 2 on. -/
  sid : Str64
  keys : Party → Str32
  /-- The bodies received, by the round in which they were sent and by sender. -/
  got : ℕ → Party → Option (Body G)
  /-- Its share, once kept. -/
  kept : Option Share

/-- A party at the start of a run: its number, the roles and its fresh string. -/
def PState.init (me : Party) (roles : Roles) (fresh : Str32) : PState G κ :=
  ⟨me, roles, fresh, 0, false, fun _ => none, fun _ => none, 0, fun _ => 0, fun _ _ => none, none⟩

/-- The messages of one round: at most one for each other party. -/
abbrev Outbox (G : FieldQ) (κ : Kem) := Party → Option (Msg G κ)
/-- A map that may give, for a piece, its part of `ρ` and of `t`. -/
abbrev Over := Party → Option (Rho × Vec 6 Fq)

namespace PState
variable (st : PState G κ) (ext : Over)

/-- The party's role. -/
def role : Role := st.roles.symm st.me
/-- The party that lacks piece `K` under the roles: the pair key of `K` is `K_p` for this `p`. -/
def lacker (K : Piece) : Party := st.roles (lacking K)
/-- The letter of the piece that party `p` lacks. -/
def letter (p : Party) : Piece := (st.roles.symm p).rev
/-- The record of the party's pair key `K_p` at the run's name. -/
def valuesAt (p : Party) : PProg G κ (KRec G) := kem (.seed p (st.keys p) st.sid)
/-- The record of the pair key of piece `K` at the run's name. -/
def values (K : Piece) : PProg G κ (KRec G) := st.valuesAt (st.lacker K)
/-- The body that party `j` sent in round `r`, which must be there. -/
def body (r : ℕ) (j : Party) : PProg G κ (Body G) := match st.got r j with
  | some b => pure b
  | none => failure
/-- Takes the input of a round: it must hold a message from each party in `senders` and from no other party. -/
def expect (inbox : Outbox G κ) (senders : List Party) : PProg G κ Unit :=
  need (∀ j, j ≠ st.me → ((inbox j).isSome ↔ j ∈ senders))
/-- Keeps the body `b` that party `j` sent in round `r`. -/
def keep (r : ℕ) (j : Party) (b : Body G) : PState G κ := { st with got := update st.got r (update (st.got r) j (some b)) }

/-! ### Values of the dealing -/

/-- The parts `x_K` of the digits from the pair key of piece `K`. -/
def digits (K : Piece) : PProg G κ Digits := do pure (← st.values K).digit
/-- `o⁽¹⁾`, from the pair key of piece `A`. -/
def dealtOne : PProg G κ Dealt := do pure (← st.values 0).dealt
/-- The piece `s_K` from the pair key of piece `K`, for `K = A` or `B`. -/
def seedPiece (K : Piece) : PProg G κ ModPair := do pure (← st.values K).piece
/-- `o⁽²⁾` as the dealer computes it. -/
def dealtTwoAtD : PProg G κ Dealt := do pure (dealtTwo (← st.digits 0) (← st.digits 1) (← st.dealtOne))
/-- `o⁽²⁾` as `E₂` received it. -/
def dealtTwoAtE₂ : PProg G κ Dealt := do
  let .dealt o _ ← st.body 2 (st.roles 0) | failure
  pure o
/-- A signer's digest of the dealing, `Digest` of its dealt values `o` under the key of one use of piece `K`. -/
def held (K : Piece) (o : Dealt) : PProg G κ Str64 := do ask (.digest (← st.values K).held (.held o))
/-- `d₁` as `E₂` received it. -/
def dOneAtE₂ : PProg G κ ModPair := do
  let .signer _ d _ ← st.body 2 (st.roles 1) | failure
  pure d
/-- `d₂` as `E₁` received it. -/
def dTwoAtE₁ : PProg G κ ModPair := do
  let .signerFinal _ d _ _ ← st.body 3 (st.roles 2) | failure
  pure d
/-- `d₁` as `E₁` computes it. -/
def dOneAtE₁ : PProg G κ ModPair := do pure (dOf (← st.dealtOne) (← st.digits 2) (← st.seedPiece 0))
/-- `d₂` as `E₂` computes it. -/
def dTwoAtE₂ : PProg G κ ModPair := do pure (dOf (← st.dealtTwoAtE₂) (← st.digits 2) (← st.seedPiece 1))
/-- The piece `s_C` as a signer forms it from `d₁` and `d₂`. -/
def pieceCAt : PProg G κ ModPair := do
  if st.role = 1 then pure (pieceC (← st.dOneAtE₁) (← st.dTwoAtE₁) (← st.digits 2))
  else pure (pieceC (← st.dOneAtE₂) (← st.dTwoAtE₂) (← st.digits 2))
/-- The party's piece `p` of the key, for a piece `p` that it holds. -/
def piece (p : Party) : PProg G κ ModPair := if st.letter p = 2 then st.pieceCAt else st.seedPiece (st.letter p)

/-! ### The three proofs

Proof `0` is the dealer's, proof `1` is `E₁`'s and proof `2` is `E₂`'s. Its prover shares the stream `ST₁` with the first
verifier and the stream `ST₂` with the second, each under their pair key, and the salt is the key of one use of the prover
and the second verifier; in a signer's proof it is the first 32 bytes of the digest of the prover's digest of the dealing
under that key. Digest `i` reads the run's name, the proof's number and the place `i`. The chain of coins starts with the
first digest, whose stream gives the weights, then takes the first 32 bytes of that stream, and for each level its digest;
each point joins the chain after it is drawn. -/

/-- The letter of the pair key of a proof's prover and first verifier: `A` for proofs 0 and 1, `B` for proof 2. -/
def firstPair : Fin 3 → Piece | 0 => 0 | 1 => 0 | _ => 1
/-- The letter of the pair key of a proof's prover and second verifier: `B` for proof 0, `C` for the signers' proofs. -/
def secondPair : Fin 3 → Piece | 0 => 1 | _ => 2
/-- The salt of proof `p`, where `δ` is the digest of the dealing of a signer that proves. -/
def saltOf (p : Fin 3) (δ : Str64) : PProg G κ Str32 := do
  let k := (← st.values (secondPair p)).salt p
  if p = 0 then pure k else ask (.salt k δ)
/-- The stream `ST₁` of proof `p`. -/
def streamOf (p : Fin 3) : PProg G κ (Tape G) := do pure ((← st.values (firstPair p)).proof p)
/-- The first draw `pv` of the stream `ST₂` of proof `p`. -/
def pvOf (p : Fin 3) : PProg G κ G.E := do pure ((← st.values (secondPair p)).proof p 0)
/-- The weights and the five points of a proof from its six digests, by the chain. -/
def coinsOf (g : Fin 6 → Str64) : PProg G κ ((ℕ → G.E) × (Fin 5 → G.E)) := do
  let (w, pre, _) ← ask (.chain st.sid [.dg (g 0)])
  let h₁ : List (ChainItem G) := [.dg (g 0), .pre pre, .dg (g 1)]
  let p₁ := (← ask (.chain st.sid h₁)).2.2
  let h₂ := h₁ ++ [.pt p₁, .dg (g 2)]
  let p₂ := (← ask (.chain st.sid h₂)).2.2
  let h₃ := h₂ ++ [.pt p₂, .dg (g 3)]
  let p₃ := (← ask (.chain st.sid h₃)).2.2
  let h₄ := h₃ ++ [.pt p₃, .dg (g 4)]
  let p₄ := (← ask (.chain st.sid h₄)).2.2
  let h₅ := h₄ ++ [.pt p₄, .dg (g 5)]
  let p₅ := (← ask (.chain st.sid h₅)).2.2
  pure (weightSeq w, ![p₁, p₂, p₃, p₄, p₅])
/-- The prover of proof `p` on the tables `u, l₁, v, l₂`, with the statement `stmt`: it runs the five levels in one go under
Fiat–Shamir, and gives its levels for the second verifier and its six digests for the first. -/
def prove (p : Fin 3) (u l₁ v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) :
    PProg G κ (Levels G × (Fin 6 → Str64)) := do
  let salt ← st.saltOf p δ
  let st₁ ← st.streamOf p
  let pv ← st.pvOf p
  let s := st.sid
  let g₀ ← ask (.digest salt (.statement s p stmt))
  let (w', pre, _) ← ask (.chain s [.dg g₀])
  let w := weightSeq w'
  let lv (pts : Fin 5 → G.E) (i : Fin 5) : Vals G := cut (Check.level G.φ G.nodes (shape p) u v l₁ l₂ w (seq st₁) pv pts i)
  let m₁ := lv 0 0
  let g₁ ← ask (.digest salt (.level s p 1 m₁))
  let h₁ : List (ChainItem G) := [.dg g₀, .pre pre, .dg g₁]
  let p₁ := (← ask (.chain s h₁)).2.2
  let m₂ := lv ![p₁, 0, 0, 0, 0] 1
  let g₂ ← ask (.digest salt (.level s p 2 m₂))
  let h₂ := h₁ ++ [.pt p₁, .dg g₂]
  let p₂ := (← ask (.chain s h₂)).2.2
  let m₃ := lv ![p₁, p₂, 0, 0, 0] 2
  let g₃ ← ask (.digest salt (.level s p 3 m₃))
  let h₃ := h₂ ++ [.pt p₂, .dg g₃]
  let p₃ := (← ask (.chain s h₃)).2.2
  let m₄ := lv ![p₁, p₂, p₃, 0, 0] 3
  let g₄ ← ask (.digest salt (.level s p 4 m₄))
  let h₄ := h₃ ++ [.pt p₃, .dg g₄]
  let p₄ := (← ask (.chain s h₄)).2.2
  let m₅ := lv ![p₁, p₂, p₃, p₄, 0] 4
  let g₅ ← ask (.digest salt (.level s p 5 m₅))
  pure (![m₁, m₂, m₃, m₄, m₅], ![g₀, g₁, g₂, g₃, g₄, g₅])
/-- The first verifier's final of proof `p`, from its tables `u, l₁` and the six digests that the prover sent it. -/
def final₁ (p : Fin 3) (u l₁ : ℕ → Fq) (g : Fin 6 → Str64) : PProg G κ (Final G) := do
  let (w, pts) ← st.coinsOf g
  pure (Check.pair₁ G.φ G.nodes (shape p) u l₁ w (seq (← st.streamOf p)) pts, pts 4)
/-- The six digests of proof `p` that the second verifier makes from the statement and the levels that it received. -/
def digestsOf (p : Fin 3) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) : PProg G κ (Fin 6 → Str64) := do
  let salt ← st.saltOf p δ
  let s := st.sid
  pure ![← ask (.digest salt (.statement s p stmt)), ← ask (.digest salt (.level s p 1 (lv 0))),
    ← ask (.digest salt (.level s p 2 (lv 1))), ← ask (.digest salt (.level s p 3 (lv 2))),
    ← ask (.digest salt (.level s p 4 (lv 3))), ← ask (.digest salt (.level s p 5 (lv 4)))]
/-- The second verifier's final of proof `p`, from its tables `v, l₂`, the statement and the levels that it received: it
makes the digests itself. -/
def final₂ (p : Fin 3) (v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) : PProg G κ (Final G) := do
  let (w, pts) ← st.coinsOf (← st.digestsOf p δ stmt lv)
  pure (Check.pair₂ G.φ G.nodes (shape p) v l₂ w (fun i => seq (lv i)) (← st.pvOf p) pts, pts 4)
end PState
/-- The test of a proof on the first verifier's final `a` and the second's `b`: equal last points, and `û v̂ = ĝ₁ + ĝ₂`. The
two verifiers' digests were compared before, in the heads of the message that carried the final. -/
def Passes (a b : Final G) : Prop := a.2 = b.2 ∧ Check.test a.1 b.1
/-- The proof whose final a message of round `r` from the party in role `a` to the one in role `b` carries: proof 0 between
the signers and proof 1 between `D` and `E₂` in round 3, proof 2 between `D` and `E₁` in round 4. -/
def finalOf (r : ℕ) (a b : Role) : Option (Fin 3) :=
  if r = 3 ∧ a ≠ 0 ∧ b ≠ 0 then some 0
  else if r = 3 ∧ (a = 2 ∨ b = 2) then some 1
  else if r = 4 ∧ a ≠ 2 ∧ b ≠ 2 then some 2
  else none
/-- Levels of proof `p` are zero past the count of each level, as the lengths of the design's messages make them. -/
def LevelsFit (p : Fin 3) (lv : Levels G) : Prop :=
  ∀ (i : Fin 5) (k : Fin 128), Check.count (shape p).sum i ≤ k → lv i k = 0
/-- The levels that a body holds, with the number of their proof. -/
def Body.levels : Body G → Option (Fin 3 × Levels G)
  | .dealt _ lv => some (0, lv)
  | .signer _ _ lv => some (1, lv)
  | .signerFinal _ _ lv _ => some (2, lv)
  | _ => none

namespace PState
variable (st : PState G κ) (ext : Over)

/-! ### Digests of the dealing, and the finals that each party makes -/

/-- The digest of the dealing of the signer in role `r` (1 or 2), as this party knows it: the dealer and that signer compute
it, and the other signer reads it at the head of that signer's first body. -/
def delta (r : Role) : PProg G κ Str64 :=
  if st.role = 0 ∨ st.role = r then
    (if r = 1 then do st.held 0 (← st.dealtOne)
     else do st.held 1 (← if st.role = 0 then st.dealtTwoAtD else st.dealtTwoAtE₂))
  else do
    let some d := (← st.body (if r = 1 then 2 else 3) (st.roles r)).head | failure
    pure d
/-- The dealer's final of proof 1, from the digests that `E₁` sent. -/
def dealerFinal₁ : PProg G κ (Final G) := do
  let .digests g ← st.body 2 (st.roles 1) | failure
  st.final₁ 1 (uOf (← st.dealtOne)) (negPiece (← st.seedPiece 0)) g
/-- The dealer's final of proof 2, from the digests that `E₂` sent. -/
def dealerFinal₂ : PProg G κ (Final G) := do
  let .digestsFinal g _ ← st.body 3 (st.roles 2) | failure
  st.final₁ 2 (uOf (← st.dealtTwoAtD)) (negPiece (← st.seedPiece 1)) g
/-- `E₁`'s final of proof 0, from the digests that `D` sent. -/
def firstFinal₀ : PProg G κ (Final G) := do
  let .digests g ← st.body 2 (st.roles 0) | failure
  st.final₁ 0 (u₀ (← st.digits 0)) (negDealt (← st.dealtOne)) g
/-- `E₁`'s final of proof 2, from what `E₂` sent. -/
def firstFinal₂ : PProg G κ (Final G) := do
  let .signerFinal δ d lv _ ← st.body 3 (st.roles 2) | failure
  st.final₂ 2 (vOf (← st.digits 2)) (negPiece d) δ (.inr d) lv
/-- `E₂`'s final of proof 0, from what `D` sent. -/
def secondFinal₀ : PProg G κ (Final G) := do
  let .dealt o lv ← st.body 2 (st.roles 0) | failure
  st.final₂ 0 (v₀ (← st.digits 1)) (negDealt o) 0 (.inl o) lv
/-- `E₂`'s final of proof 1, from what `E₁` sent. -/
def secondFinal₁ : PProg G κ (Final G) := do
  let .signer δ d lv ← st.body 2 (st.roles 1) | failure
  st.final₂ 1 (vOf (← st.digits 2)) (negPiece d) δ (.inr d) lv

/-! ### Heads -/

/-- This party's six digests of proof `p`, of which it is a verifier: the first verifier keeps those that the prover sent,
and the second verifier makes its own. -/
def myDigests (p : Fin 3) : PProg G κ (Fin 6 → Str64) := do
  let sent (r : ℕ) (j : Party) : PProg G κ (Fin 6 → Str64) := do
    match ← st.body r j with
    | .digests g => pure g
    | .digestsFinal g _ => pure g
    | _ => failure
  let made (r : ℕ) (j : Party) : PProg G κ (Fin 6 → Str64) := do
    match ← st.body r j with
    | .dealt o lv => st.digestsOf 0 0 (.inl o) lv
    | .signer δ d lv => st.digestsOf 1 δ (.inr d) lv
    | .signerFinal δ d lv _ => st.digestsOf 2 δ (.inr d) lv
    | _ => failure
  match p with
  | 0 => if st.role = 1 then sent 2 (st.roles 0) else made 2 (st.roles 0)
  | 1 => if st.role = 0 then sent 2 (st.roles 1) else made 2 (st.roles 1)
  | 2 => if st.role = 0 then sent 3 (st.roles 2) else made 3 (st.roles 2)
/-- The heads of this party's message of round `r` to party `j`: its digest of the dealing if it is a signer, and its digests
of the proof whose final the message carries. -/
def headsTo (r : ℕ) (j : Party) : PProg G κ Heads := do
  let δ ← if st.role = 0 then pure none else some <$> st.delta st.role
  let g ← match finalOf r st.role (st.roles.symm j) with
    | some p => some <$> st.myDigests p
    | none => pure none
  pure (δ, g)
/-- Takes the message that party `j` sent in round `r`: a body whose levels fit, and whose heads are those that this party
expects of `j`, where a signer's first body to the other signer gives its own digest of the dealing; and keeps the body. -/
def take (r : ℕ) (j : Party) (inbox : Outbox G κ) : PProg G κ (Body G × PState G κ) := do
  let some (.body hd b) := inbox j | failure
  need (∀ lv, b.levels = some lv → LevelsFit lv.1 lv.2)
  let st' := st.keep r j b
  let a := st.roles.symm j
  let δ ← if a = 0 then pure none else some <$> st'.delta a
  let g ← match finalOf r a st.role with
    | some p => some <$> st'.myDigests p
    | none => pure none
  need (hd = (δ, g))
  pure (b, st')
/-- The messages of round `r`: a body for each party of a list, with its heads. -/
def sendWith (r : ℕ) (ms : List (Party × Body G)) : PProg G κ (Outbox G κ) := do
  let hs ← ms.mapM fun m => do pure (m.1, Msg.body (← st.headsTo r m.1) m.2)
  pure fun j => (hs.find? (·.1 = j)).map (·.2)

/-! ### Openings -/

/-- The index of the key of one use for the keyed hash of an opening of piece `j`: `2j` for `ρ` and `2j + 1` for `t`. -/
def openIdx (j : Party) (what : Fin 2) : Fin 6 := ⟨2 * j + what, by omega⟩
/-- Piece `p` of `ρ` as this party holds it: given by `ext`, or its pair key's value. -/
def rhoPiece (p : Party) : PProg G κ Rho := match ext p with
  | some o => pure o.1
  | none => do pure (← st.valuesAt p).rho
/-- Piece `p` of `t` under the matrix `A`, as this party holds it: given by `ext`, or `A s₁ + s₂` of its piece. -/
def tPiece (A : Mat) (p : Party) : PProg G κ (Vec 6 Fq) := match ext p with
  | some o => pure o.2
  | none => do pure (tOf A (← st.piece p))
/-- This party's opening of piece `j` of `ρ` for party `j`: the value from party `j + 1`, its keyed hash from party `j + 2`. -/
def rhoOpening (j : Party) : PProg G κ Rho := do
  let x ← st.rhoPiece ext j
  if st.me = j + 1 then pure x else ask (.macRho ((← st.valuesAt (j + 1)).opening (openIdx j 0)) x)
/-- This party's opening of piece `j` of `t` for party `j`. -/
def tOpening (A : Mat) (j : Party) : PProg G κ (Vec 6 Fq ⊕ Str32) := do
  let y ← st.tPiece ext A j
  if st.me = j + 1 then pure (.inl y) else .inr <$> ask (.macT ((← st.valuesAt (j + 1)).opening (openIdx j 1)) y)
/-- Takes this party's missing piece of `ρ` from the value and the keyed hash, stops unless the keyed hash holds, and gives
`ρ`. -/
def takeRho (value hash : Rho) : PProg G κ Rho := do
  need (hash = (← ask (.macRho ((← st.valuesAt (st.me + 1)).opening (openIdx st.me 0)) value)))
  pure (xor (xor value (← st.rhoPiece ext (st.me + 1))) (← st.rhoPiece ext (st.me + 2)))
/-- Takes this party's missing piece of `t` under the matrix `A`, stops unless the keyed hash holds, and gives `t`. -/
def takeT (A : Mat) (value hash : Vec 6 Fq ⊕ Str32) : PProg G κ (Vec 6 Fq) := do
  let .inl v := value | failure
  let .inr h := hash | failure
  need (h = (← ask (.macT ((← st.valuesAt (st.me + 1)).opening (openIdx st.me 1)) v)))
  pure (v + (← st.tPiece ext A (st.me + 1)) + (← st.tPiece ext A (st.me + 2)))
/-- The openings of piece `me` of `ρ` that this party received, the value and the keyed hash: the dealer's from the two
signers in round 5, a signer's from the dealer in round 6 and from the other signer in round 5. -/
def rhoReceived : PProg G κ (Rho × Rho) := do
  let sent (j : Party) : PProg G κ Rho := do
    match ← st.body (if st.roles.symm j = 0 then 6 else 5) j with
    | .rho x => pure x
    | .rhoT x _ => pure x
    | _ => failure
  pure (← sent (st.me + 1), ← sent (st.me + 2))
/-- The openings of piece `me` of `t` that this party received: the dealer's in round 6, a signer's in round 7. -/
def tReceived : PProg G κ ((Vec 6 Fq ⊕ Str32) × (Vec 6 Fq ⊕ Str32)) := do
  let sent (j : Party) : PProg G κ (Vec 6 Fq ⊕ Str32) := do
    match ← st.body (if st.roles.symm j = 0 then 6 else 7) j with
    | .t y => pure y
    | .rhoT _ y => pure y
    | _ => failure
  pure (← sent (st.me + 1), ← sent (st.me + 2))
/-- `ρ` as this party takes it from the openings that it received. -/
def rhoNow : PProg G κ Rho := do let (v, h) ← st.rhoReceived; st.takeRho ext v h
/-- The echo from party `i` to party `j`, on `ρ`, `t` and the piece that both hold, under the key of one use of the sender
and their pair key, which this party (`i` or `j`) holds. -/
def echoTo (ρ : Rho) (t : Vec 6 Fq) (i j : Party) : PProg G κ Str64 := do
  ask (.digest ((← st.valuesAt (third i j)).echo i) (.echo st.sid ρ t (← st.piece (third i j))))
/-- The piece hash of piece `j`, under the salt of its pair key. -/
def pieceHashOf (j : Party) : PProg G κ Str64 := do ask (.digest (← st.valuesAt j).hashSalt (.pieceHash (← st.piece j)))

/-! ### The rounds -/

/-- The encapsulation key that a party's broadcast `h` of round 0 holds for party `i`, which has a higher number than the
sender `j`. -/
def ekFor (h : Hello κ) (i j : Party) : Option κ.EK := h.2[(i : ℕ) - j - 1]?
/-- The other two parties, in increasing order. -/
def others : List Party := (List.finRange 3).filter (· ≠ st.me)

/-- Round 0: broadcast the fresh string and an encapsulation key for each party of a higher number. -/
def round₀ : PProg G κ (Outbox G κ × PState G κ) := do
  let h : Hello κ := (st.fresh, ← ((List.finRange 3).filter (st.me < ·)).mapM fun j => kem (.keypair j))
  pure (fun j => if j = st.me then none else some (.hello h),
    { st with stage := 1, heard₀ := update st.heard₀ st.me (some h) })
/-- Round 1: take the other broadcasts of round 0, encapsulate to each party of a lower number, and broadcast the
ciphertexts. -/
def round₁ (inbox : Outbox G κ) : PProg G κ (Outbox G κ × PState G κ) := do
  st.expect inbox st.others
  let hs : Party → Option (Hello κ) := fun j =>
    if j = st.me then st.heard₀ j else match inbox j with | some (.hello h) => some h | _ => none
  need (∀ j, ∃ h, hs j = some h ∧ h.2.length = 2 - (j : ℕ))
  let cs ← ((List.finRange 3).filter (· < st.me)).mapM fun j => do
    let some ek := (hs j).bind (ekFor · st.me j) | failure
    pure (← kem (.encaps j ek)).1
  pure (fun j => if j = st.me then none else some (.cts cs),
    { st with stage := 2, heard₀ := hs, heard₁ := update st.heard₁ st.me (some cs) })
/-- The secret shared with party `j`: the decapsulated secret if `j` has a higher number, the encapsulated one if lower. -/
def shared (cs : Party → Option (Cts κ)) (j : Party) : PProg G κ Str32 :=
  if st.me < j then do
    let some ct := (cs j).bind (·[(st.me : ℕ)]?) | failure
    kem (.decaps j ct)
  else do
    let some ek := (st.heard₀ j).bind (ekFor · st.me j) | failure
    pure (← kem (.encaps j ek)).2
/-- Round 2: take the other broadcasts of round 1, form `sid` and the pair keys, then deal (`D`) or prove `d₁` (`E₁`). -/
def round₂ (inbox : Outbox G κ) : PProg G κ (Outbox G κ × PState G κ) := do
  st.expect inbox st.others
  let cs : Party → Option (Cts κ) := fun j =>
    if j = st.me then st.heard₁ j else match inbox j with | some (.cts c) => some c | _ => none
  need (∀ j, ∃ c, cs j = some c ∧ c.length = (j : ℕ))
  let ss₁ ← st.shared cs (st.me + 1)
  let ss₂ ← st.shared cs (st.me + 2)
  let sid ← ask (.sha st.roles (fun j => (st.heard₀ j).getD default) (fun j => (cs j).getD default))
  let k₁ ← kem (.derive (third st.me (st.me + 1)) ss₁ sid)
  let k₂ ← kem (.derive (third st.me (st.me + 2)) ss₂ sid)
  let keys : Party → Str32 := fun p =>
    if p = third st.me (st.me + 1) then k₁ else if p = third st.me (st.me + 2) then k₂ else 0
  let st : PState G κ := { st with stage := 3, heard₁ := cs, sid := sid, keys := keys }
  if st.role = 0 then do
    let xA ← st.digits 0
    let xB ← st.digits 1
    let o₁ ← st.dealtOne
    let o₂ := dealtTwo xA xB o₁
    let (lv, g) ← st.prove 0 (u₀ xA) (negDealt o₁) (v₀ xB) (negDealt o₂) 0 (.inl o₂)
    pure (← st.sendWith 2 [(st.roles 1, .digests g), (st.roles 2, .dealt o₂ lv)], st)
  else if st.role = 1 then do
    let o₁ ← st.dealtOne
    let xC ← st.digits 2
    let sA ← st.seedPiece 0
    let d₁ := dOf o₁ xC sA
    let δ₁ ← st.held 0 o₁
    let (lv, g) ← st.prove 1 (uOf o₁) (negPiece sA) (vOf xC) (negPiece d₁) δ₁ (.inr d₁)
    pure (← st.sendWith 2 [(st.roles 0, .digests g), (st.roles 2, .signer δ₁ d₁ lv)], st)
  else pure (fun _ => none, st)
/-- Round 3: the first verifiers send their finals of proofs 1 (`D`) and 0 (`E₁`) to `E₂`; `E₂` takes `o⁽²⁾` and `d₁`,
forms its finals of proofs 0 and 1, and proves `d₂`. -/
def round₃ (inbox : Outbox G κ) : PProg G κ (Outbox G κ × PState G κ) := do
  let (D, E₁, E₂) := (st.roles 0, st.roles 1, st.roles 2)
  if st.role = 0 then do
    st.expect inbox [E₁]
    let (_, st) ← st.take 2 E₁ inbox
    pure (← st.sendWith 3 [(E₂, .final (← st.dealerFinal₁))], { st with stage := 4 })
  else if st.role = 1 then do
    st.expect inbox [D]
    let (_, st) ← st.take 2 D inbox
    pure (← st.sendWith 3 [(E₂, .final (← st.firstFinal₀))], { st with stage := 4 })
  else do
    st.expect inbox [D, E₁]
    let (_, st) ← st.take 2 D inbox
    let (_, st) ← st.take 2 E₁ inbox
    let f₀ ← st.secondFinal₀
    let f₁ ← st.secondFinal₁
    let o₂ ← st.dealtTwoAtE₂
    let xC ← st.digits 2
    let sB ← st.seedPiece 1
    let d₂ := dOf o₂ xC sB
    let δ₂ ← st.held 1 o₂
    let (lv, g) ← st.prove 2 (uOf o₂) (negPiece sB) (vOf xC) (negPiece d₂) δ₂ (.inr d₂)
    pure (← st.sendWith 3 [(D, .digestsFinal g f₁), (E₁, .signerFinal δ₂ d₂ lv f₀)], { st with stage := 4 })
/-- Round 4: `D` tests proof 1 on `E₂`'s final and sends its final of proof 2 to `E₁`; `E₁` tests proof 0 on `E₂`'s final,
takes `d₂` and sends its final of proof 2 to `D`; `E₂` tests proof 0 on `E₁`'s final and proof 1 on `D`'s. -/
def round₄ (inbox : Outbox G κ) : PProg G κ (Outbox G κ × PState G κ) := do
  let (D, E₁, E₂) := (st.roles 0, st.roles 1, st.roles 2)
  if st.role = 0 then do
    st.expect inbox [E₂]
    let (b, st) ← st.take 3 E₂ inbox
    let .digestsFinal _ f ← pure b | failure
    need (Passes (← st.dealerFinal₁) f)
    pure (← st.sendWith 4 [(E₁, .final (← st.dealerFinal₂))], { st with stage := 5 })
  else if st.role = 1 then do
    st.expect inbox [E₂]
    let (b, st) ← st.take 3 E₂ inbox
    let .signerFinal _ _ _ f ← pure b | failure
    need (Passes (← st.firstFinal₀) f)
    pure (← st.sendWith 4 [(D, .final (← st.firstFinal₂))], { st with stage := 5 })
  else do
    st.expect inbox [D, E₁]
    let (b₀, st) ← st.take 3 D inbox
    let (b₁, st) ← st.take 3 E₁ inbox
    let .final fD ← pure b₀ | failure
    let .final fE ← pure b₁ | failure
    need (Passes fE (← st.secondFinal₀))
    need (Passes fD (← st.secondFinal₁))
    pure (fun _ => none, { st with stage := 5 })
/-- Round 5: `D` tests proof 2 on `E₁`'s final; `E₁` tests proof 2 on `D`'s final; then each signer, all of its tests
passed, sends its openings of `ρ`. -/
def round₅ (inbox : Outbox G κ) : PProg G κ (Outbox G κ × PState G κ) := do
  let (D, E₁) := (st.roles 0, st.roles 1)
  if st.role = 0 then do
    st.expect inbox [E₁]
    let (b, st) ← st.take 4 E₁ inbox
    let .final f ← pure b | failure
    need (Passes (← st.dealerFinal₂) f)
    pure (fun _ => none, { st with stage := 6 })
  else do
    let st ← if st.role = 1 then do
        st.expect inbox [D]
        let (b, st) ← st.take 4 D inbox
        let .final f ← pure b | failure
        need (Passes f (← st.firstFinal₂))
        pure st
      else do st.expect inbox []; pure st
    let ms ← st.others.mapM fun j => do pure (j, Body.rho (← st.rhoOpening ext j))
    pure (← st.sendWith 5 ms, { st with stage := 6 })
/-- Round 6: `D` takes `ρ` from the signers' openings and sends each signer its openings of `ρ` and `t`; each signer keeps
the other signer's opening of `ρ`. -/
def round₆ (expandA : Rho → Mat) (inbox : Outbox G κ) : PProg G κ (Outbox G κ × PState G κ) := do
  let (E₁, E₂) := (st.roles 1, st.roles 2)
  if st.role = 0 then do
    st.expect inbox [E₁, E₂]
    let (_, st) ← st.take 5 E₁ inbox
    let (_, st) ← st.take 5 E₂ inbox
    let A := expandA (← st.rhoNow ext)
    let ms ← [E₁, E₂].mapM fun j => do pure (j, Body.rhoT (← st.rhoOpening ext j) (← st.tOpening ext A j))
    pure (← st.sendWith 6 ms, { st with stage := 7 })
  else do
    let other := if st.role = 1 then E₂ else E₁
    st.expect inbox [other]
    let (_, st) ← st.take 5 other inbox
    pure (fun _ => none, { st with stage := 7 })
/-- Round 7: each signer takes `ρ` from `D`'s opening and the other signer's, and sends its openings of `t`. -/
def round₇ (expandA : Rho → Mat) (inbox : Outbox G κ) : PProg G κ (Outbox G κ × PState G κ) := do
  if st.role = 0 then do st.expect inbox []; pure (fun _ => none, { st with stage := 8 })
  else do
    st.expect inbox [st.roles 0]
    let (_, st) ← st.take 6 (st.roles 0) inbox
    let A := expandA (← st.rhoNow ext)
    let ms ← st.others.mapM fun j => do pure (j, Body.t (← st.tOpening ext A j))
    pure (← st.sendWith 7 ms, { st with stage := 8 })
/-- Round 8: each party takes `t` from the openings of its missing piece, and sends each other party the echo and the piece
hash of that party's missing piece. -/
def round₈ (expandA : Rho → Mat) (inbox : Outbox G κ) : PProg G κ (Outbox G κ × PState G κ) := do
  let signers := [st.roles 1, st.roles 2].filter (· ≠ st.me)
  st.expect inbox signers
  let st ← signers.foldlM (fun st j => do pure (← st.take 7 j inbox).2) st
  let ρ ← st.rhoNow ext
  let A := expandA ρ
  let (v, h) ← st.tReceived
  let t ← st.takeT ext A v h
  let ms ← st.others.mapM fun j => do pure (j, Body.echo (← st.echoTo ρ t st.me j) (← st.pieceHashOf j))
  pure (← st.sendWith 8 ms, { st with stage := 9 })
/-- The last delivery: each party stops unless both echoes hold and the two piece hashes of its missing piece agree, and
then keeps its share. -/
def last (expandA : Rho → Mat) (inbox : Outbox G κ) : PProg G κ (Outbox G κ × PState G κ) := do
  st.expect inbox st.others
  let st ← st.others.foldlM (fun st j => do pure (← st.take 8 j inbox).2) st
  let ρ ← st.rhoNow ext
  let A := expandA ρ
  let (v, h) ← st.tReceived
  let t ← st.takeT ext A v h
  let seen (j : Party) : PProg G κ (Str64 × Str64) := do
    let .echo e s ← st.body 8 j | failure
    pure (e, s)
  let (e₁, s₁) ← seen (st.me + 1)
  let (e₂, s₂) ← seen (st.me + 2)
  need (e₁ = (← st.echoTo ρ t (st.me + 1) st.me))
  need (e₂ = (← st.echoTo ρ t (st.me + 2) st.me))
  need (s₁ = s₂)
  let pieces : Party → ModPair := update (update 0 (st.me + 1) (← st.piece (st.me + 1))) (st.me + 2) (← st.piece (st.me + 2))
  pure (fun _ => none, { st with stage := 10, kept := some ⟨pieces, ((ρ, A), t)⟩ })
/-- One step of an honest party: the round after those that it has answered, on its input. -/
def step (expandA : Rho → Mat) (inbox : Outbox G κ) : PProg G κ (Outbox G κ × PState G κ) :=
  match st.stage with
  | 0 => st.round₀
  | 1 => st.round₁ inbox
  | 2 => st.round₂ inbox
  | 3 => st.round₃ inbox
  | 4 => st.round₄ inbox
  | 5 => st.round₅ ext inbox
  | 6 => st.round₆ ext expandA inbox
  | 7 => st.round₇ ext expandA inbox
  | 8 => st.round₈ ext expandA inbox
  | 9 => st.last ext expandA inbox
  | _ => failure
end PState
end Nunatak.Engine.Keygen
