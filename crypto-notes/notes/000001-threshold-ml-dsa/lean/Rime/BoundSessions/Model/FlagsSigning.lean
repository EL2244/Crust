import Rime.BoundSessions.Model.Sessions
/-! # Bound sessions with accept bits first: Sign and Respond

Sign tests the openings and the tags as in Rime.BoundSessions.Model.Signing and sends only the flags. It records the
pick of each attempt whose flag is set. Respond sends the masked responses of at most four named attempts (V17) and
records nothing, so a flag counts as a release. -/
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n}

/-- The requests. Offer, Commit and Reveal are those of bound sessions, and answer is Respond. -/
inductive Req (ρ : Row) (W : World ρ.n)
  | offer | commit (hd : Dig) (salt : Key) (S : SignerSet (setting ρ W)) (hds : Fin ρ.n → Dig)
  | reveal (hd : Dig) (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sum : Masked.Wraps ρ) (ctx msg : Bytes)
  | sign (hd : Dig) (sd : Fin ρ.n → Seed) (tags : Fin ρ.n → Key) | answer (hd : Dig) (want : Fin ρ.K → Bool)
/-- Sign gives the flags, and Respond a response for each named attempt whose flag is set. -/
abbrev Req.Rep : Req ρ W → Type
  | offer => Dig | commit .. => Dig × Masked.Wraps ρ × Dig | reveal .. => Seed × (Fin ρ.n → B 80) | sign .. => Fin ρ.K → Bool
  | answer .. => Fin ρ.K → Option (Vec 5 Fq)
/-- What Sign keeps for Respond: the values of the Commit, the signers, the label of the masks, and the challenge of each
attempt whose flag is set. -/
structure Flagged (ρ : Row) (W : World ρ.n) where
  (v : Masked.Values ρ) (S : SignerSet (setting ρ W)) (lb : Dig) (c : Fin ρ.K → Option Challenge)
section
variable (g : Group (setting ρ W)) (a : Share (setting ρ W))
/-- The flag of attempt k under the challenge c: the accept test on the party's own coins. -/
def flag (S : SignerSet (setting ρ W)) (v : Masked.Values ρ) (lb : Dig) (k : Fin ρ.K) (c : Challenge) : Masked.Z ρ W Bool := do
  let N := shareOf a.E a.i S; let x := (v.nonce k).getD 0; let u ← Masked.own (.coins (← Masked.H (.coin v.token lb k)))
  pure (accept ρ.Z ρ.L ρ.lnMZ c N x fun j => u (.ofNat _ j))
/-- The masked response of attempt k under the challenge c. -/
def respond (S : SignerSet (setting ρ W)) (v : Masked.Values ρ) (lb : Dig) (k : Fin ρ.K) (c : Challenge) : Masked.Z ρ W (Vec 5 Fq) := do
  let N := shareOf a.E a.i S; let x := (v.nonce k).getD 0
  pure (modq x.1 + scale c ((ρ.L : Fq)⁻¹ • modq N.1) + (← Masked.masks a S (← Masked.H (.mask lb k))))
/-- Sign up to the accept test. It uses up the state of Reveal, tests the openings and the tags, sends the flags, keeps a
flagged state under the handle, and records the picks of the flagged attempts. -/
def signStep (hd : Dig) (sd : Fin ρ.n → Seed) (t : Fin ρ.n → Key) (s : Store ρ W) (f : Dig → Option (Flagged ρ W)) :
    Masked.Z ρ W (Option (Fin ρ.K → Bool) × (Store ρ W × (Dig → Option (Flagged ρ W))) × List (Note (setting ρ W))) :=
  match s.revealed hd with
  | some (v, c) => do
    let s' := { s with revealed := update s.revealed hd none }
    let o ← each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
    if ∀ j, (o j).1 = c.commits j then do
      let t' ← Masked.tags Masked.pair a.i c.S (number (G := setting ρ W)) c.ssid
      if ∀ j ∈ c.S.1.erase a.i, t j = (t' j).take 32 then do
        let pk ← Masked.picks g Masked.fips c (∑ j, (o j).2)
        if ∃ k, (pk k).isSome then do
          let lb ← Masked.H (.challenges c.ssid fun k => (pk k).elim (List.replicate 48 0) (·.ctilde))
          let b ← each ρ.K fun k => (pk k).elim (pure false) fun y => flag a c.S v lb k y.c
          let q (k : Fin ρ.K) := (pk k).filter fun _ => b k
          pure (some b, (s', update f hd (some ⟨v, c.S, lb, fun k => (q k).map (·.c)⟩)),
            [.answer c.ssid ((List.finRange ρ.K).filterMap fun k => (q k).map (k, ·.point))])
        else pure (none, (s', f), [])
      else pure (none, (s', f), [])
    else pure (none, (s', f), [])
  | none => pure (none, (s, f), [])
/-- Respond. It uses up the flagged state, and answers if at most four attempts are named. -/
def answerStep (hd : Dig) (want : Fin ρ.K → Bool) (f : Dig → Option (Flagged ρ W)) :
    Masked.Z ρ W (Option (Fin ρ.K → Option (Vec 5 Fq)) × (Dig → Option (Flagged ρ W))) :=
  match f hd with
  | some e => if #{k | want k} ≤ 4 then do
      let z ← each ρ.K fun k => ((e.c k).filter fun _ => want k).elim (pure none) fun c => some <$> respond a e.S e.v e.lb k c
      pure (some z, update f hd none)
    else pure (none, update f hd none)
  | none => pure (none, f)
end

section
/-- The responses that the layer to the game with bound sessions holds back, by process and handle. -/
abbrev Kept (ρ : Row) := ℕ × Dig → Option (Fin ρ.K → Option (Vec 5 Fq))
end
end Rime.BoundSessions.Model.Flags
