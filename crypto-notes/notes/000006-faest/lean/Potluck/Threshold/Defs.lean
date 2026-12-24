import Potluck.Spec.ThresholdSimulator
import Potluck.Threshold.Exec
/-! The intermediate games of the threshold proof, and its four hops. -/
namespace Faest.Thr
open Prog hiding pure bind
open Group
variable (G : Group) (k : G.C.Key) (pk : PK G.C.P)

/-- Game 1: the key check passes exactly when the corrupt inputs change nothing, and the box uses `k`. -/
def oracles1 (share : G.Party → G.Triple) (keys : G.PairKeys) : (q : Call G) → State G → Prog G.C.O (G.Api.R q × State G)
  | .presign sid shares coins, s =>
    if sid ∈ s.seen ∨ ¬ sid.wellFormed then pure (.refused, s) else do
    let hon := sid.signers.filter (· ∉ s.corrupt)
    let κ ← vec (bits _) G.n
    let (coins, tb) ← G.expandAll sid κ hon coins s.table
    let s := { s with table := tb, seen := sid :: s.seen, seeds := hon.map (fun i => ((sid, i), κ[i])) ++ s.seeds }
    if G.sharesOk share sid s.corrupt shares then
      let pre ← G.C.freshPresig k pk
      let rs ← vec (vec GF.random _) _
      let rk ← vec (vec GF.random _) _
      pure (.ok (G.blob sid pre coins rs rk), { s with sessions := (sid, pre, coins) :: s.sessions })
    else pure (.badKey (← GF.random), s)
  | q, s => G.oracles k pk share keys q s

structure Base (G : Group) where
  corrupt : List G.Party := []
  sessions : List (Sid G × G.C.Presig × Vector (Coins G) G.n) := []
  signed : G.C.Signed := []

/-- The real signers with uniform coins, except for Round 1. -/
def base : (q : BaseQ G) → Base G → Prog G.C.O (G.BaseR q × Base G)
  | .ro q, s => do pure (← ask (S := G.C.O) q, s)
  | .sign msg rho, s => do
    let σ ← G.C.sign' k pk msg rho
    pure (σ, { s with signed := (msg, σ) :: s.signed })
  | .corrupt i, s => pure ((), if G.f ≤ s.corrupt.length then s else { s with corrupt := i :: s.corrupt })
  | .presign sid given, s =>
    if (s.sessions.lookup sid).isSome then pure (.refused, s) else do
    let pre ← G.C.freshPresig k pk
    let fresh ← vec G.randomCoins G.n
    let rs ← vec (vec GF.random _) _
    let rk ← vec (vec GF.random _) _
    let c := Vector.ofFn fun i : G.Party => if i ∈ sid.signers ∧ i ∉ s.corrupt then fresh[i] else given[i]
    pure (.ok (G.blob sid pre c rs rk), { s with sessions := (sid, pre, c) :: s.sessions })
  | .reveal sid i, s =>
    pure (if i ∈ s.corrupt then some ((s.sessions.lookup sid).elim G.noCoins (·.2[i])) else none, s)
  | .round2 sid i msg a m, s =>
    match s.sessions.lookup sid with
    | none => pure (.refused, s)
    | some (pre, coins) =>
      if i ∈ s.corrupt ∨ i ∉ sid.signers then pure (.refused, s) else do
      let mu ← G.C.digest pk msg
      pure (← G.round2 coins[i] pre.pub.ch2 mu a m, s)

abbrev Edges := List ((Request G × (G.Party × G.Party)) × G.Word)

/-- `masksOf` without keys. -/
def edgesOf {S : Sig} (r : Request G) (i : G.Party) : List G.Party → Edges G → Prog S (List G.Word × Edges G)
  | [], tb => pure ([], tb)
  | j :: js, tb => do
    let (w, tb) ← lazily (vec GF.random _) (r, G.pair i j) tb
    let (ws, tb) ← edgesOf r i js tb
    pure (w :: ws, tb)

structure Mid (G : Group) where
  base : Base G := {}
  votes : List (Vote G) := []
  edges : Edges G := []

/-- Game 2: coins and masks are uniform, and are shown only for corrupt parties. -/
def mid : (q : MidQ G) → Mid G → Prog G.C.O (G.MidApi.R q × Mid G)
  | .base q, s => do
    let r ← base G k pk q s.base
    pure (r.1, { s with base := r.2 })
  | .mask r i j, s =>
    if i ∉ s.base.corrupt then pure (G.zeros, s) else do
    let (w, tb) ← lazily (vec GF.random _) (r, G.pair i j) s.edges
    pure (w, { s with edges := tb })
  | .round1 sid i Q msg, s =>
    match s.base.sessions.lookup sid with
    | none => pure (none, s)
    | some (_, coins) =>
      if i ∈ s.base.corrupt ∨ ¬ Q[i] ∨ ¬ G.isQuorum sid Q then pure (none, s) else do
      let mu ← G.C.digest pk msg
      if G.records && s.votes.any fun v => v.req.sid = sid ∧ v.party = i ∧ v.req.mu ≠ mu then pure (none, s) else
      let (masks, tb) ← edgesOf G ⟨sid, Q, mu⟩ i ((G.members Q).filter (· ≠ i)) s.edges
      pure (some (G.round1 coins[i] i Q mu masks), { s with edges := tb, votes := ⟨⟨sid, Q, mu⟩, i, msg⟩ :: s.votes })

structure Core (G : Group) where
  base : Base G := {}
  released : List (Sid G × Bits × G.C.Mu) := []

/-- Game 3: Round 1 is replaced by the release of all shares of the ticket at one digest. -/
def core : (q : CoreQ G) → Core G → Prog G.C.O (G.CoreApi.R q × Core G)
  | .base q, s => do
    let r ← base G k pk q s.base
    pure (r.1, { s with base := r.2 })
  | .ready sid i, s => pure ((s.base.sessions.lookup sid).isSome && i ∉ s.base.corrupt, s)
  | .release sid msg mu, s =>
    match s.base.sessions.lookup sid with
    | none => pure (fun _ => G.zeros, s)
    | some (_, coins) => pure (fun i => G.eval coins[i].s mu, { s with released := (sid, msg, mu) :: s.released })

def isCoreRound2 {G : Group} : CoreQ G → Bool | .base (.round2 ..) => true | _ => false

variable {G} (H : Query → G.C.Ans)

/-- `R` gives each session at most one digest, and `W` holds for every list made of ordinary signatures and of the
sessions' signatures on messages with those digests. -/
def Wins (b : Base G) (R : Sid G → G.C.Mu → Prop) (W : G.C.Signed → Prop) : Prop :=
  (∀ sid mu mu', R sid mu → R sid mu' → mu = mu') ∧
  ∀ L : G.C.Signed, (∀ x ∈ L, x ∈ b.signed ∨ ∃ sid e, b.sessions.lookup sid = some e ∧
    R sid (val H (G.C.digest pk x.1)) ∧ x.2 = val H (G.C.finish e.1 (val H (G.C.digest pk x.1)))) → W L

def WinsMid (b : Base G) (votes : List (Vote G)) (W : G.C.Signed → Prop) : Prop :=
  Wins pk H b (fun sid mu => ∃ r ∈ G.complete b.corrupt votes, r.sid = sid ∧ r.mu = mu) W

def WinsCore (s : Core G) (W : G.C.Signed → Prop) : Prop :=
  (∀ e ∈ s.released, val H (G.C.digest pk e.2.1) = e.2.2) ∧
  Wins pk H s.base (fun sid mu => ∃ msg, (sid, msg, mu) ∈ s.released) W

variable (G)

/-- Hop 1 (`Key.lean`). -/
def KeyHop : Prop := ∀ {α : Type} (H : Query → G.C.Ans) (k : G.C.Key) (pk keys) (A : Prog G.Api α) (qp : Nat),
  A.AtMost Call.isPresign qp → ∀ F : α × State G → Rat, (∀ r, 0 ≤ F r) → (∀ r, F r ≤ 1) →
  (G.deal ⟨k⟩).expect (fun share => ex H (A.simulate (G.oracles k pk share keys) {}) F) ≤
    (G.deal 0).expect (fun share => ex H (A.simulate (oracles1 G k pk share keys) {}) F) + 3 * (qp : Rat) / 2 ^ G.C.P.lam

/-- Hop 2 (`Seed.lean`). -/
def SeedHop : Prop := ∀ {α : Type} (H : Query → G.C.Ans) (k pk share) (A : Prog G.Api α) (qe : Nat),
  A.AtMost Call.isPrf qe → ∀ P : α → Base G → List (Vote G) → Prop,
  (avg fun keys : G.PairKeys => ex H (A.simulate (oracles1 G k pk share keys) {})
      fun r => ind (P r.1 ⟨r.2.corrupt, r.2.sessions, r.2.signed⟩ r.2.votes)) ≤
    (avg fun keys : G.PairKeys => ex H ((A.simulate (G.outer share keys) {}).simulate (mid G k pk) {})
      fun r => ind (P r.1.1 r.2.base r.2.votes)) + (qe : Rat) / 2 ^ (2 * G.C.P.lam)

/-- Hop 3 (`Mask.lean`). -/
def MaskHop : Prop := ∀ {α : Type} (H : Query → G.C.Ans) (k pk) (B : Prog G.MidApi α) (W : α → G.C.Signed → Prop),
  ex H (B.simulate (mid G k pk) {}) (fun r => ind (WinsMid pk H r.2.base r.2.votes (W r.1))) ≤
    ex H ((B.simulate (G.middle pk) {}).simulate (core G k pk) {}) fun r => ind (WinsCore pk H r.2 (W r.1.1))

/-- Hop 4 (`Core.lean`). -/
def CoreHop : Prop := ∀ {α : Type} (H : Query → G.C.Ans) (k pk) (B : Prog G.CoreApi α) (q2 : Nat),
  B.AtMost isCoreRound2 q2 → ∀ W : α → G.C.Signed → Prop,
  ex H (B.simulate (core G k pk) {}) (fun r => ind (WinsCore pk H r.2 (W r.1))) ≤
    ex H ((B.simulate (G.inner pk) {}).simulate (G.C.preOracles k pk) {}) (fun r => ind (W r.1.1 r.2.signed))
      + (q2 : Rat) / 2 ^ G.C.P.lam

end Faest.Thr
