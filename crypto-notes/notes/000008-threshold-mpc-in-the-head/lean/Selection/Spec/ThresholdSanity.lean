import Selection.Spec.ThresholdStatement
/-! # The threshold game is not vacuous, and broken settings lose -/
namespace Selection.Protocol.Sanity
open Faest
open Faest.Prog hiding pure bind
variable (G : Protocol) {α : Type}

def locally (p : Prog G.S.All α) : Prog G.Api α := p.lift (S := G.S.All) fun q => ask (S := G.Api) (.fn q)

/-- Signer `i`'s entry in a list that the functionality opened. -/
def entry {m : Nat} (sid : Sid G) (l : List (Vector G.K m)) (i : G.Party) : Vector G.K m := l.getD (sid.signers.idxOf i) zeros

def noCoins : Coins G := ⟨zeros, zeros, 0, zeros⟩

/-- A session, the quorum of round 1, the signers that answer round 2, the inputs of the corrupt signers, and for each
signer the sum of the masks that it shares with corrupt members. -/
structure Plan (G : Protocol) where
  sid : Sid G
  Q : G.Quorum
  R : List G.Party
  given : Vector (Coins G) G.n
  known : G.Party → G.Word

/-- Any of the signers may be corrupt. -/
def Plan.Fits {G : Protocol} (p : Plan G) : Prop :=
  p.sid.signers.Nodup ∧ G.t ≤ p.Q.count true ∧ (∀ i : G.Party, p.Q[i] → i ∈ p.sid.signers) ∧
    p.R.Nodup ∧ G.t ≤ p.R.length ∧ ∀ i ∈ p.R, i ∈ p.sid.signers

/-- The two rounds of `fig:prot`, with `msg₁` in round 1 and `msg₂` in round 2. An honest coordinator takes them equal.
The answers of corrupt signers are computed from their inputs. -/
def rounds (p : Plan G) (msg₁ msg₂ : Bits) (pk : G.S.PK) (b : Blob G) : Prog G.Api G.S.Signature := do
  let Q := G.members p.Q
  let Y ← locally G (G.S.others (G.digest pk msg₁))
  let ys ← mapList (β := Option G.Word) (fun i => if i ∈ G.corrupt then pure (G.answer p.given[i] i p.Q Y [p.known i])
    else ask (S := G.Api) (.round1 p.sid i p.Q msg₁ (p.known i))) Q
  let tk := ((Q.zip ys).map fun (i, y) =>
    plus (plus (p.known i) (y.getD zeros)) ((G.eval (entry G p.sid b.s i) Y).map (G.weight Q i * ·))).foldr plus zeros
  let a : G.S.Hidden := .ofFn fun j => tk[j.val]
  let μ ← locally G (G.S.others (G.mu msg₂))
  let (row, ch) ← locally G (G.S.challenge b.pub a μ)
  let zs ← mapList (β := Option (List G.K)) (fun i : G.Party => if i ∈ G.corrupt then pure (G.S.phi ch p.given[i].p)
    else ask (S := G.Api) (.round2 p.sid i msg₂ a tk[G.S.k + i.val])) p.R
  let z := ((p.R.zip zs).map fun (i, zi) =>
    List.zipWith (fun u v => G.weight p.R i * (u + v)) (G.S.phi ch (entry G p.sid b.x i)) (zi.getD [])).foldr
      (List.zipWith (· + ·)) (G.S.phi ch zeros)
  locally G (G.S.others (G.S.enc b.pub a μ row z))

def coordinator (p : Plan G) (msg₁ msg₂ : Bits) (default : G.S.Signature) (pk : G.S.PK) : Prog G.Api G.S.Signature :=
  .query (.presign p.sid p.given) fun | none => pure default | some b => rounds G p msg₁ msg₂ pk b

/-- The coordinator obtains exactly the distribution of the single signer, for all functions and every PRF. -/
def SameDistribution : Prop := ∀ G : Protocol, G.Valid → 0 < G.t → ∀ p : Plan G, p.Fits → ∀ F f pk w msg default test,
  G.S.probWith F (do test (← G.withPrf f ((coordinator G p msg msg default pk).simulate (G.oracles pk w) {})).1) =
    G.S.probWith F (G.sign pk w msg >>= test)

abbrev Pair := Option (G.S.Signature × G.S.Signature)

/-- One session and two runs of the rounds, with other calls before and between them. -/
def twice (p p' : Plan G) (msg msg' : Bits) (pk : G.S.PK) (before : Prog G.Api Unit)
    (between : Blob G → G.S.Signature → Prog G.Api Unit) : Prog G.Api (Pair G) := do
  before
  .query (.presign p.sid p.given) fun
    | none => pure none
    | some b => do
      let σ ← rounds G p msg msg pk b
      between b σ
      pure (some (σ, ← rounds G p' msg' msg' pk b))

def finTwice (pk : G.S.PK) (w : G.S.Key) (msg msg' : Bits) : Prog G.S.All (Pair G) := do
  let p ← G.S.others (G.S.pre pk w)
  let σ ← G.S.fin p (← G.S.others (G.mu msg))
  pure (some (σ, ← G.S.fin p (← G.S.others (G.mu msg'))))

def Plan.Again {G : Protocol} (p p' : Plan G) : Prop := p.Fits ∧ p'.Fits ∧ p'.sid = p.sid ∧ p'.given = p.given

def starts (sid : Sid G) : Call G → Bool | .presign s _ => s = sid | _ => false

/-- The signers answer after any other calls, and they do not enforce single use: two quorums open one presignature at
two messages. -/
def SignersKeepNoRecord : Prop := ∀ G : Protocol, G.Valid → 0 < G.t → ∀ p p' : Plan G, p.Again p' →
  ∀ F f pk w msg msg' before between test, before.AtMost (starts G p.sid) 0 →
  G.S.probWith F (do test (← G.withPrf f ((twice G p p' msg msg' pk before between).simulate (G.oracles pk w) {})).1) =
    G.S.probWith F (finTwice G pk w msg msg' >>= test)

/-- The owner's oracle signs with `Pre'`, and a signature from it is no forgery. -/
def OwnerSigns : Prop := ∀ (G : Protocol) F f pk w msg test,
  G.S.probWith F (do test (← G.withPrf f (G.oracles pk w (.sign msg) {})).1) =
    G.S.probWith F ((do G.S.fin (← G.S.others (G.S.preOwner pk w)) (← G.S.others (G.mu msg))) >>= test) ∧
  G.S.probWith F (G.game f fun _ => .query (.sign msg) fun σ => pure (msg, σ)) = 0

/-- The single signer signs `msg`, and the signature is valid. -/
def correct (msg : Bits) : Prog G.S.All Bool := do
  let (pk, w) ← G.S.others G.S.gen
  G.S.check pk (← G.S.others (G.mu msg)) (← G.sign pk w msg)

/-- With two messages of one digest, the coordinator wins as often as the single signer signs. -/
def DigestCollisionWins : Prop := ∀ G : Protocol, G.Valid → 0 < G.t → ∀ p : Plan G, p.Fits → ∀ F f msg₁ msg₂ default,
  msg₁ ≠ msg₂ → (∀ pk, G.digest pk msg₁ = G.digest pk msg₂) →
  G.S.probWith F (G.game f fun pk => do pure (msg₂, ← coordinator G p msg₁ msg₂ default pk)) = G.S.probWith F (correct G msg₂)

/-- Read the masked shares as shares, interpolate the presignature, and finish it without any request. -/
def unmasker (sid : Sid G) (msg : Bits) (default : G.S.Signature) : G.Forger := fun _ =>
  .query (.presign sid (.replicate _ (noCoins G))) fun
  | none => pure (msg, default)
  | some (b : Blob G) => do
    let tk := G.interpolate sid.signers (entry G sid b.s)
    let p : G.S.Presig := (b.pub, .ofFn fun j => tk[j.val], G.interpolate sid.signers (entry G sid b.x))
    pure (msg, ← locally G do G.S.fin p (← G.S.others (G.mu msg)))

/-- This forger wins as often as the single signer signs if all signers of a session, `t` or more, are corrupt, or if the
PRF returns zeros. -/
def UnmaskerWins : Prop := ∀ G : Protocol, G.Valid → 0 < G.t → ∀ sid : Sid G, sid.wellFormed → ∀ F (f : Prf G) msg default,
  ((∀ i ∈ sid.signers, i ∈ G.corrupt) ∨ ∀ κ x, f.coins κ x = noCoins G) →
  G.S.probWith F (G.game f (unmasker G sid msg default)) = G.S.probWith F (correct G msg)

/-- Interpolate the key from the shares of `victims` and sign. -/
def thief (B : Box) (victims : List G.Party) (msg : Bits) : G.BoxForger B := fun pk sh => do
  let w := G.keyOf (G.interpolate victims fun i => (sh i).getD zeros)
  pure (msg, ← (G.sign pk w msg).lift (S := G.S.All) fun q => ask (S := G.BoxApi B) (.fn q))

def ThiefWins : Prop := ∀ G : Protocol, G.Valid → 0 < G.t → ∀ B (victims : List G.Party), victims.Nodup → G.t ≤ victims.length →
  (∀ i ∈ victims, i ∈ G.corrupt) → ∀ F f msg,
  G.S.probWith F (G.boxGame B f (thief G B victims msg)) = G.S.probWith F (correct G msg)

/-- Run checks with the inputs `earlier`, then one with the true shares, and run `A` with its key. -/
def onBox (B : Box) (first : List G.Party) (earlier : List (Vector G.Tagged G.n)) (A : G.Forger) : G.BoxForger B := fun pk sh => do
  let _ ← mapList (β := Option G.K) (fun given => ask (S := G.BoxApi B) (.check first given)) earlier
  .query (.check first (.ofFn fun i => (sh i).getD zeros)) fun _ => (A pk).lift (S := G.Api) fun
    | .presign sid given => .query (.presign earlier.length sid given) fun | .ok b _ => pure (some b) | _ => pure none
    | .fn q => ask (S := G.BoxApi B) (.fn q)
    | .sign msg => ask (S := G.BoxApi B) (.sign msg)
    | .round1 sid i Q msg known => ask (S := G.BoxApi B) (.round1 sid i Q msg known)
    | .round2 sid i msg a m => ask (S := G.BoxApi B) (.round2 sid i msg a m)

/-- With true shares the check passes, whatever the earlier checks gave, and the box acts as the functionality. -/
def HonestBox : Prop := ∀ G : Protocol, G.Valid → 0 < G.t → ∀ B (first : List G.Party), first.Nodup → first.length = G.t →
  ∀ earlier F f A test, G.S.probWith F (G.withPrf f (G.boxPlay B (onBox G B first earlier A)) >>= test) =
    G.S.probWith F (G.withPrf f (G.play A) >>= test)

/-- Sessions use the key that was input: `t` corrupt holders pass the check with any key `w'` and its tag. -/
def ChosenKeyRuns : Prop := ∀ G : Protocol, G.Valid → 0 < G.t → ∀ B (first : List G.Party), first.Nodup → first.length = G.t →
  (∀ i ∈ first, i ∈ G.corrupt) → ∀ sid : Sid G, sid.wellFormed → ∀ F f pk w sh w' ξ r given (test : G.S.Pub → Bool),
  let run : Prog (G.BoxApi B) Bool :=
    .query (.check first (.ofFn (G.shareOf (w' ++ #v[ξ, G.tag B w' ξ]) r))) fun _ =>
    .query (.presign 0 sid given) fun | .ok b _ => pure (test b.pub) | _ => pure false
  G.S.probWith F (do pure (← G.withPrf f (run.simulate (G.boxOracles B pk w sh) ([], {}))).1) =
    G.S.probWith F (do pure (test (← G.S.others (G.S.pre pk w')).1))

/-- Input a share of the key shifted by `e` for holder `i`, and report whether a session with this key runs. -/
def shifter (B : Box) (first : List G.Party) (i : G.Party) (e : G.Tagged) (sid : Sid G) (default : G.S.Signature) :
    G.BoxForger B := fun _ sh =>
  .query (.check first (.ofFn fun j => plus ((sh j).getD zeros) (if j = i then e else zeros))) fun _ =>
  .query (.presign 0 sid (.replicate _ (noCoins G))) fun | .stopped _ => pure ([], default) | _ => pure ([true], default)

def ShiftIsStopped : Prop := ForAll fun G => ∀ B : Box, B.Fits G → ∀ first : List G.Party, first.Nodup → first.length = G.t →
  ∀ i ∈ first, i ∈ G.corrupt → ∀ e, e ≠ zeros → ∀ F f sid default,
  G.S.probWith F (do pure ((← G.withPrf f (G.boxPlay B (shifter G B first i e sid default))).2.1.1 == [true])) ≤
    (B.degree : Rat) / 2 ^ G.S.lam

/-- A request in round 1 of `sid` for another message than `msg`, to a holder outside `served`. -/
def diverts (sid : Sid G) (msg : Bits) (served : G.Party → Bool) : Call G → Bool
  | .round1 s i _ m _ => s = sid ∧ m ≠ msg ∧ ¬served i
  | _ => false

/-- Under each rule the callers approve the requests for one message, again and for each quorum that the rule admits.
Other sessions do not matter, and neither do requests for other messages to holders that have answered. -/
def CallersApprove : Prop := ∀ G : Protocol, G.Valid → 0 < G.t → ∀ p p' : Plan G, p.Again p' → ∀ rule : Sid G → Duty G,
  (∀ Q ∈ [p.Q, p'.Q], (rule p.sid).rule = .log ∨ (rule p.sid).rule = .fixed Q ∨
    (rule p.sid).rule = .large ∧ p.sid.signers.length + G.t ≤ 2 * Q.count true) →
  ∀ F f pk w msg before between test,
  before.AtMost (starts G p.sid) 0 → before.AtMost (diverts G p.sid msg fun _ => false) 0 →
  (∀ b σ, (between b σ).AtMost (diverts G p.sid msg fun i => p.Q[i] ∧ i ∉ G.corrupt) 0) →
  let guarded := (twice G p p' msg msg pk before between).simulate (G.callers rule pk) []
  G.S.probWith F (do test (← G.withPrf f (guarded.simulate (G.oracles pk w) {})).1.1) =
    G.S.probWith F (finTwice G pk w msg msg >>= test)

/-- The winning condition, in words. -/
def ConditionsMean : Prop := ∀ (G : Protocol) (votes : List (Vote G)),
  let Complete sid Q msg := (∃ v ∈ votes, v.sid = sid ∧ v.Q = Q ∧ v.msg = msg) ∧
    ∀ i ∈ G.members Q, i ∉ G.corrupt → ∃ v ∈ votes, v.sid = sid ∧ v.Q = Q ∧ v.msg = msg ∧ v.party = i
  (∀ msg, G.signed votes msg ↔ ∃ sid Q, Complete sid Q msg) ∧
  (G.singleUse votes ↔ ∀ u ∈ votes, ∀ v ∈ votes, Complete u.sid u.Q u.msg → Complete v.sid v.Q v.msg → u.sid = v.sid →
    u.digest = v.digest)

/-- Each budget counts one kind of call. -/
def BudgetsCount : Prop := ∀ (G : Protocol) p q sid given i Q msg known a m first shares b key x y,
  let calls : List (Call G) := [.fn q, .sign msg, .presign sid given, .round1 sid i Q msg known, .round2 sid i msg a m]
  let box : List (BoxCall G) :=
    [.check first shares, .fn q, .sign msg, .presign b sid given, .round1 sid i Q msg known, .round2 sid i msg a m]
  let prf : List (PrfQ G) := [.fn q, .coins key x, .mask key y]
  calls.map (Call.isFn p) = [p q, false, false, false, false] ∧ calls.map Call.isSign = [false, true, false, false, false] ∧
  calls.map Call.isPresign = [false, false, true, false, false] ∧ calls.map Call.isRound1 = [false, false, false, true, false] ∧
  calls.map Call.isRound2 = [false, false, false, false, true] ∧
  box.map BoxCall.isCheck = [true, false, false, false, false, false] ∧
  (∀ r, box.map (BoxCall.leadsTo r) = false :: calls.map r) ∧
  prf.map (PrfQ.isFn p) = [p q, false, false] ∧ prf.map PrfQ.isCoins = [false, true, false] ∧
  prf.map PrfQ.isMask = [false, false, true] ∧
  (PrfQ.isOddMask (.mask key y) = false ↔ ∃ i j, i < j ∧ key = .pair (i, j)) ∧
  [Scheme.PreQ.fn q, .pre false, .pre true, .fin b msg].map (isFnOfPre p) = [p q, false, false, false]

/-- For a key of two elements the degrees 3 and 4 fail: a shift that depends on the key passes for every `ξ`. It moves
the key for degree 3, and `ξ` for degree 4. -/
def SmallDegreeFails : Prop := ∀ G : Protocol, G.Valid → G.S.r = 2 → ∀ w : G.S.Key,
  (∃ (e : G.S.Key) (eξ eϑ : G.K), e ≠ zeros ∧ ∀ ξ, G.tag ⟨3, 0⟩ w ξ + eϑ + G.tag ⟨3, 0⟩ (plus w e) (ξ + eξ) = 0) ∧
  ∃ eϑ, ∀ ξ, G.tag ⟨4, 0⟩ w ξ + eϑ + G.tag ⟨4, 0⟩ w (ξ + 1) = 0

/-- The hypotheses hold for every scheme over `GF(2^128)`, any number of holders below `2^128` and any `t - 1` corrupt
holders. With three holders and `t = 2`, an honest and a corrupt holder form a quorum. -/
def Instance : Prop := ∀ (S : Scheme) [DecidableEq S.PK] mu digest bits, S.lam = 128 →
  (∀ msg, Deterministic (mu msg)) → (∀ pk msg, Deterministic (digest pk msg)) →
  let G n t corrupt : Protocol := ⟨S, n, t, fun i => ⟨BitVec.ofNat _ (i.val + 1)⟩, corrupt, bits, mu, digest⟩
  (∀ n t corrupt, n < 2 ^ 128 → corrupt.length + 1 = t → (G n t corrupt).Valid ∧ ∀ P, ForAll P → P (G n t corrupt)) ∧
  ∀ given known, Plan.Fits (G := G 3 2 [2]) ⟨⟨[], [0, 1, 2]⟩, #v[true, false, true], [2, 1], given, known⟩

/-- The degrees for MQOM and SDitH at level 1. -/
def DegreesFit : Prop := ∀ (G : Protocol) salt, (G.S.r = 2 → Box.Fits ⟨5, salt⟩ G) ∧ (G.S.r = 5 → Box.Fits ⟨7, salt⟩ G)

abbrev Input := G.CoinsInput ⊕ G.MaskInput
abbrev Value := Coins G ⊕ G.Word

def use (key : KeyName G) : Input G → Prog G.PrfSig (Value G)
  | .inl x => .query (.coins key x) fun u => pure (.inl u)
  | .inr x => .query (.mask key x) fun u => pure (.inr u)

/-- Three calls of the PRF, with a call of a function after the first. -/
def three (a b c : KeyName G × Input G) (q : G.S.Query) : Prog G.PrfSig (List (Value G)) := do
  let u ← use G a.1 a.2
  .query (.fn q) fun _ => do pure [u, ← use G b.1 b.2, ← use G c.1 c.2]

/-- Among three calls, a name stands for one uniform key on both kinds of input, and another name for an independent key. -/
def OneKeyPerName : Prop := ∀ (G : Protocol) (f : Prf G) a b c q,
  let value κ : Input G → Value G := Sum.map (f.coins κ) (f.mask κ)
  G.withPrf f (three G a b c q) = do
    let κ ← bits _
    .query q fun _ => do
      let κ' ← if b.1 = a.1 then pure κ else bits _
      let κ'' ← if c.1 = b.1 then pure κ' else if c.1 = a.1 then pure κ else bits _
      pure [value κ a.2, value κ' b.2, value κ'' c.2]

/-- Among three calls, a name and an input stand for one uniform value, and any other pair for an independent value. -/
def OneValuePerInput : Prop := ∀ (G : Protocol) a b c q,
  let draw : Input G → Prog G.S.All (Value G)
    | .inl _ => do pure (.inl (← G.randomCoins))
    | .inr _ => do pure (.inr (← vec GF.random _))
  G.withRandom (three G a b c q) = do
    let u ← draw a.2
    .query q fun _ => do
      let v ← if b.1 = a.1 ∧ b.2 = a.2 then pure u else draw b.2
      let w ← if c.1 = b.1 ∧ c.2 = b.2 then pure v else if c.1 = a.1 ∧ c.2 = a.2 then pure u else draw c.2
      pure [u, v, w]

/-- The collision game is won by two messages that differ and agree in a digest, and in no other way. -/
def CollisionMeans : Prop := ∀ (G : Protocol) pk m m' μ μ' Y Y', G.mu m = pure μ → G.mu m' = pure μ' →
  G.digest pk m = pure Y → G.digest pk m' = pure Y' →
  G.crGame (pure (pk, m, m')) = pure (decide (m ≠ m' ∧ (μ = μ' ∨ Y = Y')))

end Selection.Protocol.Sanity
