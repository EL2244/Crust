import Refine.MoulinBlock.Statement.Code
import Block.Statement.Wire
import Block.Witness.Main
/-! # The game with blocks, played with the translated calls

The machines of Block.Statement.Scheme, where the translated code forms each message and check share, tests the
revealed values and assembles the signature. It also draws the weights and the matrix. The model keeps these: the order of
rounds, the spent attempts, the consent, the verifier, the key and the sums that a party stores, the Lagrange weights, the pad
on the share of s₁ and the test that check shares sum to 0. A step asks the model's questions of H, and the code then runs on
the answers. Preprocessing, the coin of a block and channels are the model's ideal resources. All blocks of a game take one
parameter set, as a key keeps its key set.

The code does not take wide masks over 2^61, dithers over 2^62, a share outside F_P where it holds one in F_P, a committee
of over 128 parties or fewer than T, a message longer than Usize.max, or preprocessing that changed during an attempt. The
adversary can name such values, and a drawn wide mask is over the bound in the far tail of its Gaussian. A lenient set-up then
takes the model's step, and a strict one does nothing. -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Result Common Common.Threshold Common.Channels _root_.Moulin moulin_unaided Finset Classical Function
open _root_.MoulinUnaided (Auth assemble)
open Refine.MoulinUnaided (Setup must KeyingFits Sized)
open Refine.MoulinUnaided.Code (firstMessage seed seedCheck weights rhoOf opened openedCheck accepted conforms batchCheck pickOf)
open _root_.Block Refine.Feed
open MoulinTracked.Signer (Slot row Loss bound toLattices toForgery)
variable [g : Grade]

instance : Inhabited Val := ⟨0⟩
def Fits (me : Fetched) : Prop := ∀ a, size (me.dithers a).1 ≤ 2 ^ 62 ∧ size (me.dithers a).2 ≤ 2 ^ 62
/-- The code's state of an attempt after round 2, with what the party held then. -/
abbrev Kept := Fetched × Loaded × online.SentV
abbrev State := Machine × (ℕ → Option Kept)
abbrev Stepped := Party ((Option (ℕ × LateSeed × (Fin 21 → Fq)) × List (Note τ)) × State)

namespace Played
variable (σ : Setup) (i n : ℕ) (m : Machine)
/-- The two parts of the stored shares sh_i and sq_i: the dealt points and the public sums. -/
def dealt (o : ℕ) : Dealt := (m.stored o).elim 0 fun x => (m.got o x.new).dealt
def sums (o : ℕ) : Auth × Vec 5 ℤ := (m.stored o).elim 0 fun x => (x.D, x.dq)

/-- The step on values that the code does not take. -/
def other (r : Machine.Result) : Machine.Result := if σ.lenient then r else m.quiet

def keying (sid : ℕ) (t : Task) (L : List In) : Machine.Result :=
  letI := σ.ext σ.off
  let me := m.got sid false; let gen : Bool := t matches .keygen _; let first := t.first i; let o := t.old.getD 0
  let at' (L : List In) := Place.at ⟨sid, t, none, L⟩; let next := m.set n (Run.keying sid t L)
  if ¬ KeyingFits (keyed me) then other σ m (m.keying i n sid t L) else
  match L, t with
  | [], _ => do
    act (.send (at' L) (renamed (must (firstMessage σ (keyed me) first gen (t.weight Fp i) (dealt m o).1 (sums m o).1))))
    next.quiet
  | [.sums ..], _ => do act (.send (at' L) (renamed (must (seed σ (keyed me) first gen)))); next.quiet
  | [.seed sd, .sums D _ _], _ => do act (.commit (at' L) (must (seedCheck σ (keyed me) first gen sd D))); next.quiet
  | [.go, .committed, .seed sd, .sums D a db], _ => m.given (act (.passes (at' [.seed sd, .sums D a db]))) do
    let u ← ora (.weights (label sid) sd)
    let w := weights σ (label sid) sd u
    let rho := must (rhoOf σ sd)
    let A ← ora (.expandA rho)
    act (.send (at' L) (renamed (must (opened σ (keyed me) first gen w rho A D a db))))
    pure ((if gen then some (sid, sd, must (MoulinUnaided.Code.listing σ (keyed me) w)) else none, []), next)
  | [.opened Xi b t', .go, _, .seed sd, .sums D a db], _ => do
    let u ← ora (.weights (label sid) sd)
    let w := weights σ (label sid) sd u
    let rho := must (rhoOf σ sd)
    let A ← ora (.expandA rho)
    act (.commit (at' L) (must (openedCheck σ (keyed me) first gen w rho A D a db Xi b t')))
    next.quiet
  | [.listed l, .committed, .opened Xi b t', x, y, .seed sd, .sums D a db], .keygen c =>
    if ¬ Sized (committee c) then other σ m (m.keying i n sid t L) else
    m.given (act (.passes (at' [.opened Xi b t', x, y, .seed sd, .sums D a db]))) do
      let u ← ora (.weights (label sid) sd)
      let w := weights σ (label sid) sd u
      if must (accepted σ b t') ∧ must (conforms σ w 0 a db Xi (committee c) l) then
        pure ((none, [.key (keyOf sd t')]), m.store n sid ⟨⟨keyOf sd t', c⟩, false, 0, dqOf 0 a⟩)
      else m.quiet
  | _, _ => m.keying i n sid t L
def join (sid : ℕ) (t : Task) (h : Holding τ) (listed : Bool) (L : List In) : Machine.Result :=
  letI := σ.ext σ.off
  match listed, L with
  | false, [.seed sd, x] => m.given (act (.passes (Place.at ⟨sid, t, none, [.seed sd, x]⟩))) do
    match ← m.fetch sid t true with
    | some m => do
      let u ← ora (.weights (label sid) sd)
      let w := weights σ (label sid) sd u
      pure ((some (sid, sd, must (MoulinUnaided.Code.listing σ (keyed (m.got sid true)) w)), []), m.set n (Run.joining sid t h true))
    | none => m.quiet
  | true, [.listed l, .opened Xi b t', x, y, .seed sd, .sums D a db] =>
    if ¬ Sized (committee h.com) then other σ m (m.join n sid t h listed L) else
    m.given (act (.passes (Place.at ⟨sid, t, none, [.opened Xi b t', x, y, .seed sd, .sums D a db]⟩))) do
      let u ← ora (.weights (label sid) sd)
      let w := weights σ (label sid) sd u
      if must (conforms σ w D a db Xi (committee h.com) l) then pure ((none, [.key h.key]), m.store n sid ⟨h, true, D, dqOf D a⟩)
      else m.quiet
  | _, _ => m.join n sid t h listed L
def batch (sid : ℕ) (t : Task) (old : ℕ) (h : Holding τ) (L : List In) : Machine.Result :=
  letI := σ.ext σ.off
  let me := m.got sid false; let first := t.first i
  let at' (L : List In) := Place.at ⟨sid, t, none, L⟩; let next := m.set n (Run.batch sid t old h L)
  if ¬ Fits me then other σ m (m.batch i n sid t old h L) else
  match L with
  | [] => do
    let A ← ora (.expandA h.key.1)
    act (.send (at' L) (must (Code.batchFirst σ me first ⟨h.key.1, A, h.key.2⟩ (t.weight Fp i) (dealt m old).1 (sums m old).1)))
    next.quiet
  | [.loaded D _] => do act (.commit (at' L) (must (batchCheck σ (keyed me) first D))); next.quiet
  | _ => m.batch i n sid t old h L
variable (κ : ℕ → Option Kept)
def keeping (r : Machine.Result) : Stepped := (fun y => (y.1, y.2, κ)) <$> r
/-- Round 2 asks H where the model asks it, and the code runs on these answers. -/
def online (sid : ℕ) (a : Slot) (msg : Bytes) (c : Option Pick) (L : List In) : Stepped :=
  (m.loaded sid).elim (keeping κ m.quiet) fun b =>
  let me := m.got sid false; let first := b.task.first i
  let send (y : Val) := act (.send (Place.at ⟨sid, b.task, (a, msg), L ++ [.loaded b.D b.dw]⟩) y)
  let next (c : Option Pick) := (m.set n (Run.online sid a msg c L)).quiet
  let model := keeping (update κ n none) (other σ m (m.online i n sid a msg c L))
  if ¬ Fits me ∨ Usize.max < msg.length then model else do
  let A ← ora (.expandA b.hold.key.1)
  let pk : PK := ⟨b.hold.key.1, A, b.hold.key.2⟩
  letI := σ.ext σ.off
  match L, c, κ n with
  | [], _, _ => do
    act (.follow b.run); send (must (Code.openW σ me first pk a (b.dw a)))
    pure ((none, [.release []]), m.set n (Run.online sid a msg none L), κ)
  | [.W W'], _, _ => do
    let asks := digest call pk msg >>= fun mu => (me.attempt first A a).openV first call row b.D.1 A mu W'
    let r ← (fed σ.off asks fun H => must (@Code.openV g σ (σ.ext H) me first pk a (b.dw a) b.D msg W')).via fun y => ora (.hash y)
    match r with
    | some (s, v) => do send (Field.v.of (v.val : Fp)); keeping (update κ n (some (me, b, s))) (next (pickOf s))
    | none => keeping κ (m.set n none).quiet
  | [.v v', .W _], some _, some (_, _, s) => do send (must (Code.openCheck σ s v')); keeping κ (next c)
  | [.sum σ', .v v', .W _], some _, some (_, _, s) => do
    send (must (Code.respond σ me s v' σ' (b.task.weight Fq i) (dealt m b.old).2.1 (sums m b.old).2))
    keeping κ (m.set n none).quiet
  | _, _, _ => keeping κ m.quiet
/-- Later rounds read the kept state, if the party still holds what it held in round 2. -/
def later (sid : ℕ) (a : Slot) (msg : Bytes) (c : Option Pick) (L : List In) : Stepped :=
  if c.isSome ∧ ¬ ∃ x ∈ κ n, m.got sid false = x.1 ∧ m.loaded sid = some x.2.1 then
    keeping (update κ n none) (other σ m (m.online i n sid a msg c L))
  else online σ i n m κ sid a msg c L
/-- An honest coordinator's last step. -/
def gather (key : Key) (msg : Bytes) (pub : Vec 5 Fp × Vec 6 Fp) (W' : Fin 768 → Fp) (Z : Vec 5 Fp) : Stepped :=
  if Usize.max < msg.length then keeping κ (other σ m (m.gather n key msg pub W' Z)) else do
  let A ← ora (.expandA key.1)
  let pk : PK := ⟨key.1, A, key.2⟩
  let asks : Prog Bytes (fun _ => Out) (Option (Option Sig)) := do
    let mu ← digest call pk msg
    let p ← pick call A mu (unpack W' + pubDigits A pub)
    p.mapM fun p => assemble call pk msg p W' (pubDigits A pub) (liftVec g.size.lift₁ pub.1 0) Z
  let r ← (fed σ.off asks fun H => must (@Code.gather g σ (σ.ext H) pk pub msg W' Z)).via fun y => ora (.hash y)
  match r with
  | some y => pure ((none, y.toList.map .signature), m.set n none, κ)
  | none => keeping κ m.quiet

def start : Command τ → Stepped
  | .keygen c (.keygen sid) => keeping κ do
    match ← m.fetch sid (.keygen c) false with
    | some m => keying σ i n m sid (.keygen c) []
    | none => m.quiet
  | .reshare h c (.reshare sid old S false) => keeping κ <|
    if ∃ x ∈ m.stored old, x.hold = h then do
      match ← m.fetch sid (.reshare old h S c) false with
      | some m => keying σ i n m sid (.reshare old h S c) []
      | none => m.quiet
    else m.quiet
  | .other (.batch sid old S k) => keeping κ <| (m.stored old).elim m.quiet fun x => do
    match ← m.fetch sid (.batch old x.hold S k) false with
    | some m => batch σ i n m sid (.batch old x.hold S k) old x.hold []
    | none => m.quiet
  | .sign ⟨h, S, msg, .attempt sid a⟩ =>
    if (∃ b ∈ m.loaded sid, b.hold = h ∧ b.task.S = S) ∧ (sid, a) ∉ m.spent then
      online σ i n { m with spent := insert (sid, a) m.spent } κ sid a msg none []
    else keeping κ m.quiet
  | c => keeping κ (m.start i n c)
def step : Command τ ⊕ In → Stepped
  | .inl c => start σ i n m κ c
  | .inr x => match m.runs n, x with
    | some (.keying sid t L), x => keeping κ (keying σ i n m sid t (x :: L))
    | some (.joining sid t h listed), .view L => keeping κ (join σ n m sid t h listed L)
    | some (.batch sid t old h L), x => keeping κ (batch σ i n m sid t old h (x :: L))
    | some (.online sid a msg c L), x => later σ i n m κ sid a msg c (x :: L)
    | some (.gathering key msg), .last pub W' Z => gather σ n m κ key msg pub W' Z
    | _, _ => keeping κ m.quiet
end Played

/-- The machines on code. -/
def onCode (σ : Setup) (Q : Caps) : Feed.Code (scheme Q) :=
  .onBoard (protocol Q) State (fun _ m => (m, fun _ => none)) fun i n x _ s => Played.step σ i n s.1 s.2 x
/-- The chance of a forgery against them, when E answers the oracles. -/
def codeForgery (σ : Setup) (Q : Caps) (E : Env IdealSigner.Oracle IdealSigner.Oracle.Answer) (C : Finset ℕ)
    (A : Adversary (onCode σ Q).scheme (Forgery τ)) : ℝ :=
  (capped _ Q).adv E C ((capped _ Q).unanswered 4) A
/-- The chance that an honest coordinator's live session notes a valid signature. -/
def codeDelivery (σ : Setup) (Q : Caps) (E : Env IdealSigner.Oracle IdealSigner.Oracle.Answer) (C : Finset ℕ)
    (A : Adversary (onCode σ Q).scheme (Session τ × Request τ)) : ℝ := (capped _ Q).adv E C (capped _ Q).delivered A
omit g in
/-- **The game on the code is the model's game**, for forgery and for delivery, with random oracles and with any fixed
answers, if the set-up is lenient. -/
def SameGame : Prop := ∀ [Grade] σ Q C E, σ.lenient → E = .random IdealSigner.Oracle.law ∨ (∃ t, E = .fixed t) →
  (∀ A, codeForgery σ Q E C A = (model Q).adv E C ((model Q).unanswered 4) ((onCode σ Q).relay A)) ∧
  ∀ A, codeDelivery σ Q E C A = (model Q).adv E C (model Q).delivered ((onCode σ Q).relay A)
/-- A forger against the code with n calls of the oracles and M other moves, in a lenient set-up, when the drawn blocks hold at
most N attempts, at most 2^60 are requested, and a check may name one value. -/
def Counted (σ : Setup) (Q : Caps) (A : Adversary (onCode σ Q).scheme (Forgery τ)) (N n M : ℕ) : Prop :=
  σ.lenient ∧ 238 * Q.blocks ≤ N ∧ Q.attempts ≤ 2 ^ 60 ∧ Q.names = 1 ∧ (∀ i, Law.Calls Move.isOracle (A i) n) ∧ Sends Move.isOracle A M
/-- It gives the solvers of Block.Secure, at the loss l of the nonce's rejection theorem. -/
def Bounded (N : ℕ) (l : Loss) : Prop := ∀ σ Q C A α n M, Counted σ Q A N n M → 1 < α → α ≤ 2 ^ 16 → n + 510 * M ≤ 2 ^ 256 →
  let B := reduction Q C ((onCode σ Q).relay A); let won := codeForgery σ Q (.random IdealSigner.Oracle.law) C A
  won ≤ bound l Q.resharings α (toLattices Q.signer B) + Q.extra n M ∧
  won ≤ bound l Q.resharings α (toForgery Q.signer B + hashed n M / 2 ^ 512) + Q.extra n M
/-- The same at the order 2^12, with at most 2^22 resharings and 2^180 calls and moves. -/
def Figured (N : ℕ) (κ p : ℝ) (e : ℕ) : Prop := ∀ σ Q C A n M, Counted σ Q A N n M → Q.resharings ≤ 2 ^ 22 → n + M ≤ 2 ^ 180 →
  let B := reduction Q C ((onCode σ Q).relay A); let won := codeForgery σ Q (.random IdealSigner.Oracle.law) C A
  won ≤ κ * (toLattices Q.signer B + 1 / 2 ^ 4000) ^ p + 1.05 / 2 ^ e + 1 / 2 ^ 71 ∧
  won ≤ κ * (toForgery Q.signer B + 1 / 2 ^ 300) ^ p + 1.05 / 2 ^ e + 1 / 2 ^ 71
omit g in
/-- **The bounds carry over**, at each set as the only set under the key. -/
def Carried : Prop :=
  (@Bounded ⟨.small⟩ (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Bounded ⟨.small⟩ (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Bounded ⟨.large⟩ (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Bounded ⟨.large⟩ (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
omit g in
/-- **In numbers.** -/
def InNumbers : Prop := (@Figured ⟨.small⟩ (2 ^ 60) 1.06 0.9991 130 ∧ @Figured ⟨.small⟩ (2 ^ 64) 1.24 0.9982 131) ∧
  @Figured ⟨.large⟩ (2 ^ 60) 1.09 0.999 128 ∧ @Figured ⟨.large⟩ (2 ^ 64) 1.37 0.9976 130
/-- The same machines on the real messages of Block.Statement.Wire, whose pads, tags and commitments are the model's. -/
def onWire (σ : Setup) (f : Wire.Functions) (Q : Caps) : Feed.Code (Real (protocol Q) (Wire.suite f)) :=
  .onWire (protocol Q) (Wire.suite f) State (fun _ m => (m, fun _ => none)) fun i n x _ s => Played.step σ i n s.1 s.2 x
omit g in
/-- **With random oracles the game on the code is the model's there too**, so each bound on wireForgery bounds it. -/
def SameWire : Prop := ∀ [Grade] σ f Q C (A : Adversary (onWire σ f Q).scheme (Forgery τ)), σ.lenient →
  (capped _ Q).adv (.random IdealSigner.Oracle.law) C ((capped _ Q).unanswered 4) A = Wire.wireForgery f Q C ((onWire σ f Q).relay A)
/-- The bounds of Block.Wire.Secure, with the cost of real messages. Moves are counted as they are relayed, which is once each. -/
def Wired (N : ℕ) (l : Loss) : Prop := ∀ σ f Q C (A : Adversary (onWire σ f Q).scheme (Forgery τ)) α n M, σ.lenient →
  238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → let A' := (onWire σ f Q).relay A; Wire.Within f Q A' α n M →
  let B := reduction Q C (simulator 2 A'); let more := Q.extra n (5 * M) + Wire.wireCost f Q C A'
  let won := (capped _ Q).adv (.random IdealSigner.Oracle.law) C ((capped _ Q).unanswered 4) A
  won ≤ bound l Q.resharings α (toLattices Q.signer B) + more ∧
  won ≤ bound l Q.resharings α (toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512) + more
omit g in
/-- **The bounds on real messages carry over too.** -/
def CarriedOnWire : Prop :=
  (@Wired ⟨.small⟩ (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Wired ⟨.small⟩ (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Wired ⟨.large⟩ (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Wired ⟨.large⟩ (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- Party 0 ran the four rounds on code: it sent round 1 in a run that has ended and whose state after round 2 is still kept,
which only rounds 2 to 4 leave so. -/
def Ran {σ Q} (c : Config (onCode σ Q).scheme) : Prop := ∃ n, c.log.Noted 0 n (.release []) ∧ ((c.state 0).2 n).isSome ∧
  (c.state 0).1.runs n = none ∧ ∃ s o l, .step 0 n (.inr (.sum s)) o l ∈ c.log.events
omit g in
/-- **The code reaches a signature, in a strict set-up too.** The network is the relay of Block.Witness. Parties 0 and 1
make a key, where party 1 is corrupt and names shares 0. A coin, a block and any one of its attempts follow. With random
oracles the run ends with a positive chance in a valid signature that is built from the sums of the four rounds. The chance is
shown along one path, on which the key, the matrix, the nonce, all masks and the MAC keys are 0, the hash is constant and the test rejects the attempt, whose
response shows since the keys of its cover are 0. Most messages on it
are 0, as for a call that fails, so Returns says apart that the calls return. -/
def Delivers : Prop := ∀ [Grade] σ a msg, msg.length ≤ Usize.max → let Q := Witness.caps
  ∃ A : Adversary (onCode σ Q).scheme (Session τ × Request τ),
    let win : Goal (onCode σ Q).scheme (Session τ × Request τ) := fun x c => do
      pure ((← (capped _ Q).delivered x c) ∧ Ran c ∧
        Witness.Built c.log id (fun i => (c.state i).1) (Witness.shown c.shared.2 c.log.Corrupt msg) 0 x.1 x.2)
    (onCode σ Q).relay A = Witness.relay a msg ∧ 0 < (capped _ Q).adv (.random IdealSigner.Oracle.law) {1} win A
omit g in
/-- **The goal of the bounds is no empty event.** In a lenient set-up the forger of Block.Witness, which bets on t₁ = 0,
wins against the code with a positive chance. -/
def Forges : Prop := ∀ [Grade] σ msg, σ.lenient → ∃ A, (onCode σ Witness.caps).relay A = Witness.forger msg ∧
  0 < codeForgery σ Witness.caps (.random IdealSigner.Oracle.law) {1} A
omit g in
/-- The dithers that an honest party draws always fit the code. -/
def Fitting : Prop := ∀ k, ∀ e ∈ (dither (kitOf k).d₁ (kitOf k).d₂).support, size e.1 ≤ 2 ^ 62 ∧ size e.2 ≤ 2 ^ 62
end Refine.MoulinBlock
