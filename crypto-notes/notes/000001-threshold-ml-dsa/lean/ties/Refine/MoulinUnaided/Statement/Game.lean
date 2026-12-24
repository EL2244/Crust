import Refine.MoulinUnaided.Statement.Code
import Refine.Feed.Statement
import MoulinUnaided.Statement.Wire
import MoulinUnaided.Witness.Forced
/-! # The game of unaided Moulin, played with the translated calls

The machines of MoulinUnaided.Statement.Scheme, where the translated code forms each message and check share, tests the revealed
values and assembles the signature. It also draws the weights and the matrix. The model keeps these: the order of rounds, the
spent attempts, the consent, the verifier, the key and the sums that a party stores, the Lagrange weights, the pad on the share of s₁ and the test that check shares sum to 0. A step asks
the model's questions of H, and the code then runs on the answers. Preprocessing and channels are the model's ideal resources.

The code does not take wide masks over 2^61, dithers over 2^62, a share outside F_P where it holds one in F_P, a committee
of over 128 parties or fewer than T, a message longer than Usize.max, or preprocessing that changed during an attempt. The
adversary can name such masks, shares and messages, and a drawn wide mask is over the bound in the far tail of its Gaussian. A lenient set-up then takes the
model's step, and a strict one does nothing. -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Result Common Common.Threshold Common.Channels _root_.Moulin _root_.MoulinUnaided moulin_unaided moulin_mpc Finset Classical Function
open Refine.Feed

instance : Inhabited Val := ⟨0⟩
/-- The shares of the values of a row lie in F_P. -/
def InPrime {κ : Type} (h : Held κ) : Prop := ∀ k, ∃ x, h.2.1 k = el x
def KeyingFits (me : Fetched) : Prop := size (wideValues me.wide) ≤ 2 ^ 61 ∧ (∀ r, InPrime (me.keying.2.2.1 r)) ∧
  (∀ r, InPrime (me.keying.2.2.2.1 r)) ∧ InPrime me.keying.2.2.2.2.1 ∧ ∀ r, InPrime (me.keying.2.2.2.2.2 r)
def Fits (me : Fetched) : Prop := ∀ a, size (me.dithers a).1 ≤ 2 ^ 62 ∧ size (me.dithers a).2 ≤ 2 ^ 62
def Sized (c : Committee τ) : Prop := c.T ≤ #c.parties ∧ #c.parties ≤ 128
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
  if ¬ KeyingFits me then other σ m (m.keying i n sid t L) else
  match L, t with
  | [], _ => do
    act (.send (at' L) (must (Code.firstMessage σ me first gen (t.weight Fp i) (dealt m o).1 (sums m o).1)))
    next.quiet
  | [.sums ..], _ => do act (.send (at' L) (must (Code.seed σ me first gen))); next.quiet
  | [.seed sd, .sums D _ _], _ => do act (.commit (at' L) (must (Code.seedCheck σ me first gen sd D))); next.quiet
  | [.go, .committed, .seed sd, .sums D a db], _ => m.given (act (.passes (at' [.seed sd, .sums D a db]))) do
    let g ← ora (.weights (label sid) sd)
    let w := Code.weights σ (label sid) sd g
    let rho := must (Code.rhoOf σ sd)
    let A ← ora (.expandA rho)
    act (.send (at' L) (must (Code.opened σ me first gen w rho A D a db)))
    pure ((if gen then some (sid, sd, must (Code.listing σ me w)) else none, []), next)
  | [.opened Xi b t', .go, _, .seed sd, .sums D a db], _ => do
    let g ← ora (.weights (label sid) sd)
    let w := Code.weights σ (label sid) sd g
    let rho := must (Code.rhoOf σ sd)
    let A ← ora (.expandA rho)
    act (.commit (at' L) (must (Code.openedCheck σ me first gen w rho A D a db Xi b t')))
    next.quiet
  | [.listed l, .committed, .opened Xi b t', x, y, .seed sd, .sums D a db], .keygen c =>
    if ¬ Sized c then other σ m (m.keying i n sid t L) else
    m.given (act (.passes (at' [.opened Xi b t', x, y, .seed sd, .sums D a db]))) do
      let g ← ora (.weights (label sid) sd)
      let w := Code.weights σ (label sid) sd g
      if must (Code.accepted σ b t') ∧ must (Code.conforms σ w 0 a db Xi c l) then
        pure ((none, [.key (keyOf sd t')]), m.store n sid ⟨⟨keyOf sd t', c⟩, false, 0, dqOf 0 a⟩)
      else m.quiet
  | _, _ => m.keying i n sid t L
def join (sid : ℕ) (t : Task) (h : Holding τ) (listed : Bool) (L : List In) : Machine.Result :=
  letI := σ.ext σ.off
  match listed, L with
  | false, [.seed sd, x] => m.given (act (.passes (Place.at ⟨sid, t, none, [.seed sd, x]⟩))) do
    match ← m.fetch sid t true with
    | some m => do
      let g ← ora (.weights (label sid) sd)
      let w := Code.weights σ (label sid) sd g
      pure ((some (sid, sd, must (Code.listing σ (m.got sid true) w)), []), m.set n (Run.joining sid t h true))
    | none => m.quiet
  | true, [.listed l, .opened Xi b t', x, y, .seed sd, .sums D a db] =>
    if ¬ Sized h.com then other σ m (m.join n sid t h listed L) else
    m.given (act (.passes (Place.at ⟨sid, t, none, [.opened Xi b t', x, y, .seed sd, .sums D a db]⟩))) do
      let g ← ora (.weights (label sid) sd)
      let w := Code.weights σ (label sid) sd g
      if must (Code.conforms σ w D a db Xi h.com l) then pure ((none, [.key h.key]), m.store n sid ⟨h, true, D, dqOf D a⟩)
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
    act (.send (at' L) (must (Code.batchFirst σ me first t.size ⟨h.key.1, A, h.key.2⟩ (t.weight Fp i) (dealt m old).1 (sums m old).1)))
    next.quiet
  | [.loaded D _] => do act (.commit (at' L) (must (Code.batchCheck σ me first D))); next.quiet
  | _ => m.batch i n sid t old h L
variable (κ : ℕ → Option Kept)
def keeping (r : Machine.Result) : Stepped := (fun y => (y.1, y.2, κ)) <$> r
/-- Round 2 asks H where the model asks it, and the code runs on these answers. -/
def online (sid : ℕ) (a : Slot) (msg : Bytes) (c : Option Pick) (L : List In) : Stepped :=
  (m.loaded sid).elim (keeping κ m.quiet) fun b =>
  let me := m.got sid false; let first := b.task.first i; let k := b.task.size
  let send (y : Val) := act (.send (Place.at ⟨sid, b.task, (a, msg), L ++ [.loaded b.D b.dw]⟩) y)
  let next (c : Option Pick) := (m.set n (Run.online sid a msg c L)).quiet
  let model := keeping (update κ n none) (other σ m (m.online i n sid a msg c L))
  if ¬ Fits me ∨ Usize.max < msg.length then model else do
  let A ← ora (.expandA b.hold.key.1)
  let pk : PK := ⟨b.hold.key.1, A, b.hold.key.2⟩
  letI := σ.ext σ.off
  match L, c, κ n with
  | [], _, _ => do
    act (.follow b.run); send (must (Code.openW σ me first k pk a (b.dw a)))
    pure ((none, [.release []]), m.set n (Run.online sid a msg none L), κ)
  | [.W W'], _, _ => do
    let asks := digest call pk msg >>= fun mu => (me.attempt first k A a).openV first call k.row b.D.1 A mu W'
    let r ← (fed σ.off asks fun H => must (@Code.openV σ (σ.ext H) me first b.D k pk a (b.dw a) msg W')).via fun y => ora (.hash y)
    match r with
    | some (s, v) => do send (Field.v.of (v.val : Fp)); keeping (update κ n (some (me, b, s))) (next (Code.pickOf s))
    | none => keeping κ (m.set n none).quiet
  | [.v v', .W _], some _, some (_, _, s) => do send (must (Code.openCheck σ k s v')); keeping κ (next c)
  | [.sum σ', .v v', .W _], some _, some (_, _, s) => do
    send (must (Code.respond σ me k s v' σ' (b.task.weight Fq i) (dealt m b.old).2.1 (sums m b.old).2))
    keeping κ (m.set n none).quiet
  | _, _, _ => keeping κ m.quiet
/-- Later rounds read the kept state, if the party still holds what it held in round 2. -/
def later (sid : ℕ) (a : Slot) (msg : Bytes) (c : Option Pick) (L : List In) : Stepped :=
  if c.isSome ∧ ¬ ∃ x ∈ κ n, m.got sid false = x.1 ∧ m.loaded sid = some x.2.1 then
    keeping (update κ n none) (other σ m (m.online i n sid a msg c L))
  else online σ i n m κ sid a msg c L
/-- An honest coordinator's last step. -/
def gather (key : Key) (msg : Bytes) (k : Size) (pub : Vec 5 Fp × Vec 6 Fp) (W' : Fin 768 → Fp) (Z : Vec 5 Fp) : Stepped :=
  if Usize.max < msg.length then keeping κ (other σ m (m.gather n key msg k pub W' Z)) else do
  let A ← ora (.expandA key.1)
  let pk : PK := ⟨key.1, A, key.2⟩
  let asks : Prog Bytes (fun _ => Out) (Option (Option Sig)) := do
    let mu ← digest call pk msg
    let p ← pick call A mu (unpack W' + pubDigits k A pub)
    p.mapM fun p => assemble call pk msg p W' (pubDigits k A pub) (liftVec k.lift₁ pub.1 0) Z
  let r ← (fed σ.off asks fun H => must (@Code.gather σ (σ.ext H) k pk pub msg W' Z)).via fun y => ora (.hash y)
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
    | some (.gathering key msg), .last k pub W' Z => gather σ n m κ key msg k pub W' Z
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
/-- **The game on the code is the model's game**, for forgery and for delivery, with random oracles and with any fixed
answers, if the set-up is lenient. -/
def SameGame : Prop := ∀ σ Q C E, σ.lenient → E = .random IdealSigner.Oracle.law ∨ (∃ g, E = .fixed g) →
  (∀ A, codeForgery σ Q E C A = (model Q).adv E C ((model Q).unanswered 4) ((onCode σ Q).relay A)) ∧
  ∀ A, codeDelivery σ Q E C A = (model Q).adv E C (model Q).delivered ((onCode σ Q).relay A)
/-- **The bounds carry over.** In a lenient set-up, a forger against the code with n calls of the oracles and M other moves gives
the solvers of MoulinUnaided.Secure. -/
def Carried : Prop := ∀ σ Q C (A : Adversary (onCode σ Q).scheme (Forgery τ)) α n M, σ.lenient → Q.names = 1 →
  IdealSigner.Range Q.signer α → (∀ i, Law.Calls Move.isOracle (A i) n) → Sends Move.isOracle A M → n + 558 * M ≤ 2 ^ 256 →
  let B := reduction Q C ((onCode σ Q).relay A); let won := codeForgery σ Q (.random IdealSigner.Oracle.law) C A
  won ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + Q.extra n M ∧
  won ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toForgery Q.signer B + hashed n M / 2 ^ 512) + Q.extra n M
/-- The same machines on the real messages of MoulinUnaided.Statement.Wire, whose pads, tags and commitments are the model's. -/
def onWire (σ : Setup) (f : Functions) (Q : Caps) : Feed.Code (Real (protocol Q) (suite f)) :=
  .onWire (protocol Q) (suite f) State (fun _ m => (m, fun _ => none)) fun i n x _ s => Played.step σ i n s.1 s.2 x
/-- **With random oracles the game on the code is the model's there too**, so each bound on wireForgery bounds it. -/
def SameWire : Prop := ∀ σ f Q C (A : Adversary (onWire σ f Q).scheme (Forgery τ)), σ.lenient →
  (capped _ Q).adv (.random IdealSigner.Oracle.law) C ((capped _ Q).unanswered 4) A = wireForgery f Q C ((onWire σ f Q).relay A)
/-- Party 2 ran the four rounds on code: it sent round 1 in a run that has ended and whose state after round 2 is still kept,
which only rounds 2 to 4 leave so. The sum that opened round 4 cancels its mask φ, so the check value is 0. -/
def Ran {σ Q} (c : Config (onCode σ Q).scheme) : Prop := ∃ n, c.log.Noted 2 n (.release []) ∧ ((c.state 2).2 n).isSome ∧
  (c.state 2).1.runs n = none ∧ ∃ s o l, .step 2 n (.inr (.sum s)) o l ∈ c.log.events ∧
    s + (((c.state 2).1.got 2 false).batch.2.2 0).1.2.1 = 0
/-- **The code reaches a signature, in a strict set-up too.** The network is the honest relay of MoulinUnaided.Controls, which stops
when a sum is missing. Parties 0 and 1 make a key and move it to parties 2 and 3, where 1 and 3 are corrupt and name shares 0.
A batch and one attempt follow. At one table g, and so with random oracles, the run ends with a positive chance in a valid
signature under a key other than 0, whose response is the true one and which the verifier tells from near misses
(Controls.Checked). The chance is shown along one path, on which the key has one coefficient 1 and the MAC keys, the wide
masks and the dithers are 0. -/
def Delivers : Prop := ∃ g, ∀ σ, let Q := Controls.caps; ∃ A : Adversary (onCode σ Q).scheme (Session τ × Request τ),
  let win : Goal (onCode σ Q).scheme (Session τ × Request τ) := fun x c => do
    pure ((← (capped _ Q).delivered x c) ∧ Controls.Checked g (c.log.Noted x.1.i x.1.run) x.2 c.shared.1 ∧ Ran c)
  (onCode σ Q).relay A = Controls.relay [] ∧ 0 < fixed g ((capped _ Q).game {1, 3} win A) True ∧
    0 < (capped _ Q).adv (.random IdealSigner.Oracle.law) {1, 3} win A
/-- The dithers that an honest party draws always fit the code. -/
def Fitting : Prop := ∀ (k : Size), ∀ e ∈ k.dither.support, size e.1 ≤ 2 ^ 62 ∧ size e.2 ≤ 2 ^ 62
/-- A set-up of each kind exists, so these claims speak of something. -/
def Playable : Prop := ∀ b, ∃ σ : Setup, σ.lenient = b
end Refine.MoulinUnaided
