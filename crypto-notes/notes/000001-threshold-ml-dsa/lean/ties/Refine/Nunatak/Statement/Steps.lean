import Refine.Nunatak.Statement.Values
/-!
# The steps of one attempt

Each step of src/online.rs, on all incoming bytes, gives the reply, the next state and the kind of abort that the model's
functions give for the signer that takes it. A step first tests what the model's typed messages and ideal link leave out:
the length, the MAC over the transcript and the ranges of the values. Then it runs the lines of Protocol.parties for its
signer, on the message that the bytes name, with the rule of specs/nunatak.md at the model's step 3. The claims hold for every
function in place of the MAC.
-/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open nunatak (Abort)

/-! ## The link between the signers -/

/-- A MAC of 32 bytes, from a key, a label and data. -/
abbrev Mac := Bytes → Bytes → Bytes → Fin 32 → Fin 256
/-- The crate's MAC returns, and is mac. -/
def Macs [nunatak.Ext] (mac : Mac) : Prop := ∀ k l d,
  nunatak.hash.mac k l d ⦃ r => bytes r.val = List.ofFn (mac (bytes k.val) (bytes l.val) (bytes d.val)) ⦄
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
/-- The MAC with the key of a batch. -/
structure Link where (mac : Mac) (key : Bytes)
def Link.tag (L : Link) (purpose : String) (data : Bytes) : Bytes :=
  List.ofFn (L.mac L.key (ascii ("nunatak/sign-" ++ purpose)) data)
/-- A body with its MAC over the transcript log and the body. -/
def Link.seal (L : Link) (purpose : String) (log body : Bytes) : Bytes := body ++ L.tag purpose (log ++ body)
/-- The last 32 bytes of x are the MAC over the transcript log and the bytes before them. -/
def Link.Sealed (L : Link) (purpose : String) (log x : Bytes) : Prop := x = L.seal purpose log (x.take (x.length - 32))
/-- The start of a transcript: the batch's name, the attempt's number, and the formatted message after its length. -/
def header (sid : Bytes) (number : ℕ) (msg : Bytes) : Bytes := sid ++ le 4 number ++ le 8 msg.length ++ msg

/-! ## What a signer holds -/

/-- An attempt of the model with its nonce, under a key: ρ and A, t, and the pieces of the key. -/
structure Setting where
  (a : Rho × Mat) (t : Vec 6 Fq) (piece : Party → ModPair) (n : Protocol.NonceRec) (r : Protocol.AttemptRec etaMac)
/-- The responses (ψ_K, ψ'_K) at a challenge. -/
abbrev Setting.v (S : Setting) (c : Fin 256 → ℤ) : Piece → ModPair := responseAt S.a.2 S.piece S.n S.r c
variable (i : Signer) (S : Setting) (L : Link)
/-- Signer i holds its own piece of the key, piece C, t₀ and the public key. -/
structure HoldsKey (k : nunatak.online.KeyHeld) : Prop where
  own : IsPair k.own1.val k.own2.val (keyPieceAt S.piece S.n.roles (pieceOf i))
  common : IsPair k.common1.val k.common2.val (keyPieceAt S.piece S.n.roles 2)
  t0 : Below q k.t0.val (modq (low S.t))
  pk : IsKey k.pk S.a S.t
/-- It holds its key tags, the key that checks the other signer, and the key of the link. -/
structure HoldsBatch (b : nunatak.online.BatchHeld) : Prop where
  tags : IsTags b.key_tags.val (S.r.batch.keyTag i)
  chi : IsChi b.chi (S.r.batch.key i.rev).1
  masks : IsTags b.key_masks.val (S.r.batch.key i.rev).2
  link : bytes b.mac_key.val = L.key
/-- Entry j of each pair holds piece K. -/
structure HoldsPiece (h : nunatak.online.Held) (j : ℕ) (K : Piece) : Prop where
  xi : Below q (h.xi.val[j]!).val (xi (S.n.X K))
  dither : Below 8 (h.dither.val[j]!).val (dither (S.n.X K))
  mask : IntsAre (h.mask.val[j]!).val (maskOf (S.r.P K))
  xi2 : Below q (h.xi2.val[j]!).val (xi' S.a.2 S.n.g K (S.n.X K) (S.r.P K))
/-- It holds its own piece and piece C of the nonce and the attempt, g, its η, ŵ₁, its tags, and the one-time keys that
check the other signer. -/
structure HoldsAttempt (h : nunatak.online.Held) : Prop where
  own : HoldsPiece S h 0 (pieceOf i)
  common : HoldsPiece S h 1 2
  rounding : Below 8 h.rounding.val S.n.g
  eta : Below 16 h.eta.val (S.r.eta i)
  masked : Below 16 h.masked.val S.r.maskedW1
  tags : IsTag h.nonce_tag (S.r.tag i).1 ∧ IsTag h.commit_tag (S.r.tag i).2.1 ∧ gf h.eta_tag = (S.r.tag i).2.2
  keys : IsTag h.nonce_mask (S.r.key i.rev).1 ∧ IsTag h.commit_mask (S.r.key i.rev).2.1 ∧
    (gf h.eta_key.1, gf h.eta_key.2) = (S.r.key i.rev).2.2
/-- The state of an attempt holds the transcript log. -/
def IsAt (x : nunatak.online.Attempt) (log : Bytes) : Prop := bytes x.log.bytes.val = log ∧ HoldsAttempt i S x.held
/-- The responses of the signer's two pieces. -/
def IsOwn (o : nunatak.online.Responses) (c : Fin 256 → ℤ) : Prop :=
  IsPair (o.nonce.val[0]!).val (o.commit.val[0]!).val (S.v c (pieceOf i)) ∧
  IsPair (o.nonce.val[1]!).val (o.commit.val[1]!).val (S.v c 2)
def IsStarted (x : nunatak.online.Started) (log msg : Bytes) : Prop :=
  IsAt 0 S x.at log ∧ bytes x.mu.val = muOf S.a S.t msg
def IsAnswered (x : nunatak.online.Answered) (log : Bytes) (ch : Challenge) : Prop :=
  IsAt 1 S x.at log ∧ IsChallenge x.c ch.2.2 ∧ Below 16 x.w1.val ch.1 ∧ IsOwn 1 S x.own ch.2.2
def IsOpened (x : nunatak.online.Opened) (log msg : Bytes) (ch : Challenge) (hi : Vec 6 (Fin (2 ^ 16))) : Prop :=
  IsAt 0 S x.at log ∧ bytes x.mu.val = muOf S.a S.t msg ∧ ch = challengeAt (muOf S.a S.t msg) ch.1 ∧
  bytes x.c_tilde.val = ch.2.1 ++ List.replicate 16 0 ∧ IsChallenge x.c ch.2.2 ∧ Below 16 x.w1.val ch.1 ∧
  Fins x.high.val hi ∧ IsOwn 0 S x.own ch.2.2
/-- The attempt began under this key and batch. -/
def Matches (x : nunatak.online.Attempt) (k : nunatak.online.KeyHeld) (b : nunatak.online.BatchHeld) : Prop :=
  x.sid = b.sid ∧ x.tr = k.pk.tr

/-! ## The steps on bytes -/

/-- Step 1, at E₁. -/
def step1 (log : Bytes) : Bytes := L.seal "1" log (body1 (S.r.eta 0, (S.r.tag 0).2.2))
/-- Step 2, at E₂: the challenge and message 2. -/
def step2 (log msg x : Bytes) : Except Abort (Challenge × Bytes) :=
  if x.length ≠ 832 then .error .Malformed else if ¬ L.Sealed "1" log x then .error .Mac else
  let m := read1 x
  if m.2 ≠ etaMac.tag (S.r.key 0).2.2 m.1 then .error .Tag else
  let ch := challengeAt (muOf S.a S.t msg) (S.r.maskedW1 - m.1 - S.r.eta 1)
  .ok (ch, L.seal "2" (log ++ x) (body2 (S.r.eta 1, (S.r.tag 1).2.2, topBits (S.v ch.2.2 1).2)))
/-- Step 3, at E₁: the challenge, the top bits and message 3, or else the close. -/
def step3 (log msg x : Bytes) : Except Abort (Option (Challenge × Vec 6 (Fin (2 ^ 16))) × Bytes) :=
  if x.length ≠ 3904 then .error .Malformed else if ¬ L.Sealed "2" log x then .error .Mac else
  let m := read2 x
  if EarlyRule.specified.drops m.2.2 then .error .Malformed else
  if m.2.1 ≠ etaMac.tag (S.r.key 1).2.2 m.1 then .error .Tag else
  let ch := challengeAt (muOf S.a S.t msg) (S.r.maskedW1 - S.r.eta 0 - m.1)
  let v := S.v ch.2.2
  if EarlyRule.specified.opens S.t ch.2.2 ch.1 ((v 0).2 + (v 2).2) m.2.2 then
    .ok (some (ch, m.2.2), L.seal "3" (log ++ x) (body3 (v 0, proverTag S.r ch.2.2 0)))
  else .ok (none, L.tag "close" (log ++ x))
/-- Step 4, at E₂: the verdict and message 4. -/
def step4 (log : Bytes) (ch : Challenge) (x : Bytes) : Except Abort (Bool × Bytes) :=
  if x.length ≠ 8155 then .error .Malformed else if ¬ L.Sealed "3" log x then .error .Mac else
  match read3 x with
  | none => .error .Malformed
  | some m => if m.2 ≠ expectedTag S.r ch.2.2 0 m.1 then .error .Tag else
    let v := S.v ch.2.2
    let sum := m.1 + v 1 + v 2
    if Passes S.t ch.2.2 (ch.1, sum.2, sum.1) then .ok (true, L.seal "4" (log ++ x) (body4
      (some (lowBits7 (v 1).2, (v 1).1, proverTag S.r ch.2.2 1, dither (S.n.X 1), maskOf (S.r.P 1)))))
    else .ok (false, L.seal "4" (log ++ x) (body4 none))
/-- Step 5, at E₁: none after a reject, and else the signature. -/
def step5 (log msg : Bytes) (ch : Challenge) (hi : Vec 6 (Fin (2 ^ 16))) (x : Bytes) : Except Abort (Option Bytes) :=
  if ¬ (x.length = 7004 ∧ x.head? = some 1 ∨ x.length = 33 ∧ x.head? = some 0) then .error .Malformed else
  if ¬ L.Sealed "4" log x then .error .Mac else if x.length = 33 then .ok none else
  match read4 hi x with
  | none => .error .Malformed
  | some (lo, psi, τ, u, m) => if τ ≠ expectedTag S.r ch.2.2 1 (psi, joinBits hi lo) then .error .Tag else
    let v := S.v ch.2.2
    let sum := v 0 + (psi, joinBits hi lo) + v 2
    let d := fun K => dither (S.n.X K)
    let σ := assemble S.a.2 S.t S.n.g ch sum d S.r.P u m
    if Passes S.t ch.2.2 (ch.1, sum.2, sum.1) ∧
      (∀ j, (8 : ℤ) ∣ (sum.1 j).val + (S.n.g j).val - ditherSum (update d 1 u) j) ∧
      (Finset.univ.filter fun k => ch.2.2 k ≠ 0).card = 49 ∧
      (∀ k, useHint (σ.h k) ((S.a.2.app σ.z - scale ch.2.2 (scaleUp (high S.t))) k) = ch.1 k) ∧ Accepts S.a S.t msg σ
    then .ok (some (sigBytes σ)) else .error .Verify
/-- The test of a close or a skip, which is a MAC alone. -/
def notice (purpose : String) (log x : Bytes) : Except Abort Unit :=
  if x.length ≠ 32 then .error .Malformed else if x ≠ L.tag purpose log then .error .Mac else .ok ()
/-- The skip that E₂ sends for a message 3 that it does not test. -/
def skipOf (log x : Bytes) : Except Abort Bytes :=
  if x.length ≠ 8155 then .error .Malformed else if ¬ L.Sealed "3" log x then .error .Mac else
  .ok (L.tag "skip" (log ++ x))

/-! ## The claims -/

/-- The call gave the value, or the kind of abort, of the step. -/
def Gives {α β : Type} (r : core.result.Result α Abort) (e : Except Abort β) (rel : α → β → Prop) : Prop :=
  match r, e with
  | .Ok a, .ok b => rel a b
  | .Err x, .error y => x = y
  | _, _ => False
/-- A state that began under another key or batch is refused first. -/
def ifMatches {β : Type} (x : nunatak.online.Attempt) (k : nunatak.online.KeyHeld) (b : nunatak.online.BatchHeld)
    (e : Except Abort β) : Except Abort β := if Matches x k b then e else .error .Order
/-- The lengths of ML-DSA-65, which start and answer test. -/
def Fits (k : nunatak.online.KeyHeld) (b : nunatak.online.BatchHeld) (h : nunatak.online.Held) : Prop :=
  k.pk.set = .MlDsa65 ∧ k.own1.val.length = 1280 ∧ k.common1.val.length = 1280 ∧ k.own2.val.length = 1536 ∧
  k.common2.val.length = 1536 ∧ k.t0.val.length = 1536 ∧ b.key_tags.val.length = 256 ∧ b.key_masks.val.length = 256 ∧
  h.rounding.val.length = 1280 ∧ h.eta.val.length = 1536 ∧ h.masked.val.length = 1536 ∧ ∀ j < 2,
    (h.xi.val[j]!).val.length = 1280 ∧ (h.dither.val[j]!).val.length = 1280 ∧ (h.mask.val[j]!).val.length = 1280 ∧
    (h.xi2.val[j]!).val.length = 1536

/-- **The steps.** A formatted message has under 2^30 bytes. Incoming bytes are arbitrary. The guards on attempts and the marks
on nonces lie in src/party.rs (Statement.Party). -/
structure Steps [nunatak.Ext] (S : Setting) (L : Link) : Prop where
  unfit : ∀ k b h f x, ¬ Fits k b h → nunatak.online.start k b h f = ok (.Err .Malformed) ∧
    nunatak.online.answer k b h f x = ok (.Err .Malformed)
  order : ∀ k b x, (∀ y, ¬ Matches y.at k b → nunatak.online.open k b y x = ok (.Err .Order)) ∧
    (∀ y, ¬ Matches y.at k b → nunatak.online.test k b y x = ok (.Err .Order)) ∧
    ∀ y, ¬ Matches y.at k b → nunatak.online.finish k b y x = ok (.Err .Order)
  start : ∀ k b h (f : Slice U8), HoldsKey 0 S k → HoldsBatch 0 S L b → HoldsAttempt 0 S h → f.val.length < 2 ^ 30 →
    let log := header (bytes b.sid.val) h.attempt.val (bytes f.val)
    nunatak.online.start k b h f ⦃ r => ∃ y out, r = .Ok (y, out) ∧ bytes out.val = step1 S L log ∧
      IsStarted S y (log ++ step1 S L log) (bytes f.val) ∧ Matches y.at k b ⦄
  checkStart : ∀ key sid n (f x : Slice U8), bytes key.val = L.key → f.val.length < 2 ^ 30 →
    nunatak.online.check_start key sid n f x ⦃ r => Gives r (if x.val.length ≠ 832 then .error .Malformed else
      if ¬ L.Sealed "1" (header (bytes sid.val) n.val (bytes f.val)) (bytes x.val) then .error .Mac else .ok ()) fun _ _ => True ⦄
  answer : ∀ k b h (f x : Slice U8), HoldsKey 1 S k → HoldsBatch 1 S L b → HoldsAttempt 1 S h → f.val.length < 2 ^ 30 →
    let log := header (bytes b.sid.val) h.attempt.val (bytes f.val)
    nunatak.online.answer k b h f x ⦃ r => Gives r (step2 S L log (bytes f.val) (bytes x.val)) fun y z =>
      bytes y.2.val = z.2 ∧ IsAnswered S y.1 (log ++ bytes x.val ++ z.2) z.1 ∧ Matches y.1.at k b ⦄
  «open» : ∀ k b y (x : Slice U8) log msg, HoldsKey 0 S k → HoldsBatch 0 S L b → IsStarted S y log msg →
    log.length < 2 ^ 30 + 2 ^ 16 → nunatak.online.open k b y x ⦃ r =>
      Gives r (ifMatches y.at k b (step3 S L log msg (bytes x.val))) fun y' z => match y', z.1 with
        | .Closed out, none => bytes out.val = z.2
        | .Opened o out, some (ch, hi) =>
          bytes out.val = z.2 ∧ IsOpened S o (log ++ bytes x.val ++ z.2) msg ch hi ∧ Matches o.at k b
        | _, _ => False ⦄
  test : ∀ k b y (x : Slice U8) log ch, HoldsKey 1 S k → HoldsBatch 1 S L b → IsAnswered S y log ch →
    log.length < 2 ^ 30 + 2 ^ 16 → nunatak.online.test k b y x ⦃ r =>
      Gives r (ifMatches y.at k b (step4 S L log ch (bytes x.val))) fun y' z => y'.1 = z.1 ∧ bytes y'.2.val = z.2 ⦄
  finish : ∀ k b y (x : Slice U8) log msg ch hi, HoldsKey 0 S k → HoldsBatch 0 S L b → IsOpened S y log msg ch hi →
    log.length < 2 ^ 30 + 2 ^ 16 → nunatak.online.finish k b y x ⦃ r =>
      Gives r (ifMatches y.at k b (step5 S L log msg ch hi (bytes x.val))) fun y' z => y'.map (bytes ·.val) = z ⦄
  close : ∀ k b y (x : Slice U8), bytes b.mac_key.val = L.key → nunatak.online.close k b y x ⦃ r =>
    Gives r (ifMatches y.at k b (notice L "close" (bytes y.at.log.bytes.val) (bytes x.val))) fun _ _ => True ⦄
  skip : ∀ k b y (x : Slice U8), bytes b.mac_key.val = L.key → y.at.log.bytes.val.length < 2 ^ 30 + 2 ^ 16 →
    nunatak.online.skip k b y x ⦃ r =>
      Gives r (ifMatches y.at k b (skipOf L (bytes y.at.log.bytes.val) (bytes x.val))) fun y' z => bytes y'.val = z ⦄
  skipped : ∀ k b y (x : Slice U8), bytes b.mac_key.val = L.key → nunatak.online.skipped k b y x ⦃ r =>
    Gives r (ifMatches y.at k b (notice L "skip" (bytes y.at.log.bytes.val) (bytes x.val))) fun _ _ => True ⦄

end Refine.Nunatak
