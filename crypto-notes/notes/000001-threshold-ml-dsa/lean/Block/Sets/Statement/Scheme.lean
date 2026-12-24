import Block.Statement.Scheme
import Block.Signer.Statement
/-! # Blocks on several parameter sets under one key, with the centred pick

This is the scheme of `Block.Statement.Scheme` on lines in 18 directions, for each key set of `Block/Signer`. Names, messages, places, key generation and
resharing are those of that file, whose lists of what is ideal, what is more or less than the protocol gives and what is left out hold here but for
the one parameter set and the centred row. This file has the steps that read the set or the pick.

The name of a session spells the parameter set and the file of its block, so the adversary chooses both by its choice of the name. In `proofs/block-sessions.md`
the name is a hash of the task, which holds the signers and the hash of the file. So the form of the game gives all honest parties of a session one set and
one file, fixed before the coin and before `W` opens (Lemma J2 (e) there), and no term pays for a collision of these hashes. The set is
not tied to the number of signers, where the proof there takes the first set up to 40 signers. The number of an honest coordinator's run spells set and
file in the same way. Each set has a cap on its coins. -/
noncomputable section
namespace Block.Sets
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (noise lines18)
open BlockSigner (KeySet Rule Params moved)
attribute [local instance] lines18

/-- One of the 238 attempts of a block. -/
abbrev Slot : Type := MoulinTracked.Signer.Slot
/-- The key set, the rule of centring and the cap on the coins of each set. -/
class Rules where (D : KeySet) (R : Rule) (coins : Params → ℕ)
/-- A name is `2 x + b`, where `x` pairs a number with the bytes of the file under a leading digit. -/
def fileOf (sid : ℕ) : Bytes := (Nat.digits 256 (sid / 2).unpair.2).dropLast.map (Fin.ofNat 256)
variable [U : Rules]
/-- The bit `b` picks the set at key set 4. -/
def setOf (sid : ℕ) : Params := match U.D with | .four => if sid % 2 = 0 then .first else .second | .five => .second | .six => .third
/-- The row of the session `sid`. -/
def row (sid : ℕ) : Moulin.Row := (setOf sid).row
/-- The lift of a share of a nonce with the dither `d`. -/
def lift (sid : ℕ) (x : Vec 5 Fp × Vec 6 Fp) (d : Pair) : Vec 5 Fq × Vec 6 Fq :=
  (liftVec (setOf sid).lift₁ x.1 d.1, liftVec (setOf sid).lift₂ x.2 d.2)
/-- The pick in the session. -/
def pick {M : Type → Type 1} [Monad M] (sid : ℕ) (hash : Bytes → M Out) (A : Mat) (mu : Bytes) (w : Digits) : M (Option Pick) :=
  BlockSigner.pick U.D (moved U.D U.R (fileOf sid) A w) hash mu
/-- The list `l` holds fewer coins of the session's set than the cap of this set. -/
def Allowed (l : List (ℕ × lines18.Pub)) (sid : ℕ) : Prop := l.countP (fun x => setOf x.1 = setOf sid) < U.coins (setOf sid)

/-! ## Preprocessing -/
def dithers (sid : ℕ) : PMF (Slot → Pair) := each 238 fun _ => dither (row sid).d₁ (row sid).d₂
/-- The block on the coin `k`. -/
def batchLaw (sid : ℕ) (k : lines18.Pub) : PMF Batch := do
  let (β, u) ← unif (lines18.Sec × (Slot → Coin × Fp)); let d ← dithers sid
  let (M, Δ, n) ← unif (Auth × (Fin 982 → F) × (Slot → (Fin 768 → Fp) × Keys AttemptRow))
  pure ⟨M, Δ, fun a => ⟨lines18.source.nonce k β a, noise (u a).1, (u a).2, d a, (n a).1, (n a).2⟩⟩
def totals (sid : ℕ) (s : Pair) : Task → PMF Totals
  | .keygen _ => (fun x => ⟨x.total s, 0, x.wide, 0⟩) <$> Keying.law (authOf s <$> unif F)
  | .reshare .. => (fun x => ⟨x.total s, 0, x.wide, 0⟩) <$> Keying.law (unif Auth)
  | .batch _ _ _ k => (fun x => ⟨0, x.total (row sid), 0, fun a => (x.tries a).e⟩) <$> batchLaw sid k
def extraLaw (sid : ℕ) : PMF Extra := do pure (← unif _, ← each 129 fun _ => dithers sid)
def pubDigits (sid : ℕ) (A : Mat) (x : Vec 5 Fp × Vec 6 Fp) : Digits := phase (A.app (lift sid x 0).1 + (lift sid x 0).2)
/-- A coin may be drawn for a joined session that has none, within the caps. -/
def Tosses (b : Prep) (sid : ℕ) : Prop := sid ∈ b.joined ∧ b.coins.lookup sid = none ∧ Allowed b.coins sid
/-- The answers of the resource, which differ in the test on a coin alone. -/
def prepare {O σ : Type} {R : O → Type} (Q : Caps) (bad : ℕ → Prop) (draw : ℕ → Task → Named → σ → Prog O R ((ℕ → Fetched) × σ))
    (toss : ℕ → Prog O R lines18.Pub) : Option ℕ → (x : Ask) → Prep × σ → Prog O R (x.Ans × Prep × σ)
  | _, .name sid t N, (b, s) => pure ((), b.name Q bad sid t N, s)
  | some i, .fetch sid t new, (b, s) => (b.may bad i sid t new).elim (pure (none, b, s)) fun N => do
      let (f, s) ← (b.drawn sid).elim (draw sid t N s) fun f => pure (f, s)
      pure (some (f i), b.give i sid new f, s)
  | none, .fetch .., z => pure (none, z)
  | c, .join sid, (b, s) => pure ((), if ∃ i ∈ c, ¬ bad i then b.join sid else b, s)
  | _, .coin sid, (b, s) => if Tosses b sid then (fun k => (some k, b.toss sid k, s)) <$> toss sid else pure (b.coins.lookup sid, b, s)

/-! ## A party -/
def lifted (sid : ℕ) (me : Fetched) (first : Bool) (a : Slot) : Vec 5 Fq × Vec 6 Fq := lift sid (me.nonce first a) (me.dithers a)
def attempt (sid : ℕ) (me : Fetched) (first : Bool) (A : Mat) (a : Slot) : Attempt :=
  ⟨(me.batch.2.2 a).1, (me.batch.2.2 a).2.1, (me.batch.2.2 a).2.2, (lifted sid me first a).1, pubDigits sid A (me.pub a)⟩
/-- Round 2: the pick on the returned `W'`, and then the share of `v`. -/
def openV {M : Type → Type 1} [Monad M] (sid : ℕ) (x : Attempt) (first : Bool) (hash : Bytes → M Out) (d : KeyVec) (A : Mat) (mu : Bytes)
    (W' : Fin 768 → Fp) : M (Option (Pick × Fp)) := do
  pure ((← pick sid hash A mu (unpack W' + x.pub)).map fun p =>
    (p, ∑ k, vCoef (row sid) p.c d k * x.test k + if first then vConst (row sid) p.c d else 0))
/-- Assemble, with the offset of the pick: the three parts of the centred offset at key set 4, and the plain offset else. -/
def assemble {M : Type → Type 1} [Monad M] (sid : ℕ) (hash : Bytes → M Out) (pk : PK) (msg : Bytes) (p : Pick) (w : Digits) (ypub : Vec 5 Fq)
    (Z : Vec 5 Fp) : M (Option Sig) := do
  let o := if U.D = .four then ∑ j, U.R.parts (fileOf sid) pk.A w p.offset j else offsetVec p.offset
  let z := reduce Z + ypub + o
  let σ : Sig := ⟨p.ct, z, hintsFor pk p.c z (bucket (moved U.D U.R (fileOf sid) pk.A w p.offset))⟩
  pure (if ← accepts hash 55 pk msg σ then some σ else none)
variable (i n : ℕ) (m : Machine)
/-- A party of a batch. Its first message reads the lifts of the set. -/
def batch (sid : ℕ) (t : Task) (old : ℕ) (h : Holding τ) (L : List In) : Machine.Result :=
  let me := m.got sid false; let at' (L : List In) := Place.at ⟨sid, t, none, L⟩; let next := m.set n (Run.batch sid t old h L)
  match L with
  | [] => do
    let A ← ora (.expandA h.key.1)
    act (.send (at' L) (me.batch.first (t.weight Fp i • m.sh old) fun a => packed A (lifted sid me (t.first i) a))); next.quiet
  | [.loaded D _] => do act (.commit (at' L) (me.batch.check D)); next.quiet
  | [.committed, x] => m.given (act (.release (at' [x]))) next.quiet
  | [.go, _, .loaded D dw] => m.given (act (.passes (at' [.loaded D dw])))
      (Machine.quiet { m.set n none with loaded := update m.loaded sid (some ⟨t, n, old, h, D, dw⟩) })
  | _ => m.quiet
/-- The four rounds of an attempt. The party notes its release at round 1. -/
def online (sid : ℕ) (a : Slot) (msg : Bytes) (c : Option Pick) (L : List In) : Machine.Result := (m.loaded sid).elim m.quiet fun b => do
  let A ← ora (.expandA b.hold.key.1)
  let first := b.task.first i; let x := attempt sid (m.got sid false) first A a
  let send (y : Val) := act (.send (Place.at ⟨sid, b.task, (a, msg), L ++ [.loaded b.D b.dw]⟩) y)
  let next (c : Option Pick) := (m.set n (Run.online sid a msg c L)).quiet
  match L, c with
  | [], _ =>
    act (.follow b.run); send (Field.W.of (x.openW first (b.dw a)))
    pure ((none, [.release []]), m.set n (Run.online sid a msg none L))
  | [.W W'], _ =>
    let mu ← digest (ora <| .hash ·) ⟨b.hold.key.1, A, b.hold.key.2⟩ msg
    match ← openV sid x first (ora <| .hash ·) b.D.1 A mu W' with
    | some (p, v) => send (Field.v.of v); next p
    | none => (m.set n none).quiet
  | [.v v', .W W'], some p => send (Field.masked.of (x.openCheck (row sid) b.D.1 p.c (b.dw a) W' v')); next p
  | [.sum σ', .v _, .W _], some p =>
    send (Field.z.of (x.respond p.c (b.task.weight Fq i • m.sq b.old + (m.got sid false).pads.2) σ'))
    (m.set n none).quiet
  | _, _ => m.quiet
/-- An honest coordinator's last step, on public values. -/
def gather (key : Key) (msg : Bytes) (pub : Vec 5 Fp × Vec 6 Fp) (W' : Fin 768 → Fp) (Z : Vec 5 Fp) : Machine.Result := do
  let A ← ora (.expandA key.1); let pk : PK := ⟨key.1, A, key.2⟩; let w := unpack W' + pubDigits n A pub
  let some p ← pick n (ora <| .hash ·) A (← digest (ora <| .hash ·) pk msg) w | m.quiet
  let σ ← assemble n (ora <| .hash ·) pk msg p w (lift n pub 0).1 Z
  pure ((none, σ.toList.map .signature), m.set n none)
def start : Command τ → Machine.Result
  | .keygen c (.keygen sid) => do
    let some m ← m.fetch sid (.keygen c) false | m.quiet
    m.keying i n sid (.keygen c) []
  | .reshare h c (.reshare sid old S true) => (m.set n (Run.joining sid (.reshare old h S c) ⟨h.key, c⟩ false)).quiet
  | .reshare h c (.reshare sid old S false) =>
    if ∃ x ∈ m.stored old, x.hold = h then do
      let some m ← m.fetch sid (.reshare old h S c) false | m.quiet
      m.keying i n sid (.reshare old h S c) []
    else m.quiet
  | .other (.coin sid old) => if (m.stored old).isSome then do Machine.enter sid; pure ((none, [.token ()]), m) else m.quiet
  | .other (.batch sid old S k) => (m.stored old).elim m.quiet fun x => do
    let some m ← m.fetch sid (.batch old x.hold S k) false | m.quiet
    batch i n m sid (.batch old x.hold S k) old x.hold []
  | .sign ⟨h, S, msg, .attempt sid a⟩ =>
    if (∃ b ∈ m.loaded sid, b.hold = h ∧ b.task.S = S) ∧ (sid, a) ∉ m.spent then
      online i n { m with spent := insert (sid, a) m.spent } sid a msg none []
    else m.quiet
  | .coordinate r => (m.set n (Run.gathering r.share.key r.msg)).quiet
  | _ => m.quiet
def step : Command τ ⊕ In → Machine.Result
  | .inl c => start i n m c
  | .inr x => match m.runs n, x with
    | some (.keying sid t L), x => m.keying i n sid t (x :: L)
    | some (.joining sid t h listed), .view L => m.join n sid t h listed L
    | some (.batch sid t old h L), x => batch i n m sid t old h (x :: L)
    | some (.online sid a msg c L), x => online i n m sid a msg c (x :: L)
    | some (.gathering key msg), .last pub W' Z => gather n m key msg pub W' Z
    | _, _ => m.quiet

/-! ## The scheme -/
@[reducible] def protocol (Q : Caps) : Protocol τ Oracle Oracle.Answer rounds :=
  { Block.protocol Q with
    step i n x _ m := step i n m x
    ideal bad := prepare Q bad (fun sid t N s => do pure (deliver bad t N (← sample (totals sid s t)) (← sample (extraLaw sid)), s))
      fun _ => sample (unif lines18.Pub) }
abbrev scheme (Q : Caps) : Scheme τ Oracle Oracle.Answer := (protocol Q).onBoard
def model (Q : Caps) : Model (scheme Q) := capped _ Q
end Block.Sets
