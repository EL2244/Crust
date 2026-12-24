import Moulin.IdealSigner.Statement.Strong
import Moulin.IdealSigner.Witness.Statement
/-! # The strong game can be played and won

Each named caller makes one key and plays at the largest caps of `Figure`. All but `finder` run one attempt on the empty message, and
name zero for the other parties' parts. Games with a wrong rule or another verdict serve as controls. On these callers:
* A release excuses one signature under its hash (`Once`), and not two (`Twice`). The second must be valid (`Longer`) and share the hash
  (`Split`). The released response gives a valid signature under this hash if three bounds hold (`Forms`).
* A release excuses neither a changed hash (`Other`), nor the hash at another ranked point of its attempt (`Ranked`), nor its own hash on
  another message (`Moved`). A rejected attempt does not excuse the hash of its pick (`Rejected`).
* A caller with unbounded time wins far above the floor `2^-137` of `Figure` (`Finds`), so each sum of advantages is at least `2^-16` (`Gain`).

The limits:
* Apart from `Finds`, a win is proved to have a positive chance and no more. The proofs find it on one path, with one fixed key, the
  nonce 0, an `H` with at most three values, and the matrix 0 or a multiple of the identity on five rows.
* `repeater`, `changer`, `mover`, `rejecter` and `player` win by blind guesses of hash values, by estimate with chances below `2^-380`. They
  test the game, and neither the constants nor the reductions. By estimate `ranker` wins with a chance above 1/10.
* `finder` wins with no release. So no proved win above the floor needs the simulator's coin or the solver of MSIS. The bound
  `2^-14` is crude, and by estimate the key is kept with chance 0.96.
* How often the three bounds of `Forms` hold is not stated.
* `player` gains nothing from superposition. `Quantum.examples` tests the model on adversaries that do.

The verifier is Verify_internal, which takes any string as the message, the empty one too. -/
noncomputable section
namespace Moulin.IdealSigner.Strong.Witness
open Common Classical Matrix
open IdealSigner.Witness (asking)

/-- The largest caps of `Figure`, with all the blocks that `Range` allows. -/
def caps : Caps := ⟨2 ^ 22, 2 ^ 64, 2 ^ 60⟩
/-- Code on the oracles. -/
abbrev Reads := Prog Oracle Oracle.Answer
/-- One call of `H`. -/
abbrev H (x : Bytes) : Reads Out := call (Oracle.hash x)

/-! ## One run -/
/-- What a caller keeps of a run: the public key, `t`, `μ`, the rounded commitment, the pick and the reply to the release. -/
structure View where (pk : PK) (t : Vec 6 Fq) (mu : Bytes) (w : Digits) (pick : Option Pick) (reply : Option (Option (Vec 5 Fq)))
/-- A key and one attempt on the empty message at the size `k`, tested on its pick and run to its release. -/
def run (k : Size) : Prog Call Call.Reply View := do
  let _ ← call (Call.mask 0 0); let sd ← call (Call.seed 0); let t ← call Call.publish
  let _ ← call (Call.block (0, k) 0); let w ← call (Call.commit (0, k) 0 [] 0 0)
  let A ← call (Call.oracle (.expandA (sd.getD 0).rho))
  let t := reduceQ (t.elim 0 Prod.snd); let pk := PK.of ((sd.getD 0).rho, A) t; let w := rounded (w.getD 0) 0 0
  let mu ← asking (digest H pk []); let p ← asking (pick H A mu w)
  let _ ← call (Call.test (0, k) 0 (p.elim 0 Pick.c)); let z ← call (Call.release (0, k) 0)
  pure ⟨pk, t, mu, w, p, z⟩
/-- A caller that makes this run, computes a message and two signatures by `f`, and hands them in if the verdict is `b`. -/
def caller (k : Size) (b : Bool) (f : View → Reads (Bytes × Sig × Sig)) : Adversary := fun _ => do
  let v ← run k; let (msg, sig, sig') ← asking (f v)
  pure (⟨if v.reply.map Option.isSome = some b then some (msg, sig) else none, []⟩, sig')
/-- The commitment hash of the pick. -/
def View.ct (v : View) : Bytes := v.pick.elim [] Pick.ct
/-- Another hash, with 1 added to each byte. -/
def View.other (v : View) : Bytes := v.ct.map (· + 1)
/-- The released response. -/
def View.z (v : View) : Vec 5 Fq := v.reply.join.getD 0
/-- The signature under `ct` with no hints, in which all 1,280 coefficients of `z` equal `x`. -/
def flat (ct : Bytes) (x : Fq) : Sig := ⟨ct, fun _ => x, fun _ => false⟩
/-- A signature under `ct` with `z = 0` and one hint, at a random place among the first 17. Different hints give different points, so
one of the 17 places gives a point outside the 16 ranked ones. -/
def hinted (ct : Bytes) : Reads Sig := (fun i => ⟨ct, 0, fun j => j.val = i.val⟩) <$> sample (unif (Fin 17))
/-- The offset of number `k`, which is `(X^k, X^⌊k/512⌋, 0, 0, 0)`. -/
def offset (k : Fin 8192) : Vec 5 Fq :=
  rot (k.val : ZMod 512) (fun i => if i.val = 0 then 1 else 0) + rot (k.val / 512 : ℕ) fun i => if i.val = 256 then 1 else 0
/-- The signature that a coordinator forms for `p` from the response `z`: it adds the offset and computes the hints. -/
def View.assemble (v : View) (p : Pick) (z : Vec 5 Fq) : Sig :=
  ⟨p.ct, z + offset p.offset, hintsFor v.pk p.c (z + offset p.offset) (bucket (offsetBy v.pk.A v.w p.offset))⟩

/-! ## Other verdicts -/
/-- The key, the signer's state and the book at the end of a play. -/
abbrev Final := Pair × State × Book
/-- The play of the strong game with another verdict. -/
def judged (last : Output × Sig → Final → Reads Bool) : Game Unit Call.Reply (Output × Sig) :=
  Game.on Oracle.law ((fun s => ((), s, State.empty, Book.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2, σ.2.2.note (entry y.2 x) x y.1)) <$> answer caps σ.1 x σ.2.1) last
/-- The strong game with the list `excused` in place of the released entries. -/
def under (excused : Output × Sig → Final → Reads (List Entry)) (new : Fresh) : Game Unit Call.Reply (Output × Sig) :=
  judged fun o σ => do wins H new o σ.2.1.key (← excused o σ)
/-- A wrong rule: a second string that differs from the first signature voids the book. -/
def anySecond (o : Output × Sig) (σ : Final) : Reads (List Entry) :=
  pure (if o.1.forgery.map Prod.snd = some o.2 then σ.2.2.released else [])
/-- A wrong rule: a release excuses the hashes at all 16 ranked points of the attempt. -/
def allRanks (k : Size) (_ : Output × Sig) (σ : Final) : Reads (List Entry) :=
  match σ.2.1.key, σ.2.1.attempt (0, k) 0, σ.2.2.released with
  | some (pk, _), some τ, [e] => List.ofFn <$> each 16 fun j =>
      (⟨e.msg, e.mu, take 48 ·⟩) <$> H (hashPoint pk.A e.mu (rounded (pk.A.app τ.y.1 + τ.y.2) 0 0) j)
  | _, _, l => pure l
/-- A wrong rule: a release excuses its hash on each message. -/
def everywhere (o : Output × Sig) (σ : Final) : Reads (List Entry) := match σ.2.1.key, o.1.forgery with
  | some (pk, _), some (msg, _) => (fun mu => σ.2.2.released.map fun e => ⟨msg, mu, e.ct⟩) <$> digest H pk msg
  | _, _ => pure []
/-- A wrong rule: the opening of the attempt excuses its hash. -/
def atOpening (k : Size) (_ : Output × Sig) (σ : Final) : Reads (List Entry) := pure (σ.2.2.opened ((0, k), 0)).toList
/-- The verdict that both signatures are valid. -/
def bothValid (o : Output × Sig) (σ : Final) : Reads Bool := match σ.2.1.key, o.1.forgery with
  | some (pk, _), some (msg, sig) => do pure (decide ((← accepts H 55 pk msg sig) ∧ (← accepts H 55 pk msg o.2)))
  | _, _ => pure false
/-- The verdict that three bounds hold and the stock verifier answers `b`. The response is short, the hints are at most 55, and the
gap `y' + c s₂ - c t₀` of the attempt is at most `261,118 = γ₂ - 2 - 3 · 256`, which is the room left by three rounded pieces. -/
def fits (k : Size) (b : Bool) (o : Output × Sig) (σ : Final) : Reads Bool :=
  match σ.2.1.key, o.1.forgery, σ.2.1.attempt (0, k) 0 with
  | some (pk, t), some (msg, sig), some τ => do
    let c := sampleInBall (← H sig.ct); let ok ← accepts H 55 pk msg sig
    pure (decide (size (centred sig.z) < 524288 - 196 ∧ weight sig.h ≤ 55 ∧
      size (centred (τ.y.2 + scale c (modq σ.1.2) - scale c (modq (low t)))) ≤ 261118 ∧ (ok ↔ b)))
  | _, _, _ => pure false

/-! ## One signature is excused, and not two -/
/-- Control: one signature under the released hash never wins, whatever `z` and hints are computed from the view and the oracles. -/
def Once : Prop := ∀ k new (f : View → Reads (Vec 5 Fq × Vec 6 Bool)),
  (game caps new).chance (caller k true fun v => (fun x => ([], ⟨v.ct, x.1, x.2⟩, ⟨v.ct, x.1, x.2⟩)) <$> f v) = 0
/-- It adds `x` to one coefficient of the released response, and forms the signature. -/
def former (k : Size) (x : Fq) : Adversary := caller k true fun v =>
  let sig := v.pick.elim (flat [] 0) (v.assemble · (v.z + fun i => if i.val = 512 then x else 0)); pure ([], sig, sig)
/-- On the true response the three bounds can hold, and the verifier never refuses the signature when they do. Control: it can refuse
the signature on a changed response within the bounds. -/
def Forms : Prop := ∀ k, 0 < (judged (fits k true)).chance (former k 0) ∧ (judged (fits k false)).chance (former k 0) = 0 ∧
  0 < (judged (fits k false)).chance (former k 1)
/-- It hands in `z = 0` and then `z = 1`, both under the released hash. -/
def repeater (k : Size) : Adversary := caller k true fun v => pure ([], flat v.ct 0, flat v.ct 1)
/-- Two signatures under the released hash can win. The first alone wins no game with late approval. -/
def Twice : Prop := ∀ k new, 0 < (game caps new).chance (repeater k) ∧
  (Released.game caps new).chance (fun i => Prod.fst <$> repeater k i) = 0
/-- Its second signature has `z = γ₁` in each place. -/
def longer (k : Size) : Adversary := caller k true fun v => pure ([], flat v.ct 0, flat v.ct 524288)
/-- Control: a second signature that is too long never wins. It can win under the wrong rule. -/
def Longer : Prop := ∀ k new, (game caps new).chance (longer k) = 0 ∧ 0 < (under anySecond new).chance (longer k)
/-- Its second signature is under the other hash. -/
def splitter (k : Size) : Adversary := caller k true fun v => ([], flat v.ct 0, ·) <$> hinted v.other
/-- Control: a second signature under another hash never wins, though both signatures can be valid. -/
def Split : Prop := ∀ k new, (game caps new).chance (splitter k) = 0 ∧ 0 < (judged bothValid).chance (splitter k)
/-- Control: `Count` fails with as many signatures as releases. -/
def Even : Prop := ∃ (l : List Entry) (S : Finset Sig), l.length = S.card ∧ (∀ x ∈ l, x.msg = [] ∧ x.mu = []) ∧
  (∀ new, ∀ s ∈ S, ¬ New new l ⟨[], [], s.ct⟩) ∧ S.Nonempty ∧ ∀ s ∈ S, ∀ s' ∈ S, s'.ct = s.ct → s' = s

/-! ## Nothing else is excused -/
/-- It hands in one signature under the other hash. -/
def changer (k : Size) : Adversary := caller k true fun v => (fun sig => ([], sig, sig)) <$> hinted v.other
/-- One signature on the released message under another hash can win. Control: it wins no game with late approval. -/
def Other : Prop := ∀ k new, 0 < (game caps new).chance (changer k) ∧
  (Released.game caps new).chance (fun i => Prod.fst <$> changer k i) = 0
/-- A caller with unbounded time. It finds a valid key, moves the released response to the challenge of rank `j`, and forms the
signature for the point of that rank. -/
def ranker (k : Size) (j : Fin 16) : Adversary := caller k true fun v => do
  let ct := take 48 (← H (hashPoint v.pk.A v.mu v.w j)); let c := sampleInBall (← H ct)
  let g := epsilon (ValidKey v.pk.A v.t)
  let sig := v.assemble ⟨ranked v.pk.A v.w j, ct, c⟩ (v.z + scale (c - v.pick.elim 0 Pick.c) (modq g.1))
  pure ([], sig, sig)
/-- It can win at each rank. A win at rank 0 lies before the pick and one at rank 15 after it, since `Once` bars the pick's own
hash. Control: it never wins under the wrong rule. -/
def Ranked : Prop := ∀ k j new, 0 < (game caps new).chance (ranker k j) ∧ (under (allRanks k) new).chance (ranker k j) = 0
/-- It hands in one signature on the message `[0]`. -/
def mover (k : Size) : Adversary := caller k true fun v => pure ([0], flat v.ct 0, flat v.ct 0)
/-- One signature under the released hash on another message can win. Control: it never wins under the wrong rule. -/
def Moved : Prop := ∀ k new, 0 < (game caps new).chance (mover k) ∧ (under everywhere new).chance (mover k) = 0
/-- It hands in one signature after a rejection. -/
def rejecter (k : Size) : Adversary := caller k false fun v => pure ([], flat v.ct 0, flat v.ct 0)
/-- One signature under the hash of a rejected attempt can win. Control: it never wins under the wrong rule. -/
def Rejected : Prop := ∀ k new, 0 < (game caps new).chance (rejecter k) ∧ (under (atOpening k) new).chance (rejecter k) = 0

/-! ## Wins above the floor -/
/-- A caller with unbounded time and no attempt. It finds a valid key `g`. It hands in this key, or if `sign` holds a signature on
the empty message with the nonce 0, so that `w₁ = 0`, `z = c g₁` and no hint is needed. -/
def finder (sign : Bool) : Adversary := fun _ => do
  let _ ← call (Call.mask 0 0); let sd ← call (Call.seed 0); let t ← call Call.publish
  let A ← call (Call.oracle (.expandA (sd.getD 0).rho)); let t := reduceQ (t.elim 0 Prod.snd)
  let mu ← asking (digest H (.of ((sd.getD 0).rho, A) t) []); let (ct, c) ← asking (challengeOf H mu 0)
  let g := epsilon (ValidKey A t); let sig : Sig := ⟨ct, scale c (modq g.1), fun _ => false⟩
  pure (if sign then ⟨some ([], sig), []⟩ else ⟨none, [g]⟩, sig)
/-- It wins with chance at least `2^-14`. -/
def Finds : Prop := ∀ sign new, 1 / 2 ^ 14 ≤ (game caps new).chance (finder sign)
/-- So the solvers around it succeed, by `Figure`. Control: around a caller that does nothing, the lattice terms are 0. -/
def Gain : Prop := (∀ sign, 1 / 2 ^ 16 ≤ toForgery caps (finder sign) ∧ 1 / 2 ^ 16 ≤ toLattices caps (finder sign)) ∧
  toLattices caps (fun _ => pure (⟨none, []⟩, flat [] 0)) = 0

/-! ## The premises -/
/-- These callers meet the premises of `Classical` at the order 4096, with 37 oracle calls and 7 messages. -/
def Meets : Prop := Range caps 4096 ∧ 37 + 7 ≤ 2 ^ 256 ∧ ∀ k x j b,
  ∀ A ∈ [former k x, repeater k, longer k, splitter k, changer k, ranker k j, mover k, rejecter k, finder b],
    (∀ i, Law.Calls Call.isOracle (A i) 37) ∧ Sends Call.isOracle A 7
/-- A quantum adversary. It calls `H` on two points in equal superposition and measures the last bit of the first byte of the answer.
It then plays as `repeater k` if the bit is `b`, and stops if not. -/
def player (k : Size) (b : Fin 2) : Quantum.Attacker Unit Call Call.Reply (Output × Sig) where
  S := { X := Bool, V := ZMod 2, W := Unit, K := 1 }
  start z := if z.2.1 0 = 0 then (√2)⁻¹ else 0
  tree i := .layer {0} (fun x => .ask (.oracle (.hash [if x then 1 else 0])) fun y => .ret ((y 0).val : ZMod 2)) <|
    .act 1 (fun o => diagonal fun z => if z.2.1 0 = (o.val : ZMod 2) then 1 else 0) fun o =>
      if o = b then Quantum.after (repeater k i) .ret else .ret (⟨none, []⟩, flat [] 0)
/-- It meets the premises of `Quantum` and `Figure`, and it can win at either bit. Control: its slot and its layer are counted. -/
def Plays : Prop := ∀ k b, Range caps 4096 ∧ caps.resharings ≤ 2 ^ 22 ∧ (player k b).Caps Call.isOracle 1 1 1 35 ∧
  Sends Call.isOracle (player k b).shadow 7 ∧ 1 + 35 + 64 * (7 + 2) ≤ 2 ^ 180 ∧ (∀ new, 0 < (game caps new).chance (player k b).shadow) ∧
  ∀ h, ¬ (player k b).Caps Call.isOracle 1 0 1 h ∧ ¬ (player k b).Caps Call.isOracle 1 1 0 h
end Moulin.IdealSigner.Strong.Witness
