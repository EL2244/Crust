import Rime.Witness.HonestStatement
import Rime.Model.FlagsGame
import Fips204.Statement.Model
/-! # Rime: honest signing is correct

This file runs the forgery game's own steps for honest signers through one session in the masked form, with a
coordinator that reads the group's public values and the signers' messages alone. The claims hold at each allowed row,
for all primitives, on each table of the typed oracles, for each signer set, context and message, for all fresh bytes
of the signers, and in both suites. Any two functions in place of SHAKE256 and SHAKE128 give such a table (Carried).

A session ends, or it stops because the draw of a nonce fails or no attempt has a pick (Stops). One that ends leaves
handles for the next session (Next). The responses sum to a response of ML-DSA-65 under the group's key (Identity). Steer's
offset and high bits fit the signers' commitments (Steers). Each signature from Combine verifies (Valid, and Standard
for FIPS 204 on bytes). Combine returns one exactly under a condition in numbers on the nonces and the key (Exactly,
Signs). Accept bits first changes no response (Responds, Same). Met shows at each row a key generation and a session
that sign under a matrix, a key, nonces, masks and pads that are not 0. Changed and Mute hold the controls.

*The premise.* The parties agree on the key (Input): they hold one group whose matrix comes from its seed, the pieces
behind its images, and equal pair keys. For all primitives, a key generation that ends leaves this agreement, if the KEM
opens the run's own ciphertexts (Agrees). Keys says why key generation stops, also for all primitives: a signature of
the run is not returned or does not verify, a KEM key of the run is not valid, the KEM does not open a ciphertext of the
run, the draw of a piece fails, or a share fails the key check. No claim bounds the chance of these stops. A run in
which the KEM does not open a ciphertext has no claim beyond that stop. ML-KEM can fail, so for it only a reading of the step
on the KEM shows that it tests the run's ciphertexts alone.

*What ties a signature to the signers.* Combine tests what Verify tests, so the verifier's part of Valid and Standard
holds for each vector z. Identity ties z to the nonces and the key, and Exactly and Signs read the value that it gives.
A change δ ≠ 0 of a response breaks the equation of Identity on z, and the one on A z unless A δ = 0. No control shows
what fails with unequal pair keys, or after a ciphertext that does not open.

*Not claimed.* No claim bounds how often key generation or a session stops, how often all signers flag an attempt, or
how often an attempt fits. The benchmarks measure these rates, apart from that of a failed draw, which the specification
bounds. The bounds of Steers hold at each of the 4,096 offsets, so no claim checks Steer's two scores or a row's hid, V
and lnMZ, and none gives a condition on the noise alone under which an attempt fits. Key generation here does not run
check (V1) on the description, the test of (V10) on distinct keys or Recover's search for the party's own key, and no step
aborts on a short stream of ExpandA or SampleInBall, where the specification lets a party go on. Sessions that run side by side at one signer, the options of bound sessions and wanted
attempts, the open form and estimates of the share have no claim here. Same compares the suites on one table, one
key and one K, while in the specification a key serves one suite. The coordinator of the specification also runs Verify before it outputs a signature. Here it does not, and by Valid this
test would drop nothing. The byte encodings of messages lie outside the model, apart from the key and the signature. -/
noncomputable section
namespace Rime.Correctness
open Classical Finset Function Common Shared.Games Rime.Model
open Rime.Witness.Honest (Kind must known role drawn ceremony Made Agreed)
open Fips204 (Xof ml65 sigEncode toMat integerToBytes)
variable {ρ : Row} {W : World ρ.n}

/-! ## The coordinator -/

/-- The hash of FIPS 204, as the oracles answer it. -/
def hash (y : Bytes) : X (signer ρ W) Out := call (Ora.f y)
/-- A pick as Steer of the specification returns it. The model's pick holds the challenge input μ ‖ w1Encode(w₁), c~ and
c, and the offset u and the high bits w₁ stand beside them here. -/
structure Steered extends Pick where (u : Vec 5 Fq) (w1 : Vec 6 (ZMod 16))
/-- The pick x with the offset of Steer's first part C and the candidate w₁ that x hashes after μ. -/
def complete (C : Cells) (mu : Bytes) (x : Pick) : Option Steered :=
  ((List.finRange 8).find? fun j => x.point = mu ++ w1Encode (C.w1 j)).map fun j => ⟨x, shiftOf C.shift, C.w1 j⟩
/-- The opened sums and the picks as the coordinator computes them, from the group's public values, the formatted message
m, the padded sum and the signers' openings sd. -/
def steered (g : Group (setting ρ W)) (S : SignerSet (setting ρ W)) (m : Bytes) (sum : Masked.Wraps ρ) (sd : Fin ρ.n → Seed) :
    X (signer ρ W) (Fin ρ.K → Vec 6 Fq × Option Steered) := do
  let mu ← digest hash g.pk m
  let o : Fin ρ.n → Dig × Masked.Wraps ρ ← each ρ.n fun j => call (Ora.s (T := signer ρ W) (.commit g.gid j (sd j)))
  each ρ.K fun k => let w := openSum ρ.t (sum k - ∑ j ∈ S.1, (o j).2 k)
    (fun x => (w, x.bind (complete (cells g.A ρ.hidden w) mu))) <$> steer hash g.A g.key ρ.hidden mu w
/-- The first four attempts that have the property. -/
def firstFour {K : ℕ} (all : Fin K → Prop) (k : Fin K) : Bool := decide (all k ∧ #{j | j < k ∧ all j} < 4)
/-- A flat vector as a vector of polynomials. -/
def polys {n : ℕ} {α : Type} (v : Vec n α) : Vector (Vector α 256) n := .ofFn fun l => .ofFn fun i => v (finProdFinEquiv (l, i))
/-- The bytes of a signature, by sigEncode of FIPS 204. -/
def bytes (s : Sig) : Bytes := sigEncode ml65 s.ct (polys (centred s.z)) (polys s.h)

/-! ## Key generation -/

/-- The value run of a party's state. -/
def runOf : Rime.Run (setting ρ W) → Dig | .one r .. | .two r .. | .three r .. | .four r .. => r
/-- The step q if the run is watched, and no step otherwise. -/
def only {α : Type} [Inhabited α] (watch : Bool) (q : Y (signer ρ W) α) : Y (signer ρ W) α := bif watch then q else pure default
/-- Each party's signature in the context c, on its digest and with its bytes in m, is returned and verifies under the key
that the description lists for it. -/
def verifies (p : Description (setting ρ W)) (seed : Fin ρ.n → Key) (c : String) (m : Fin ρ.n → Dig × Key) : Y (signer ρ W) Unit :=
  all (parties (setting ρ W)) fun i => do
    test (W.identity.verify (p.keys i) (context c) (m i).1.bytes (← Model.identitySign (seed i) c (m i).1 (m i).2))
/-- The digest that party i signs in round 2, and its bytes for signing. -/
def entered (i : Party (setting ρ W)) (a : Rime.Run (setting ρ W)) (vw₁ : Dig) : Y (signer ρ W) (Dig × Key) := do
  let m : SecondEntry (setting ρ W) := ⟨(W.kem.gen (← H (.draw (runOf a) vw₁ .kem))).1, ← H (.dealDraw (role a) .coin)⟩
  pure (← H (.round vw₁ 2 (number i) (← H (.entry (.two m)))), ← H (.draw (runOf a) vw₁ .sig))
/-- The digest that party i certifies, and its bytes for signing, from the dealers' values rs, the pieces E, the openings e₄
and the party's state. -/
def sealed (p : Description (setting ρ W)) (seed : Key) (i : Party (setting ρ W)) (rs : Fin ρ.n → Dig) (E : PieceSet (setting ρ W) → Pair)
    (e₄ : Fin ρ.n → Option Seed) : Option (Rime.Run (setting ρ W)) → Y (signer ρ W) (Dig × Key)
  | some (.four run _ _ vw₃ rho sid e₃ ps ..) => do
    let A ← expandA rho; let vw₄ ← view vw₃ 4 fun j => .four (e₄ j)
    let gid ← H (.group (← H (.description p)) vw₄ (← H (.publicValues
      ⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), fun C => Common.image A (E C)⟩)))
    let κ ← (others i).mapM fun j => H (.pairKey (ps j))
    let sp ← (held i).mapM fun C => do H (.dealDraw (rs (← need (dealer C))) (.seed C))
    let sec := flat ((← H (.dealDraw (rs i) .root)) :: κ ++ sp)
    let mac ← H (G := setting ρ W) (.mac seed gid (number i) sec)
    pure (← H (.certify gid (number i) (xorBytes sec (← H (.box seed mac)).bytes, mac)), ← H (.draw run vw₄ .sig))
  | _ => failure
/-- An honest key generation with the specification's checks (V2) to (V9), and Recover. It is the program ceremony with steps
that no party runs, and these alone stop the run with true. One step stops it if the KEM does not open a ciphertext of this
run to its sender's key. If the run is watched, four more steps stop it: if a signature of round 2 or a certification of
this run is not returned or does not verify, if a KEM key of this run is not valid, and if the draw of a piece fails or a
share fails the key check. The last of these names the pieces E. -/
def rounds (watch : Bool) (p : Description (setting ρ W)) (seed : Fin ρ.n → Key) : Witness.Honest.Run ρ W (Made ρ W) := do
  let o₁ ← each ρ.n fun i => must false (round1 p (seed i) i)
  let e₁ ← each ρ.n fun i => known (match (o₁ i).1 with | .one e => some e | _ => none)
  let vw₁ ← must false (do view (← H (.description p)) 1 fun j => .one (e₁ j))
  let m₂ ← each ρ.n fun i => must false (only watch (entered i (o₁ i).2 vw₁))
  must true (only watch (verifies p seed "round" m₂))
  let o₂ ← Witness.Honest.turn ⟨false, true⟩ p seed (fun i => (o₁ i).2) fun _ => .one e₁
  let e₂ ← each ρ.n fun i => known (match (o₂ i).1 with | .two e => some e | _ => none)
  must true (do
    let vw₂ ← view vw₁ 2 fun j => .two (e₂ j).1
    all (parties (setting ρ W)) fun i => all (below i) fun j => do
      let k := W.kem.gen (← H (.draw (runOf (o₁ i).2) vw₁ .kem))
      let c := W.kem.enc k.1 (← H (.draw (runOf (o₁ j).2) vw₂ (.m (number i) k.1)))
      test (W.kem.dec k.2 c.1 = c.2))
  must true (only watch (test (∀ j, W.kem.valid (e₂ j).1.ek)))
  let E ← must true (only watch do drawn (fun i => role (o₁ i).2) (← H (.rho vw₁ fun j => (e₂ j).1.coin)).2)
  let o₃ ← Witness.Honest.turn ⟨false, true⟩ p seed (fun i => (o₂ i).2) fun _ => .two e₂
  let e₃ ← each ρ.n fun i => known (match (o₃ i).1 with | .three e l => some (e, l) | _ => none)
  let o₄ ← Witness.Honest.turn ⟨false, true⟩ p seed (fun i => (o₃ i).2) fun i => .three (fun j => (e₃ j).1) fun j =>
    (e₃ j).2[(above (G := setting ρ W) j).idxOf i]?.getD ((W.kem.enc (e₂ j).1.ek 0).1, [])
  let e₄ ← each ρ.n fun i => known (match (o₄ i).1 with | .four e => some e | _ => none)
  let m₄ ← each ρ.n fun i => must false (only watch (sealed p (seed i) i (fun j => role (o₁ j).2) E e₄ (o₄ i).2))
  must true (only watch (verifies p seed "certify" m₄))
  let o₅ ← Witness.Honest.turn ⟨false, true⟩ p seed (fun i => (o₄ i).2) fun _ => .four e₄
  let e₅ ← each ρ.n fun i => known (match (o₅ i).1 with | .certification vw pub s => some ((vw, pub), s) | _ => none)
  must false (test (∀ i, (e₅ i).1 = (e₅ W.h).1))
  let r : RecoveryData (setting ρ W) := ⟨(e₅ W.h).1.1, (e₅ W.h).1.2, fun i => (e₅ i).2⟩
  pure ⟨E, ← each ρ.n fun i => must false (recover p (seed i) i r)⟩
/-- The watched run. -/
abbrev keygen (p : Description (setting ρ W)) (seed : Fin ρ.n → Key) := rounds true p seed
/-- The groups and shares that the parties recover, or none if the run stops. -/
def ends (q : Witness.Honest.Run ρ W (Made ρ W)) : X (signer ρ W) (Option (Fin ρ.n → Group (setting ρ W) × Held (setting ρ W))) :=
  (fun o => o.toOption.map (·.got)) <$> q.run

/-! ## An honest session -/

/-- What stands before a session. τ is a table of the typed oracles. The parties agree on the group g, whose matrix is the
table's answer at its seed, on the pieces E behind its images, and on the pair keys, and a i is what party i holds. Each
signer's store offers its handle, and holds any other states. The coordinator has a salt for each signer. -/
structure Input (ρ : Row) (W : World ρ.n) where
  (τ : (z : Ora (signer ρ W)) → z.Ans) (g : Group (setting ρ W)) (E : PieceSet (setting ρ W) → Pair)
  (a : Fin ρ.n → Held (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes) (hd : Fin ρ.n → Dig) (salt : Fin ρ.n → Key)
  (store : Fin ρ.n → Store ρ W) (flagged : Fin ρ.n → Dig → Option (Flags.Flagged ρ W))
  (agreed : Agreed g E a) (matrix : g.A = τ (.a g.rho)) (offered : ∀ i ∈ S.1, (store i).offered (hd i)) (short : ctx.length < 256)
/-- Why a session ends before its last replies: a signer refused Commit, the coordinator found no pick and skipped Sign,
or a signer refused a later request. -/
inductive Stop | commit | pick | later
/-- A session, which calls the oracles and may stop. -/
abbrev Run (ρ : Row) (W : World ρ.n) := ExceptT Stop (X (signer ρ W))
/-- What stands after Reveal: each signer's next handle, nonces, opening, store and notes, and the coordinator's opened
sums and picks. -/
structure Opened (ρ : Row) (W : World ρ.n) where
  (next : Fin ρ.n → Dig) (nonce : Fin ρ.n → Fin ρ.K → Pair) (sd : Fin ρ.n → Seed)
  (kept : Fin ρ.n → Store ρ W × List (Note (setting ρ W))) (steer : Fin ρ.K → Vec 6 Fq × Option Steered)
/-- What stands at the end: also each signer's flags, responses, last store and notes of Sign. -/
structure Result (ρ : Row) (W : World ρ.n) extends Opened ρ W where
  (flag : Fin ρ.n → Fin ρ.K → Bool) (z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq))
  (last : Fin ρ.n → Store ρ W × List (Note (setting ρ W)))
/-- The store of a process that has just passed Recover. -/
instance : Inhabited (Store ρ W) := ⟨⟨fun _ => false, fun _ => none, fun _ => none⟩⟩
variable (x : Input ρ W)
/-- A step of party i, which calls the oracles and F under its own keys. -/
def step {α : Type} (i : Fin ρ.n) (q : Share (setting ρ W) → Masked.Z ρ W α) : X (signer ρ W) α :=
  (q (x.a i).toShare).via ((x.a i).answer (T := signer ρ W))
/-- Each signer i runs the step q i. A missing reply ends the session for the given reason. Other parties are not asked. -/
def ask {β σ : Type} [Inhabited β] [Inhabited σ] (why : Stop)
    (q : Fin ρ.n → Share (setting ρ W) → Masked.Z ρ W (Option β × σ)) : Run ρ W (Fin ρ.n → β × σ) :=
  each ρ.n fun i => if i ∈ x.S.1 then do
    let o ← ExceptT.lift (step x i (q i)); o.1.elim (throw why) fun b => pure (b, o.2)
  else pure default
/-- Commit, Reveal and the coordinator's picks. The nonces are read from the state that Commit leaves in the store. -/
def opening : Run ρ W (Opened ρ W) := do
  let o₁ ← ask (β := Dig × Masked.Wraps ρ × Dig) x .commit fun i a => session x.g a (.commit (x.hd i) (x.salt i)) (x.store i)
  let sum := ∑ j ∈ x.S.1, (o₁ j).1.2.1
  let o₂ ← ask (β := Seed) x .later fun i a => session x.g a (.reveal (x.hd i) x.S (fun j => (o₁ j).1.1) sum x.ctx x.msg) (o₁ i).2.1
  let st ← ExceptT.lift (steered x.g x.S (format x.ctx x.msg) sum fun j => (o₂ j).1)
  if ∃ k, (st k).2.isSome then
    pure ⟨fun i => (o₁ i).1.2.2, fun i k => (((o₁ i).2.1.committed (x.hd i)).bind (·.nonce k)).getD 0, fun i => (o₂ i).1,
      fun i => (o₂ i).2, st⟩
  else throw .pick
/-- The last steps. In suite 1 (first is false) Sign sends a response for each flagged attempt. With accept bits first
(suite 2) Sign sends the flags, and Respond sends the responses of the first four attempts that all signers flagged. -/
def closing (first : Bool) (o : Opened ρ W) : Run ρ W (Result ρ W) :=
  if first then do
    let o₃ ← ask x .later fun i a => Flags.signStep x.g a (x.hd i) o.sd (o.kept i).1 (x.flagged i)
    let o₄ ← ask x .later fun i a => Flags.respondStep a (x.hd i) (firstFour fun k => ∀ j ∈ x.S.1, (o₃ j).1 k) (o₃ i).2.1.2
    pure ⟨o, fun i => (o₃ i).1, fun i => (o₄ i).1, fun i => ((o₃ i).2.1.1, (o₃ i).2.2)⟩
  else do
    let o₃ ← ask (β := Fin ρ.K → Option (Vec 5 Fq)) x .later fun i a => session x.g a (.sign (x.hd i) o.sd) (o.kept i).1
    pure ⟨o, fun i k => ((o₃ i).1 k).isSome, fun i => (o₃ i).1, fun i => (o₃ i).2⟩
/-- The whole session. -/
def whole (first : Bool) : Run ρ W (Result ρ W) := opening x >>= closing x first
/-- On the table of x, the session has the outcome o for some fresh bytes of the signers. -/
def Gives (first : Bool) (o : Except Stop (Result ρ W)) : Prop := o ∈ (fixed x.τ (whole x first).run).support

/-! ## The values of an attempt -/
section
variable (r : Result ρ W) (k : Fin ρ.K) (p : Steered)
/-- The secret (s₁, s₂): the sum of all pieces. -/
def Input.s : Pair := ∑ C, x.E C
/-- The notes of Reveal and Sign, as the forgery game records them. -/
def Result.log : List (Fin ρ.n × Note (setting ρ W)) := (List.finRange ρ.n).flatMap fun i => ((r.kept i).2 ++ (r.last i).2).map (i, ·)
/-- Each signer sent a response for attempt k. -/
def Answered : Prop := ∀ i ∈ x.S.1, (r.z i k).isSome
/-- z: the offset plus the sum of the responses. -/
def total : Vec 5 Fq := p.u + ∑ i ∈ x.S.1, (r.z i k).getD 0
/-- A z - 2^13 c t₁, which Combine and Verify compute from public values. -/
def seen : Vec 6 Fq := x.g.A.app (total x r k p) - scale p.c (scaleUp x.g.pk.t1)
/-- The sum of the A y_i, plus A u - c s₂ + c t₀, from the signers' nonces and the key. -/
def meant : Vec 6 Fq :=
  ∑ i ∈ x.S.1, x.g.A.app (modq (r.nonce i k).1) + x.g.A.app p.u - scale p.c (modq x.s.2) + scale p.c (modq (low x.g.key))
/-- Combine on the pick and z. -/
def combined : Option Sig := combine x.g.A x.g.key p.w1 p.ctilde p.c (total x r k p)
/-- The coordinator's output: the bytes of the first attempt that all signers answered and that combines. -/
def signature : Option Bytes := (List.finRange ρ.K).findSome? fun k =>
  if Answered x r k then (r.steer k).2.bind fun p => (combined x r k p).map bytes else none
/-- What the game's verifier returns on the bytes y under the key pk and the formatted message m: the challenge input if
it accepts, and none if it rejects. -/
def Reads (pk : PK) (m y : Bytes) (c : Option Bytes) : Prop := fixed x.τ (pointOf hash pk m y) = PMF.pure c
/-- All signers bound one session on the message and answered its attempt k with the challenge input c. So c is released
in the sense of the forgery game. -/
def Logged (c : Bytes) : Prop := Released r.log c ∧ ∃ ssid, ∀ i ∈ x.S.1,
  (i, .bind x.S ssid (format x.ctx x.msg)) ∈ r.log ∧ ∃ pts, (i, .answer ssid pts) ∈ r.log ∧ (k.val, c) ∈ pts
/-- The table answers the hash of FIPS 204 with the first 256 bytes of H, and ExpandA on the group's seed with the matrix
that the standard expands within the bound b. -/
def Standing (F : Xof) (b : Fips204.Bound) : Prop := (∀ y, x.τ (.f y) = F.out y) ∧
  ∃ B ∈ Fips204.expandA ml65 F b (List.ofFn x.g.rho), x.τ (.a x.g.rho) = toMat B
/-- On each such table, Verify of FIPS 204 accepts the bytes y under the bytes of the group's key. If its bound lets
SampleInBall read fewer than 256 bytes, it may give up instead, and it never rejects. -/
def Passes (y : Bytes) : Prop := ∀ F b, Standing x F b →
  let v := Fips204.verify ml65 F b x.g.pk.encode x.msg y x.ctx; v = some (some true) ∨ b.ball < 256 ∧ v = none
end

/-! ## The range of a hint -/

/-- The distance of v from the centre 2 γ₂ a of the interval a of HighBits, taken between -q/2 and q/2. -/
def gap (a : ZMod 16) (v : Fq) : ℤ := (v - 523776 * (a.val : Fq)).valMinAbs
/-- v lies in the interval a and needs no hint: -γ₂ < gap ≤ γ₂, and the interval 0 also holds -γ₂. -/
def Near (a : ZMod 16) (v : Fq) : Prop := (if a = 0 then -261888 else -261887) ≤ gap a v ∧ gap a v ≤ 261888
/-- A hint reaches a from v: v lies after the centre below that of a, and at most at the centre above it. These centres
are 2 γ₂ away, and 2 γ₂ + 1 between the intervals 15 and 0. -/
def Reach (a : ZMod 16) (v : Fq) : Prop := (if a = 0 then -523776 else -523775) ≤ gap a v ∧ gap a v ≤ if a = 15 then 523777 else 523776
/-- The norm of z is under γ₁ - β, a hint reaches w₁ from v at each coefficient, and at most 55 coefficients need one. -/
def Fits (z : Vec 5 Fq) (w1 : Vec 6 (ZMod 16)) (v : Vec 6 Fq) : Prop :=
  size (centred z) < 2 ^ 19 - 196 ∧ (∀ i, Reach (w1 i) (v i)) ∧ #{i | ¬ Near (w1 i) (v i)} ≤ 55

/-! ## The claims -/

/-- P holds of each honest session that ends, at each allowed row, for all primitives, in both suites. -/
def Ended (P : ∀ {ρ : Row} {W : World ρ.n}, Input ρ W → Result ρ W → Prop) : Prop :=
  ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (x : Input ρ W) first r, Gives x first (.ok r) → P x r
/-- In each such session, each attempt that all signers answered has a pick at the coordinator, and P holds of it. -/
def Attempts (P : ∀ {ρ : Row} {W : World ρ.n}, Input ρ W → Result ρ W → Fin ρ.K → Steered → Prop) : Prop :=
  Ended fun x r => ∀ k, Answered x r k → ∃ p ∈ (r.steer k).2, P x r k p

/-- For all primitives, a key generation that ends leaves the parties in the agreement that Input asks. By Keys, so does a run
that is not watched, for some pieces. -/
def Agrees : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) p seed m,
  .ok m ∈ (fixed τ (keygen p seed).run).support →
  ∃ g, (∀ i, (m.got i).1 = g) ∧ g.A = τ (.a g.rho) ∧ Agreed g m.E fun i => (m.got i).2
/-- For all primitives and each description: the four steps that watch a run take no end away and change no chance of an end,
a watched run stops at the five added steps alone, and each of its ends is an end of ceremony. -/
def Keys : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) p seed,
  fixed τ (ends (keygen p seed)) = fixed τ (ends (rounds false p seed)) ∧ .error false ∉ (fixed τ (keygen p seed).run).support ∧
  ∀ m, .ok m ∈ (fixed τ (keygen p seed).run).support → .ok m ∈ (fixed τ (ceremony ⟨false, true⟩ p seed).run).support
/-- Two controls. With a signer that never returns a signature, the run that is not watched always stops with false. With a KEM
that opens all its ciphertexts, each end of ceremony gives an end of keygen with the same groups and shares. The steps on
valid KEM keys, on pieces and on certifications have no control of the first kind. ML-KEM can fail, so the second control can be
empty for it. -/
def Mute : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) p seed,
  ((∀ sk c m r, W.identity.sign sk c m r = none) → ∀ o ∈ (fixed τ (rounds false p seed).run).support, o = .error false) ∧
  (Live.Sound W → ∀ m, .ok m ∈ (fixed τ (ceremony ⟨false, true⟩ p seed).run).support →
    ∃ E, .ok ⟨E, m.got⟩ ∈ (fixed τ (keygen p seed).run).support)
/-- The nonce of party i for attempt k, or none if its draw fails. -/
def Input.nonce (x : Input ρ W) (i : Fin ρ.n) (k : Fin ρ.K) : Option Pair := gaussianSample (32 * ρ.V, 1) (ρ.V, 1)
  (W.prf.use (x.a i).rootKey (.nonce (x.τ (.s (.nonce (x.τ (.s (.token x.g.gid i (x.hd i) (x.salt i)))) k)))))
/-- Steer has no pick on the opened sum of the signers' cells for attempt k. -/
def Unpicked (x : Input ρ W) (k : Fin ρ.K) : Prop := fixed x.τ (do
  steer hash x.g.A x.g.key ρ.hidden (← digest hash x.g.pk (format x.ctx x.msg))
    (openSum ρ.t (∑ i ∈ x.S.1, (cellOf (Common.image x.g.A ((x.nonce i k).getD 0))).wrap))) = PMF.pure none
/-- No signer refuses Reveal, Sign or Respond. A session stops at Commit exactly when the draw of a signer's nonce fails,
and it stops at the picks exactly when all draws succeed and no attempt has a pick. It ends in the other cases alone. -/
def Stops : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (x : Input ρ W) first, ¬ Gives x first (.error .later) ∧
  (Gives x first (.error .commit) ↔ ∃ i ∈ x.S.1, ∃ k, x.nonce i k = none) ∧
  (Gives x first (.error .pick) ↔ (∀ i ∈ x.S.1, ∀ k, (x.nonce i k).isSome) ∧ ∀ k, Unpicked x k) ∧
  ∀ r, Gives x first (.ok r) → (∀ i ∈ x.S.1, ∀ k, (x.nonce i k).isSome) ∧ ∃ k, ¬ Unpicked x k
/-- Offer gives a handle that its store offers, and a session that ends leaves each signer's next handle offered. So the
claims hold for a first session and for later ones. After a stop they hold from a new Offer. -/
def Next : Prop := (∀ (ρ : Row) (W : World ρ.n) (x : Input ρ W) i s,
    ∀ o ∈ (fixed x.τ (step x i fun a => session x.g a .offer s)).support, ∃ hd, o.1 = some hd ∧ o.2.1.offered hd) ∧
  Ended fun x r => ∀ i ∈ x.S.1, (r.last i).1.offered (r.next i)
/-- The group's key is t = A s₁ + s₂, the masks cancel in z, and A z - 2^13 c t₁ is the sum of the A y_i plus
A u - c s₂ + c t₀. -/
def Identity : Prop := Attempts fun x r k p => x.g.key = Common.image x.g.A x.s ∧
  total x r k p = p.u + modq (∑ i ∈ x.S.1, (r.nonce i k).1) + scale p.c (modq x.s.1) ∧ seen x r k p = meant x r k p
/-- The opened sum w lies within 4100 T of the sum of the signers' commitments A y_i + y'_i. The point w + A u lies within
γ₂ + 192 of the centre of w₁ at all coefficients but three at most, and within 2 γ₂ + 193 at these. -/
def Steers : Prop := Attempts fun {ρ _} x r k p =>
  size (centred ((r.steer k).1 - ∑ i ∈ x.S.1, Common.image x.g.A (r.nonce i k))) ≤ 4100 * ρ.t ∧
  (∀ i, |gap (p.w1 i) (((r.steer k).1 + x.g.A.app p.u) i)| ≤ 523969) ∧
  #{i | 262080 < |gap (p.w1 i) (((r.steer k).1 + x.g.A.app p.u) i)|} ≤ 3
/-- All signers answered this pick. The bytes of a signature that Combine returns decode to it, the verifier with the
limit of 55 hints accepts it under the group's key on the session's context and message, and its challenge input is
the pick's. -/
def Valid : Prop := Attempts fun x r k p => Logged x r k p.point ∧
  ∀ σ ∈ combined x r k p, Strong.sigDecode (bytes σ) = some σ ∧
    fixed x.τ (accepts hash 55 x.g.pk (format x.ctx x.msg) σ) = PMF.pure True ∧
    Reads x x.g.pk (format x.ctx x.msg) (bytes σ) (some p.point)
/-- Verify of FIPS 204 accepts these bytes too. -/
def Standard : Prop := Attempts fun x r k p => ∀ σ ∈ combined x r k p, Passes x (bytes σ)
/-- Each table is of the form of Standing, for some pair of functions H and G and a bound of 256 bytes. -/
def Stands : Prop := ∀ (ρ : Row) (W : World ρ.n) (x : Input ρ W), ∃ F b, b.ball = 256 ∧ Standing x F b
/-- The functions H and G in place of SHAKE256 and SHAKE128, as the forgery game on both hashes reads them. -/
def functions (w : Encoding.Wire (setting ρ W)) (F : Xof) : (z : (both (code w)).Z) → (both (code w)).V z
  | .inl s => fun i => F.G (List.ofFn s.1 ++ integerToBytes s.2.2 1 ++ integerToBytes s.2.1 1) i
  | .inr (.o y) => fun i => F.H y i
  | .inr (.a _) => (0 : Mat)
/-- Any two functions H and G, which honest code reads through the specification's encodings, give a table of the typed
oracles on which each program has the same distribution. It has the form of Standing wherever ExpandA ends within 448
turns. -/
def Carried : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) w F, ∃ τ : (z : Ora (signer ρ W)) → z.Ans,
  (∀ α (p : X (signer ρ W) α), fixed (functions w F) (p.via (both (code w)).text) = fixed τ p) ∧
  ∀ x : Input ρ W, x.τ = τ → ∀ b, b.ntt ≤ 448 → (Fips204.expandA ml65 F b (List.ofFn x.g.rho)).isSome → Standing x F b
/-- Combine returns a signature exactly when z and the value of Identity fit the pick's w₁. -/
def Exactly : Prop := Attempts fun x r k p => (combined x r k p).isSome ↔ Fits (total x r k p) p.w1 (meant x r k p)
/-- The coordinator outputs bytes exactly when some answered attempt fits. Both verifiers accept these bytes, at a
challenge input that all signers answered. -/
def Signs : Prop := Ended fun x r =>
  ((signature x r).isSome ↔ ∃ k, Answered x r k ∧ ∃ p ∈ (r.steer k).2, Fits (total x r k p) p.w1 (meant x r k p)) ∧
  ∀ y ∈ signature x r, Passes x y ∧ ∃ k c, Reads x x.g.pk (format x.ctx x.msg) y (some c) ∧ Logged x r k c
/-- The result with the responses cut to the first four attempts that all signers flagged. -/
def cut (r : Result ρ W) : Result ρ W :=
  { r with z := fun i k => if firstFour (fun k => ∀ j ∈ x.S.1, r.flag j k) k then r.z i k else none }
/-- From each state of a signer and for each request of at most four attempts, Sign and Respond with accept bits first
give the flags and the wanted responses of Sign in suite 1. -/
def Responds : Prop := ∀ (ρ : Row) (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) g (a : Held (setting ρ W)) hd sd s f want,
  f hd = none → #{k | want k} ≤ 4 →
  fixed τ ((do let o ← Flags.signStep g a.toShare hd sd s f
               pure (o.1, (← Flags.respondStep a.toShare hd want o.2.1.2).1)).via (a.answer (T := signer ρ W))) =
  fixed τ (((fun o => (Option.map (fun z k => Option.isSome (z k)) o.1, Option.map (fun z k => if want k then z k else none) o.1)) <$>
    session g a.toShare (.sign hd sd) s).via (a.answer (T := signer ρ W)))
/-- On each table, the session with accept bits first has the distribution of that of suite 1 with its responses cut. -/
def Same : Prop := ∀ (ρ : Row) (W : World ρ.n) (x : Input ρ W),
  fixed x.τ (whole x true).run = fixed x.τ (cut x <$> whole x false).run

/-! ## A witness and controls -/

/-- The result with δ added to the response of signer i at attempt k. -/
def change (r : Result ρ W) (i : Fin ρ.n) (k : Fin ρ.K) (δ : Vec 5 Fq) : Result ρ W :=
  { r with z := update r.z i (update (r.z i) k ((r.z i k).map (· + δ))) }
/-- The input comes from an honest key generation with the specification's checks, on a description that passes (V1) with
distinct seeds, then Recover, and Offer on empty stores. -/
def Started : Prop := ∃ (p : Description (setting ρ W)) (seed : Fin ρ.n → Key), p.name.length < 256 ∧ Injective p.keys ∧
  Injective seed ∧ (∀ i, p.keys i = (W.identity.gen (x.τ (.h (.identity (seed i))))).1) ∧
  .ok ⟨x.E, fun i => (x.g, x.a i)⟩ ∈ (fixed x.τ (keygen p seed).run).support ∧ x.flagged = (fun _ _ => none) ∧
  ∀ i, (some (x.hd i), x.store i, [.offer]) ∈ (fixed x.τ (step x i fun a => session x.g a .offer default)).support
/-- At each allowed row some world has primitives that never fail and no corrupt party, and for each signer set and both
suites some session in it that Started ends with an answered attempt of which P holds. The primitives are toys, all
pieces are equal, all pair masks are equal, the coins of the accept test are 0, and the table lets one value of w₁ pass the filter. -/
def Some (P : ∀ {ρ : Row} {W : World ρ.n}, Input ρ W → Result ρ W → Fin ρ.K → Steered → Prop) : Prop :=
  ∀ ρ ∈ allowed, ∃ W : World ρ.n, W.C = ∅ ∧ Kind W ∧ ∀ S first, ∃ x : Input ρ W, x.S = S ∧ Started x ∧
    ∃ r, Gives x first (.ok r) ∧ ∃ k, Answered x r k ∧ ∃ p ∈ (r.steer k).2, P x r k p
/-- Combine returns a signature with T hints. No coefficient of A, t₁, t₀ or A u is 0, and w₁, s₁, s₂, both parts of each
signer's nonce, its pad and its pair masks are not 0. The signers' nonces differ. -/
def Met : Prop := Some fun {ρ W} x r k p => (∃ σ ∈ combined x r k p, weight σ.h = ρ.t) ∧ (∀ a b c, x.g.A a b c ≠ 0) ∧
  (∀ i, x.g.pk.t1 i ≠ 0 ∧ low x.g.key i ≠ 0 ∧ x.g.A.app p.u i ≠ 0) ∧ p.w1 ≠ 0 ∧ x.s.1 ≠ 0 ∧ x.s.2 ≠ 0 ∧
  Set.InjOn (r.nonce · k) x.S.1 ∧ ∀ i ∈ x.S.1, (r.nonce i k).1 ≠ 0 ∧ (r.nonce i k).2 ≠ 0 ∧
    Prod.snd (x.τ (.s (.commit x.g.gid i (r.sd i)))) k ≠ 0 ∧ ∀ j m lab, maskOf (W.prf.use ((x.a i).pairKeys j) (.mask m lab)) ≠ 0
/-- A change δ of one response keeps the equation of Identity exactly when A δ = 0. In some session that signs, the
verifier rejects the signature under each other key and on each other formatted message, Combine returns nothing
without the offset, and a change of one coefficient of a response by 1 breaks the equation and Combine returns nothing. -/
def Changed : Prop :=
  (Attempts fun x r k p => ∀ i ∈ x.S.1, ∀ δ, seen x (change r i k δ) k p = meant x r k p ↔ x.g.A.app δ = 0) ∧
  Some fun x r k p => (∃ σ ∈ combined x r k p, ∀ pk m, (pk.encode, m) ≠ (x.g.pk.encode, format x.ctx x.msg) →
      Reads x pk m (bytes σ) none) ∧ combined x r k { p with u := 0 } = none ∧ ∀ i ∈ x.S.1, ∃ j,
    seen x (change r i k (Pi.single j 1)) k p ≠ meant x r k p ∧ combined x (change r i k (Pi.single j 1)) k p = none
def Claim : Prop := (Agrees ∧ Keys ∧ Mute) ∧ (Stops ∧ Next) ∧ Identity ∧ Steers ∧ (Valid ∧ Standard ∧ Stands ∧ Carried) ∧ (Exactly ∧ Signs) ∧
  (Responds ∧ Same) ∧ Met ∧ Changed
end Rime.Correctness
