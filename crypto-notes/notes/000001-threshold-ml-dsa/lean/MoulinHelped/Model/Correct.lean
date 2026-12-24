import MoulinHelped.Model.KeyOnly
/-! Correctness of the online phase in six rounds and of the rounding. The coordinator forms the signature from public
values. Assembles and Honest are facts of arithmetic that hold for every table of the oracles. Opens and Rounds speak
of the game. Beside any cheating minority, what the coordinator reads from lists that fit is what Honest takes. With
honest rounding parties, the nonce modulo q is an integer vector near the nonce modulo P over 2 g. The chance that the
three bounds hold is not treated here. -/
open Common Moulin Moulin.Proof MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Correct
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Shared.Gauss (Chal)
open Moulin.Proof.Box (Ora X)

/-- The offset of a pick: a signed monomial in each of the first two polynomials. -/
def offset (k : Fin 8192) : Vec 5 Fq := fun p =>
  let mono (e : ℕ) : Fq := if e = p.modNat then 1 else if e = p.modNat + 256 then -1 else 0
  if p.divNat = 0 then mono (k % 512) else if p.divNat = 1 then mono (k / 512) else 0
/-- The vector A z - c t1 2^d, which the verifier recomputes. -/
def recomputed (pk : PK) (c : Chal) (z : Vec 5 Fq) : Vec 6 Fq := pk.A.app z - scale c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)
/-- The signature on the response z. A hint is set where the verifier's high bits differ from those that were hashed. -/
def assemble (pk : PK) (wt : Digits) (p : Pick) (z : Vec 5 Fq) : Sig :=
  ⟨p.ct, z, fun i => useHint false (recomputed pk p.c z i) ≠ bucket (moved pk.A wt p.k) i⟩
/-- A table of all oracles. -/
abbrev Tables := (z : Ora) → z.Ans
/-- The pick for the message m and the rounded commitment is p, at the table g. -/
def Picked (g : Tables) (r : Row) (pk : PK) (m : Bytes) (wt : Digits) (p : Pick) : Prop :=
  fixed g (do pickOffset r hash pk.A (← digest hash pk m) wt) = .pure (some p)
/-- The stock verifier, with its limit of 55 hints, accepts at the table g. -/
def Accepted (g : Tables) (pk : PK) (m : Bytes) (σ : Sig) : Prop := fixed g (KeyOnly.accepts hash 55 pk m σ) = .pure True
/-- Three public bounds give a valid signature, for any response. -/
def Assembles : Prop := ∀ g r pk m wt p z, Picked g r pk m wt p → size (centred z) < 524288 - 196 →
  size (centred (recomputed pk p.c z - fun i => (523776 * (bucket (moved pk.A wt p.k) i).val : Fq))) < 523776 →
  KeyOnly.weight (assemble pk wt p z).h ≤ 55 → Accepted g pk m (assemble pk wt p z)
/-- The low part t0 of Power2Round. -/
def low (t : Vec 6 Fq) : Vec 6 ℤ := fun i => (Standards.Fips204.Power2Round (t i)).2
theorem low_fun : low = fun t i => modpm (t i).val 8192 := by funext t i; rw [low, Standard.power2Round_eq]
theorem low_form (t : Vec 6 Fq) (i) : low t i = modpm (t i).val 8192 := congrFun₂ low_fun t i
/-- The gap y' + c s2 - c t0 between the commitment and the vector that the verifier recomputes. -/
def gap (A : Mat) (s : Pair) (c : Chal) (y' : Vec 6 Fq) : Vec 6 Fq := y' + scale c (modq s.2) - scale c (modq (low (Common.image A s)))
/-- The bounds on an attempt with the nonce y under the key s: on the response, on the gap and on the hints. The bound on
the gap is 2 gamma2 - 1 less 262,657, a bound on how far three rounded pieces can lie from the centre of their high bits. -/
def Short (A : Mat) (s : Pair) (y : Both Fq) (p : Pick) (σ : Sig) : Prop :=
  size (centred σ.z) < 524288 - 196 ∧ size (centred (gap A s p.c y.2)) ≤ 261118 ∧ KeyOnly.weight σ.h ≤ 55
/-- On true values, a short attempt gives a valid signature. -/
def Honest : Prop := ∀ g r rho A (s : Pair) m (y : Both Fq) p, let pk : PK := ⟨rho, A, high (Common.image A s)⟩
  let wt := enc' 14 (A.app y.1 + y.2); let σ := assemble pk wt p (y.1 + offset p.k + scale p.c (modq s.1))
  Picked g r pk m wt p → Short A s y p σ → Accepted g pk m σ

variable {G : Setup}
/-- An online phase as the coordinator sees it: the number of the batch, the stored key, the transcript at the start of
the phase, one attempt, the public outputs of the batch, the lists of rounds 2, 5 and 6 with the polynomials through
them, and the public part of the nonce. -/
structure Phase (G : Setup) where
  (no : ℕ) (key : KeyInfo) (d : Transcript G) (τ : ℕ) (told : ℕ → Option (ℕ → Fp)) (lw lb lz : Party G → Vals) (cw cb cz : ℕ → Vals)
  (pub : Both Fq)
variable (v : Phase G)
/-- The attempts of the phase. -/
def Phase.attempts : List ℕ := v.d.past.head?.elim [] (·.request.1)
/-- The message of the phase. -/
def Phase.msg : Bytes := v.d.past.head?.elim [] (·.request.2)
/-- The public part of the commitment of an attempt. -/
def Phase.image (A : Mat) (τ : ℕ) : Vec 6 Fq := fun k =>
  ((v.d.reply 4).word (1536 * τ + k)).2 + Common.image A (rounded v.d.task ((v.told τ).getD 0) 0) k
/-- The rounded commitment of an attempt. -/
def Phase.digits (A : Mat) (τ : ℕ) : Option Digits :=
  (v.attempts.idxOf? τ).map fun n => enc' 14 fun k => (v.cw 0 (1536 * n + k)).2 + v.image A τ k
/-- The attempts with a pick and a verdict of 1. -/
def Phase.taken (pick : ℕ → Option Pick) : List ℕ := let live := v.attempts.filter (pick · ≠ none)
  live.filter fun τ => (v.cb 0 (live.idxOf τ)).1 = 1
/-- The response: the value at 0 of the list of round 6, the offset, and the public part of the nonce. -/
def Phase.z (pick : ℕ → Option Pick) (p : Pick) : Vec 5 Fq :=
  (fun k : Fin (5 * 256) => (v.cz 0 (1280 * (v.taken pick).idxOf v.τ + k)).2) + offset p.k + v.pub.1
/-- An honest party holds the shares o, has sent the six messages of the phase, and its entries stand in the lists. Round
6 has no reply, so the party still waits. -/
def Phase.Sent (s : State G) (j : Party G) (o : OutputShares) : Prop := ∃ a ∈ s.runs, a.party = j ∧ a.own = (v.no, o) ∧ a.wait.isSome ∧
  a.transcript.task = v.d.task ∧ a.transcript.past.drop 5 = v.d.past ∧ ∃ b₁ b₂ b₃ b₄ b₅ b₆, a.log.map (·.2) = [b₆, b₅, b₄, b₃, b₂, b₁] ∧
    b₂.toCoordinator = v.lw j ∧ b₅.entry j = v.lb j ∧ b₆.toCoordinator = v.lz j
/-- The key was reported, the run a passed the batch with these outputs, and the vector that the coordinator sent for the
attempt, plus the image of the attempt's public output after rounding, is the image of the public part. -/
structure Phase.Ready (z : GameState G) (A : Mat) (a : PrepRun G) : Prop where
  task : v.d.task = a.transcript.task.afterCommit ∧ ∃ S K, v.d.task = .batch S v.key K
  reported : ∃ j, (j, v.key) ∈ z.2.reports
  passed : a ∈ z.1.runs ∧ a.transcript.sid.isSome ∧ (z.1.committed.map (·.1))[v.no]? = a.transcript.sid ∧ ∃ κ ∈ a.result, κ.revealed = v.told
  word : v.image A v.τ = A.app v.pub.1 + v.pub.2
/-- Each honest holder, signer or helper, sent its messages, and the lists fit. -/
structure Phase.Completed (z : GameState G) (A : Mat) (pick : ℕ → Option Pick) (a : PrepRun G) (o : Party G → OutputShares) : Prop extends v.Ready z A a where
  sent : ∀ j ∈ v.d.task.parties \ G.corrupt, v.Sent z.2 j (o j)
  fits : fit G.point v.d.task.parties v.d.task.f v.lw = some v.cw ∧ fit G.point v.d.task.parties v.d.task.f v.lb = some v.cb ∧
    fit G.point v.d.task.parties v.d.task.f v.lz = some v.cz
/-- The nonce modulo P: the value at 0 of the honest shares. -/
def Phase.x (o : Party G → OutputShares) (k : ℕ) : Fp := (secretOf v.d.task.parties v.d.task.f o (.nonce v.τ) k).1
/-- The nonce modulo q: the value at 0 of the honest shares, plus the public part. -/
def Phase.y (o : Party G → OutputShares) : Both Fq := (both fun k => (secretOf v.d.task.parties v.d.task.f o (.nonce v.τ) k).2) + v.pub
/-- The game, with a last step that also reads the runs before the commit point. -/
def watched {α : Type} (last : α → GameState G → X Bool) : Game Unit (Move.Reply (G := G)) α :=
  .on Ora.law (pure ((), GameState.init)) (host (mode realHooks fun _ _ _ => pure 0)) last
/-- The coordinator's steps on a phase that the adversary names: the matrix, the picks, the signature of the attempt, and
Verify. The event is that the phase is complete in the given sense, the attempt is taken, and the given property
fails. -/
def fails (held : GameState G → Mat → (ℕ → Option Pick) → PrepRun G → (Party G → OutputShares) → Prop)
    (good : GameState G → Mat → PrepRun G → (Party G → OutputShares) → Pick → Sig → Prop → Prop) (z : GameState G) : X Bool := do
  let A ← call (Ora.a v.key.rho); let pk := v.key.pk A; let mu ← digest hash pk v.msg
  let l ← each 32 fun τ => (v.digits A τ).elim (pure none) (pickOffset v.d.task.row hash A mu)
  let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
  let (some p, some wt) := (pick v.τ, v.digits A v.τ) | pure false
  let σ := assemble pk wt p (v.z pick p); let ok ← KeyOnly.accepts hash 55 pk v.msg σ
  pure (decide (v.τ ∈ v.taken pick ∧ ∃ a o, held z A pick a o ∧ ¬ good z A a o p σ ok))
/-- The honest shares of the key lie on polynomials through one valid key s, the response is y plus the offset plus c s1,
and the signature is valid if the attempt is short. -/
def Phase.Signs (z : GameState G) (A : Mat) (_ : PrepRun G) (o : Party G → OutputShares) (p : Pick) (σ : Sig) (ok : Prop) : Prop :=
  ∃ s, z.2.Consistent A v.key s ∧ σ.z = (v.y o).1 + offset p.k + scale p.c (modq s.1) ∧ (Short A s (v.y o) p σ → ok)

section
variable (w : World G) (d : Transcript G) (τ : ℕ)
/-- The rounding pair of an attempt. -/
def roundingPair : ℕ := candidateOf d.task (d.reply 3) τ
/-- The sum of the values that the rounding parties sent in round 3. -/
def roundedSum (k : ℕ) : Fq := ∑ i ∈ d.task.rounders, (w.peerRun d i).elim 0 fun b => b.log.reverse[2]?.elim 0 fun y => (y.2.toCoordinator (2816 * roundingPair d τ + k)).2
/-- The sum of their parts of the mask modulo P. -/
def mask (k : ℕ) : Fp := ∑ i ∈ d.task.rounders, (w.peerRun d i).elim 0 fun b => d.task.plan.additiveShare d.task i (w.own b) (2816 * roundingPair d τ + k)
/-- In a packed batch, the value at 0 of the shares that the coordinator handed out in round 6 for place k of the attempt. -/
def handed (k : ℕ) : Fp := let t := d.task; let c := polysPerUnit t
  (secretOf t.afterCommit.parties t.f (fun j _ => (w.peerRun d j).elim 0 (·.own.1.received true j)) .keyMask
    (place t true 6 + (t.slots * (c * (11 * τ + k / 256) + k % 256 % c) + k % 256 / c))).1
/-- The sum of their dithers. -/
def dithers : Pair := ∑ i ∈ d.task.rounders, (w.peerRun d i).elim 0 fun b => b.own.2 (roundingPair d τ)
end
/-- The vector y lies near x / (2 g): within a half for each of n roundings, the dithers e over P, and a rest. -/
def Near {m : ℕ} (g n : ℕ) (x e y : Fin m → ℤ) : Prop :=
  ∀ k, |(y k : ℝ) - x k / (2 * g)| ≤ n / 2 + |(e k : ℝ)| / Moulin.P + |(x k : ℝ)| / (2 * g * Moulin.P)
/-- Let the rounding parties be honest, and let the public part be the sum of their values plus the rounding of x less the
mask. Then x is a value that the nonce of a block can take, and y is an integer vector near x / (2 g). The coordinator
knows x less the mask: it is the value that the batch opened or, in a packed batch, the value at 0 of the shares that
the coordinator handed out. -/
def Phase.Lifts (z : GameState G) (_ : Mat) (a : PrepRun G) (o : Party G → OutputShares) (_ : Pick) (_ : Sig) (_ : Prop) : Prop :=
  let t := a.transcript.task; let shown (k : ℕ) := v.x o k - mask z.1 a.transcript v.τ k; let r := rounded t shown 0
  Disjoint t.rounders G.corrupt → (∀ k < 2816, shown k = if t.slots = 0 then (v.told v.τ).getD 0 k else handed z.1 a.transcript v.τ k) ∧
    (v.pub = both (roundedSum z.1 a.transcript v.τ) + (modq r.1, modq r.2) → ∃ (β : Block) (i : Fin 4) (y : Pair),
      both (v.x o) = modP (Proof.slice β.nonce i) ∧ v.y o = (modq y.1, modq y.2) ∧
      Near t.row.sc1 (#t.rounders + 1) (Proof.slice β.nonce i).1 (dithers z.1 a.transcript v.τ).1 y.1 ∧
      Near t.row.sc2 (#t.rounders + 1) (Proof.slice β.nonce i).2 (dithers z.1 a.transcript v.τ).2 y.2)

/-- For every adversary, a complete phase gives the true response, but for the error of the check and of key consistency. -/
def Opens : Prop := ∀ (G : Setup) (A : Adversary G (Phase G)), G.Ok →
  (watched fun v => fails v v.Completed v.Signs).chance A ≤ 2 * checkError G + G.maxKeys / 2 ^ 146
/-- For every adversary, the rounding of honest parties is right, but for the error of the check. -/
def Rounds : Prop := ∀ (G : Setup) (A : Adversary G (Phase G)), G.Ok → (watched fun v => fails v v.Completed v.Lifts).chance A ≤ checkError G
/-- The four claims on correctness. -/
def Claims : Prop := Assembles ∧ Honest ∧ Opens ∧ Rounds
end MoulinHelped.Correct
