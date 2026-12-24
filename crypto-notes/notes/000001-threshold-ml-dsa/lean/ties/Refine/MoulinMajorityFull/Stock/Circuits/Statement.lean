import Refine.MoulinMajorityFull.Proof.HeldClaims
import Refine.MoulinMajorityFull.Solvers.Statement
import Refine.MoulinMajorityFull.Stock.Statement.Plain
/-! # Forgery by the verifier of FIPS 204, with the solvers read at named circuits

OnCode, Plain and OnStreams name their solvers around the classical shadow of a quantum attacker. The shadow may make any number
of calls, so these solvers stand for no named problem as they are written. This file states the same bounds, for the same verdicts,
with Y and Z read at named circuits. For classical attackers they are read at these circuits with no quantum call, and also at the
runs of the same layers. These are the forms to cite for a forgery that ML-DSA.Verify accepts. Statement.Verdict says what
counts as a forgery, Statement.Plain writes out the plain bound, and Sizes gives values of both bounds at stated Y and Z.

*The circuits.* They are those of Solvers.Statement, over the light simulator, behind a relay whose last step decodes the forgery.
Take an attacker with q quantum calls in depth d, h classical calls and M other moves. Each circuit makes 4 q quantum calls in
depth 4 d. Its classical calls lie outside this depth, and are at most 2 h + 2^48 (M + 2), or 2 h + 2^43 (M + 2) against ML-KEM.
Below 2^52 moves these are at most 2 h + 2^101 and 2 h + 2^96. The counts include the calls of private oracles. For the circuits
against MLWE and ML-KEM they count no other calls.

*Uniform streams.* If the attacker also calls SHAKE128 at the inputs of ExpandA, one more layer answers such a call from the
matrix and a private stream. So the solvers program SHAKE128. Each circuit then makes 6 q quantum calls in depth 6 d, and 3 h
stands in the place of 2 h. The private streams are uniform among those that do not run out. A solver that draws uniform bytes in
their place differs only if one of 30 * 2^256 streams runs out, which has a chance of at most 30 / 2^1144. This union bound over
all streams serves quantum solvers too, in the place of a term of hiding. The two tables are equal unless a stream runs out, so the bound holds for any queries,
and no term of the claim pays for it. ML-KEM also reads
SHAKE128 at inputs of this form, and the model keeps it apart.

*Sizes.* Take the usual estimate of plain guessing in Statement.Plain, which is not proved, at the counts of the circuits. At
2^128 calls, depth 2^32 and 2^23 keys the bounds are then near 2^-38 for quantum attackers and 2^-73 for classical ones, and near
2^-37 and 2^-72 on streams. The rows of Sizes take Y and Z above these estimates in both cases, and on streams each row gains
30 / 2^1144. At 2^23 keys and depth 2^32 the estimate voids the bounds from q = 2^166 (2^165 on streams), although the premises
allow 2^180. Lattice attacks on ML-DSA-65 lead plain guessing. By the linear rule of security/margins.md, a heuristic that counts gates, they give about 2^-17
for quantum attackers and 2^-33 for classical ones at the counts of the circuits, on streams too, void from about 2^145 and 2^161 calls. These figures lie above
the rows of Sizes.

*Limits.* The premises, stops and limits of Main.Signer and Statement.Verdict hold, among them random oracles, at most (T - 1)/2
static corruptions in each committee, under 2^52 moves and quantum depth at most 2^32. So do those of Solvers.Statement:
- No theorem bounds Y or Z. They are the advantages of these circuits, and not the best advantages at these counts.
- SelfTargetMSIS is the form with the verifier's two calls of H and 256 bytes for SampleInBall, and no theorem takes the circuits
to the published form. At 4 q and 4 d that step would cost 2^-56 for each key at the cap on M, so 2^-33 at 2^23 keys, and it
would be void there from q = 2^117 or h = 2^119. It is not priced at 6 q.
- The KEM is the kit's, and no theorem ties it to FIPS 203. Its game has up to 2^20 keys and 2^39 challenges. The calls of
encapsulation and decapsulation are not among the counts here, and SolversNamed bounds them by 2^33 (M + 2) for the run of the
layers, which is at most 2^86.
- Calls are counted and work is not. Private oracles assume a quantum-secure pseudorandom function with no term, draws are exact,
and data lie in quantum-accessible memory.

A program that refuses each start meets the bounds too, so their force lies in Controls.signer_follows, by which each reply of
the translated code is the game's up to a stop. No theorem takes the code past the first message of a run. -/
open MoulinMajority MoulinMajority.OnBytes MoulinMajority.ManyKeys
noncomputable section
namespace Refine.MoulinMajorityFull.Stock.Circuits
open Common Moulin.Proof moulin_majority_full.ring
open Shared.Gauss (selfTarget)
variable {G : Setup}

/-! ## The attacker that does not call SHAKE128 -/
/-- The last step of the relay. It decodes the forgery, makes no call, and ends as the relay of the other bounds does. -/
def decoding (o : Forgery G) : St G → Dn G Aim := finCombined o.read
/-- The layers of the solver against ML-KEM with many keys. -/
abbrev kemLayers (k : Kit G) (N : ℕ) := overKem k N decoding (toMany k)
/-- The layers of the solver of MLWE for key number κ, over the light simulator. -/
abbrev mlweLayers (k : Kit G) (N κ : ℕ) := overIdeal k N decoding (LightSimulator.deciding G κ)
/-- The layers of the solver of SelfTargetMSIS for key number κ, over the light simulator. -/
abbrev sisLayers (k : Kit G) (N κ : ℕ) := overIdeal k N decoding (LightSimulator.solving G κ)

/-- Registers for the circuits exist. For each choice of them, the circuits around A have the stated counts of calls, and claim holds
whenever Z bounds the advantage of the circuit against ML-KEM and Y the sum of the advantages of the two circuits for each key. -/
def AtCircuits (k : Kit G) (N : ℕ) (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Forgery G)) (q d h M : ℕ)
    (claim : ℝ → ℝ → Prop) : Prop :=
  let Kem := Coding (kemLayers k N) fun _ => false
  let Mlwe (κ) := Coding (mlweLayers k N κ) fun _ => false
  let Sis (κ) := Coding (sisLayers k N κ) fun _ => true
  let n := ownIdeal M + 2 * h; let n' := ownKem M + 2 * h
  (Nonempty Kem ∧ ∀ κ, Nonempty (Mlwe κ) ∧ Nonempty (Sis κ)) ∧ ∀ (kem : Kem) (mlwe : ∀ κ, Mlwe κ) (sis : ∀ κ, Sis κ),
    kem.Serves A q d n' ∧ (∀ κ, (mlwe κ).Serves A q d n ∧ (sis κ).Serves A q d n) ∧
    ∀ Y Z : ℝ, cca k.K (Hosts k) k.m (kem.player A n') ≤ Z →
      (∀ κ < G.maxKeys, Chain.mlwe ((mlwe κ).player A n) + selfTarget ((sis κ).player A n) ≤ Y) → claim Y Z
/-- The same for a classical attacker, with Y and Z read at the runs of these layers around it. -/
def OverLayers (k : Kit G) (N : ℕ) (A : Attacker G (Forgery G)) (claim : ℝ → ℝ → Prop) : Prop :=
  ∀ Y Z : ℝ, cca k.K (Hosts k) k.m ((kemLayers k N).run A) ≤ Z →
    (∀ κ < G.maxKeys, Chain.mlwe ((mlweLayers k N κ).run A) + selfTarget ((sisLayers k N κ).run A) ≤ Y) → claim Y Z
/-- Both readings for a classical attacker with h calls. The second takes it as a quantum one with no quantum call, and so counts the
calls of the solvers. -/
def Classically (k : Kit G) (N : ℕ) (A : Attacker G (Forgery G)) (h M : ℕ) (claim : ℝ → ℝ → Prop) : Prop :=
  OverLayers k N A claim ∧ AtCircuits k N (lifted A) 0 0 h M claim

/-- OnCode with its premise on the solvers read at the circuits, and for classical attackers also at the runs of the same layers. -/
def OnCode (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok → k.Takes →
    Caps k (sent M) → Reach k M → ∀ r,
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Forgery G)) (q d h : ℕ), A.Caps Move.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends Move.isOra A.shadow M → AtCircuits k N A q d h M fun Y Z =>
      chance k N (P G) r (Defeated k) A.shadow ≤ bound k (Mix.mixed q d h) q d h M Y Z) ∧
  ∀ (A : Attacker G (Forgery G)) h, (∀ i, Law.Calls Move.isOra (A i) h) → h + own M ≤ 2 ^ 180 → Sends Move.isOra A M →
    Classically k N A h M fun Y Z => chance k N (P G) r (Defeated k) A ≤ bound k (Gains.counted h) 0 0 h M Y Z
/-- PlainFor, read in the same way. -/
def PlainFor (win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop) (N : ℕ)
    (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok → k.Takes →
    Caps k (sent M) → Reach k M → keyClash k ≤ 1 / 2 ^ 200 → ∀ r,
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Forgery G)) (q d h : ℕ), A.Caps Move.isOra 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends Move.isOra A.shadow M → AtCircuits k N A q d h M fun Y Z =>
      chance k N (P G) r (win k) A.shadow ≤ plainBound q d h M G.maxKeys Y Z) ∧
  ∀ (A : Attacker G (Forgery G)) (h : ℕ), (∀ i, Law.Calls Move.isOra (A i) h) → h + own M ≤ 2 ^ 180 → Sends Move.isOra A M →
    Classically k N A h M fun Y Z => chance k N (P G) r (win k) A ≤ plainBound 0 0 h M G.maxKeys Y Z
/-- The bound of OnCode, and the plain bound for the five verdicts of Plain. -/
structure Bounds (N : ℕ) (P : (G : Setup) → Program G) : Prop where
  onCode : OnCode N P
  defeated : PlainFor Defeated N P
  forged : PlainFor Forged N P
  unbacked : PlainFor ForgesUnbacked N P
  underapproved : PlainFor Forges N P
  unapproved : PlainFor ForgesUnapproved N P

/-! ## Uniform streams under ExpandA -/
/-- The layer that answers a call of SHAKE128 by one call for the matrix and one private stream. Its run is narrowed. -/
abbrev narrowing (G : Setup) (α : Type) :=
  ExpandA.narrow (Party G → Bytes) Move.Reply α (fun _ : Move G => True) (fun rho => .ora (.a rho)) fun _ a => a
section
variable {α β Q I' Q' : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer (Party G → Bytes) R α I' R' β} {o' : Q' → Bool}
  (c : Coding L o') (A : Quantum.Attacker (Party G → Bytes) Q R α)
/-- The circuit that L makes of A if L answers an oracle call by up to three calls, with at most n classical calls. -/
def wider (n : ℕ) := Hop.general L o' A c.cut n 3 c.code
/-- That circuit as a player of the solver's game, once its private oracles are drawn. -/
def widerPlayer (n : ℕ) (i : I') : Prog Q' R' β := aside L.ν ((wider c A n).shadow i)
/-- The circuit is of the usual model, with 6 q quantum calls in depth 6 d and n classical calls, and its player acts on tables as
the run of L around the shadow of A. -/
def WiderServes (q d n : ℕ) : Prop := (wider c A n).Usual (Sum.elim o' fun _ => true) c.code (6 * q) (6 * d) n ∧
  ∀ i, Quantum.SameOnTables o' (L.run A.shadow i) (widerPlayer c A n i)
end
/-- AtCircuits for an attacker that also calls SHAKE128. Each solver has the layer narrowing on top. -/
def AtWiderCircuits (k : Kit G) (N : ℕ)
    (A : Quantum.Attacker (Party G → Bytes) (Ask G) (ExpandA.Ask.Reply Move.Reply) (Forgery G)) (q d h M : ℕ)
    (claim : ℝ → ℝ → Prop) : Prop :=
  let Kem := Coding ((narrowing G _).comp (kemLayers k N)) fun _ => false
  let Mlwe (κ) := Coding ((narrowing G _).comp (mlweLayers k N κ)) fun _ => false
  let Sis (κ) := Coding ((narrowing G _).comp (sisLayers k N κ)) fun _ => true
  let n := ownIdeal M + 3 * h; let n' := ownKem M + 3 * h
  (Nonempty Kem ∧ ∀ κ, Nonempty (Mlwe κ) ∧ Nonempty (Sis κ)) ∧ ∀ (kem : Kem) (mlwe : ∀ κ, Mlwe κ) (sis : ∀ κ, Sis κ),
    WiderServes kem A q d n' ∧ (∀ κ, WiderServes (mlwe κ) A q d n ∧ WiderServes (sis κ) A q d n) ∧
    ∀ Y Z : ℝ, cca k.K (Hosts k) k.m (widerPlayer kem A n') ≤ Z →
      (∀ κ < G.maxKeys, Chain.mlwe (widerPlayer (mlwe κ) A n) + selfTarget (widerPlayer (sis κ) A n) ≤ Y) → claim Y Z
/-- A classical attacker that also calls SHAKE128, as a quantum one with no register. -/
def liftedReader (A : Reader G (Forgery G)) : Quantum.Attacker (Party G → Bytes) (Ask G) (ExpandA.Ask.Reply Move.Reply) (Forgery G) :=
  ⟨{ X := Unit, V := ZMod 2, W := Unit, K := 0 }, fun _ => 1, fun i => Quantum.after (A i) .ret⟩
/-- The number c is at most the bound b, and at most the plain bound p if host keys are equal with chance at most 2^-200. Both
have the term for a stream that runs out. -/
def Within (k : Kit G) (c b p : ℝ) : Prop := c ≤ b + 30 / 2 ^ 1144 ∧ (keyClash k ≤ 1 / 2 ^ 200 → c ≤ p + 30 / 2 ^ 1144)
/-- OnStreams with its premise on the solvers read at these circuits, and for classical attackers also at the runs of the layers
around narrowed A. -/
def OnStreams (N : ℕ) (P : (G : Setup) → Program G) : Prop := ∀ (G : Setup) (k : Kit G) (M : ℕ), k.Ok → k.Takes →
    Caps k (sent M) → Reach k M → ∀ r, let o : Ask G → Bool := ExpandA.Ask.isOra Move.isOra
  (∀ (A : Quantum.Attacker (Party G → Bytes) (Ask G) (ExpandA.Ask.Reply Move.Reply) (Forgery G)) (q d h : ℕ), A.Caps o 1 q d h →
    q ≤ 2 ^ 180 → d ≤ 2 ^ 32 → h + own M ≤ 2 ^ 180 → Sends o A.shadow M → AtWiderCircuits k N A q d h M fun Y Z =>
      Within k (streamChance k N (P G) r (Defeated k) A.shadow) (bound k (Mix.mixed q d h) q d h M Y Z)
        (plainBound q d h M G.maxKeys Y Z)) ∧
  ∀ (A : Reader G (Forgery G)) (h : ℕ), (∀ i, Law.Calls o (A i) h) → h + own M ≤ 2 ^ 180 → Sends o A M →
    let claim (Y Z : ℝ) := Within k (streamChance k N (P G) r (Defeated k) A) (bound k (Gains.counted h) 0 0 h M Y Z)
      (plainBound 0 0 h M G.maxKeys Y Z)
    OverLayers k N (narrowed A) claim ∧ AtWiderCircuits k N (liftedReader A) 0 0 h M claim

/-! ## The claims on the translated code -/
/-- With 64-bit words the claim holds on the translated Signer, at each outside class with the game's tables and lawful reductions
mod P, and at heldExt, which needs no such premise (Main.Held says in what sense). -/
def OnSigner (claim : ℕ → ((G : Setup) → Program G) → Prop) : Prop := System.Platform.numBits = 64 →
  (∀ E : Tables → Rust.Ext, (∀ g, (E g).toTables = g) → (∀ g, HeldLaws (E g)) → ∀ N, claim N fun G => signerProgram (G := G) E) ∧
  ∀ (C : ∀ g, Calls g) N, claim N fun G => signerProgram (G := G) (heldExt C)
/-- The bounds at circuits, where the attacker does not call SHAKE128 and no stream under ExpandA runs out. -/
def Claim : Prop := OnSigner Bounds
/-- The bounds at circuits on uniform streams. -/
def StreamsClaim : Prop := OnSigner OnStreams
/-- A program meets a bound of this file exactly if it meets the bound of the same name over the shadow. So a program that fails one
of those bounds fails here too. -/
def SamePrograms : Prop := ∀ (N : ℕ) (P : (G : Setup) → Program G), (OnCode N P ↔ Stock.OnCode N P) ∧
  (∀ win : ∀ {G : Setup} {P : Program G}, Kit G → (g : Tables) → Forgery G → World P g → Prop, PlainFor win N P ↔ Stock.PlainFor win N P) ∧
  (OnStreams N P ↔ Stock.OnStreams N P)
/-- The premise on the circuits is the premise Solved over the shadow, with and without calls of SHAKE128. The first two fields say
that the circuits have the stated counts and give the same claims. The next two say that, at each choice of registers, values of
Y and Z bound the advantages of the circuits exactly if they bound those over the shadow. The last says the same of the runs of
the layers. This carries IdleMet to the circuits. -/
structure SamePremiseAt (k : Kit G) (N M q d h : ℕ) : Prop where
  circuits : ∀ A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Forgery G), A.Caps Move.isOra 1 q d h →
    Sends Move.isOra A.shadow M → ∀ claim, AtCircuits k N A q d h M claim ↔ ∀ Y Z, Solved k N (reading A.shadow) Y Z → claim Y Z
  wider : ∀ A : Quantum.Attacker (Party G → Bytes) (Ask G) (ExpandA.Ask.Reply Move.Reply) (Forgery G),
    A.Caps (ExpandA.Ask.isOra Move.isOra) 1 q d h → Sends (ExpandA.Ask.isOra Move.isOra) A.shadow M → ∀ claim,
    AtWiderCircuits k N A q d h M claim ↔ ∀ Y Z, Solved k N (reading (narrowed A.shadow)) Y Z → claim Y Z
  choice : ∀ A : Quantum.Attacker (Party G → Bytes) (Move G) Move.Reply (Forgery G), A.Caps Move.isOra 1 q d h →
    Sends Move.isOra A.shadow M → ∀ (kem : Coding (kemLayers k N) fun _ => false) (mlwe : ∀ κ, Coding (mlweLayers k N κ) fun _ => false)
      (sis : ∀ κ, Coding (sisLayers k N κ) fun _ => true) Y Z, let n := ownIdeal M + 2 * h
    Solved k N (reading A.shadow) Y Z ↔ cca k.K (Hosts k) k.m (kem.player A (ownKem M + 2 * h)) ≤ Z ∧
      ∀ κ < G.maxKeys, Chain.mlwe ((mlwe κ).player A n) + selfTarget ((sis κ).player A n) ≤ Y
  widerChoice : ∀ A : Quantum.Attacker (Party G → Bytes) (Ask G) (ExpandA.Ask.Reply Move.Reply) (Forgery G),
    A.Caps (ExpandA.Ask.isOra Move.isOra) 1 q d h → Sends (ExpandA.Ask.isOra Move.isOra) A.shadow M →
    ∀ (kem : Coding ((narrowing G _).comp (kemLayers k N)) fun _ => false)
      (mlwe : ∀ κ, Coding ((narrowing G _).comp (mlweLayers k N κ)) fun _ => false)
      (sis : ∀ κ, Coding ((narrowing G _).comp (sisLayers k N κ)) fun _ => true) Y Z, let n := ownIdeal M + 3 * h
    Solved k N (reading (narrowed A.shadow)) Y Z ↔ cca k.K (Hosts k) k.m (widerPlayer kem A (ownKem M + 3 * h)) ≤ Z ∧
      ∀ κ < G.maxKeys, Chain.mlwe (widerPlayer (mlwe κ) A n) + selfTarget (widerPlayer (sis κ) A n) ≤ Y
  layers : ∀ (A : Attacker G (Forgery G)) claim, OverLayers k N A claim ↔ ∀ Y Z, Solved k N (reading A) Y Z → claim Y Z
/-- This holds on each well-formed setup. -/
def SamePremise : Prop := ∀ (G : Setup) (k : Kit G) (N M q d h : ℕ), k.Ok → SamePremiseAt k N M q d h
end Refine.MoulinMajorityFull.Stock.Circuits
