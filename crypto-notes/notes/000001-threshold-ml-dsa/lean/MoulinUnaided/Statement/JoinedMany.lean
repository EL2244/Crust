import MoulinUnaided.Statement.JoinedQuantum
import MoulinUnaided.Statement.ManyQuantum
/-! # Unaided Moulin on the lattice engine, with many key generations

This is the game of `Joined` with up to `G` key generations on the engine (`G` is `Q_kg`). Each one makes a key of its own,
and a forgery under any of them counts. The scheme's terms are paid once for each guess of the attacked key, as in `ManyKeys`.

*A difference from the specification.* Each membership has an escrow matrix of its own, so the engine's terms stand outside
the sum, and they grow with the number of memberships. The specification gives key generations their matrices by index
alone, and Theorem 1 of proofs/moulin-unaided.md pays the engine's terms once for each guess of the key generation, a factor `G`. That form is not proved
here. All else is as `Joined` and `JoinedQuantum` list it: the board is ideal, committees and corrupt parties are fixed before
the game, and a request names one attempt. The added terms of the quantum bound have the range that `ManyQuantum` gives. Born's rule and the usual model are stated for one key and not again here. -/
noncomputable section
namespace MoulinUnaided.Joined.Many
open Common Common.Threshold Moulin Finset Classical Function
open Moulin.Engine (Tossed)
open MoulinUnaided.Layout (unlisted)
open IdealSigner (Oracle)
variable (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ)

/-- Names a session, under the cap `G` on key generations. -/
def name (b : Prep) (sid : ℕ) (t : Task) : Prep := b.nameUpTo G Q (· ∈ C) sid t ⟨0, 0, 0, 0, 0, 0, 0⟩
def Takes (b : Prep) (sid : ℕ) (t : Task) : Prop := b.named sid = none ∧ ((name G Q C b sid t).named sid).isSome
/-- A new session enters, with the parties' parts drawn from `p` and the live attempts `L`. -/
def admit (sid : ℕ) (t : Task) (L : Slot → Prop) (p : PMF (ℕ → Fetched)) (w : (after Q Z C R).σ) :
    Prog Oracle Oracle.Answer (Option Unit × (after Q Z C R).σ) := let g := w.1.1; let b := g.shared.1.1
  if Takes G Q C b sid t then (fun f => (some (), ({ g with shared := (({ name G Q C b sid t with drawn := update b.drawn sid (some f) }, 0),
    g.shared.2) }, update w.1.2 sid L), w.2)) <$> sample p
  else pure (some (), w)
/-- The game after the final check. The functionality draws by `redrawn`. -/
def later : Engine.After (rest Q Z C R).face (Forgery τ) := { after Q Z C R with
  enter v e := admit G Q Z C R v.sid (taskOf v.key e.t) (Live e.t (unlisted e.told)) (handed v (Engine.honestPart e))
  answer := fun
    | .inr (some v, .final a u out), w => if Engine.Consistent layout w.2 a u out then
        admit G Q Z C R v.sid (taskOf v.key a.t) (Live a.t (unlisted out.told)) (redrawn v a u out) w else pure (none, w)
    | x, w => (after Q Z C R).answer x w }
/-- The translator of `Joined`, under the same cap. -/
def translator : (x : (rest Q Z C R).Call) → Lives × Tossed (Z.setup C R) × Prep →
    Prog (Move (scheme Q)) Move.Reply ((rest Q Z C R).Reply x × Lives × Tossed (Z.setup C R) × Prep)
  | .inr (some v, .final a u out), w => let t := taskOf v.key a.t
    if Engine.Consistent layout w.2.1 a u out then
      if Takes G Q C w.2.2 v.sid t then do
        let _ ← call (Move.ideal (S := scheme Q) none (.inl (.name v.sid t (names v a u out))))
        pure (some (), update w.1 v.sid (Live a.t (unlisted out.told)), w.2.1, name G Q C w.2.2 v.sid t)
      else pure (some (), w)
    else pure (none, w)
  | x, w => Joined.translator Q Z C R x w
variable {Q Z C R} (n : ℕ) (A : Attacker Q Z C R)
def translate (B : (rest Q Z C R).I → Prog (rest Q Z C R).Call (rest Q Z C R).Reply (Forgery τ)) :
    Adversary (many G Q) (Forgery τ) := fun i =>
  (Prod.fst <$> (B i).serve (translator G Q Z C R) (fun _ _ => False, [], .empty)).via toMany
def reduce : Adversary (many G Q) (Forgery τ) :=
  translate G (Z := Z) (C := C) (R := R) ((Engine.simulator (F := (rest Q Z C R).face) (rules n)).run A)
/-- The chance of a forgery under any key, for at most `n` runs of the engine. -/
def forgery : ℝ := ((later G Q Z C R).real (rules n)).chance A
/-- The bound, if `x` bounds the chance in the scheme's game. -/
def total (x : ℝ) : ℝ := (later G Q Z C R).trapdoorTerms (rules n) A + Engine.soundnessError n +
  Engine.factor n * ((later G Q Z C R).hidingTerms (rules n) A + x)

/-- **The functionality shows no more than the preprocessing of the scheme with many keys.** -/
def Translates : Prop := ∀ (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) B,
  (later G Q Z C R).ideal.chance B ≤ forgeryMany G Q C (translate G B)
/-- **With one key generation this is the game of `Joined`.** -/
def OneKey : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery 1 n A = Joined.forgery Q n A
/-- **A forger under any key gives forgers against the scheme with one key**, one for each guess. -/
def ToScheme : Prop := ∀ (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R), Z.Ok C →
  forgery G n A ≤ total G n A (∑ g ∈ range G, MoulinUnaided.forgery Q C (atKey g C (reduce G n A)))
/-- **Down to the engine's LWE problems, and to MLWE and SelfTargetMSIS or key-only forgery for each guess.** The adversary
makes `k` calls of the oracles and `M` other moves. -/
def Secure : Prop := ∀ (G : ℕ) (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) (A : Attacker Q Z C R) α k M, Z.Ok C →
  Q.names = 1 → IdealSigner.Range Q.signer α → (∀ i, Law.Calls (isOracle Q) (A i) k) → Sends (isOracle Q) A M →
  k + 1155 * M ≤ 2 ^ 256 → let B g := reduction Q C (atKey g C (reduce G n A)); let bound := IdealSigner.bound Q.resharings Q.attempts α
  forgery G n A ≤ total G n A (∑ g ∈ range G, bound (IdealSigner.toLattices Q.signer (B g)) + G * Q.extra (k + 39 * M) (2 * M)) ∧
  forgery G n A ≤ total G n A (∑ g ∈ range G, bound (IdealSigner.toForgery Q.signer (B g) + hashed (k + 39 * M) (2 * M) / 2 ^ 512) +
    G * Q.extra (k + 39 * M) (2 * M))

/-! ## Quantum adversaries -/
section
open _root_.Quantum Joined.Quantum
variable (Q Z C R) in
/-- The reduction to the scheme with many keys as code. -/
def code : Code (Start Q Z C R) (Engine.Move.Reply (F := (rest Q Z C R).face)) (Forgery τ) MoulinUnaided.Quantum.Start
    (Move.Reply (S := many G Q)) (Forgery τ) where
  σ := (Joined.Quantum.code Q Z C R n).σ
  first i := ((fun r => (r.1.1, r.1.2, r.2)) <$> (calling Q Z C R do
    let s ← Engine.crs; let π ← Engine.trapdoor; pure ((i, s.withTrapdoor π), (s.withTrapdoor π, π), ⟨[], [], [], []⟩)).serve
      (translator G Q Z C R) (fun _ _ => False, [], .empty)).via toMany
  host x u := ((fun r => (r.1.1, r.1.2, r.2)) <$> (calling Q Z C R ((fun r => (r.1, u.1.1, r.2)) <$>
    Engine.answer (rules n) u.1.1.1 (Engine.hybrid (rules n) u.1.1.1 u.1.1.2 n) x u.1.2)).serve (translator G Q Z C R) u.2).via toMany
  last f _ := pure f
/-- The quantum forger against the scheme with many keys. It stops with `f` on branches of weight 0. -/
def lifted (𝒜 : Forger Q Z C R) (f : Forgery τ) (h : ℕ) : MoulinUnaided.Quantum.ManyForger G Q :=
  (𝒜.inside (code G Q Z C R n)).trimmed Move.isOracle f h
/-- **A quantum forger under any key.** The reduction and the engine's solvers are quantum programs with the adversary's quantum
calls and layers, and the scheme's terms are paid once for each guess. -/
def QuantumSecure : Prop := ∀ G Q Z C R n (𝒜 : Forger Q Z C R) f α q d h M, Z.Ok C → Q.names = 1 → IdealSigner.Range Q.signer α →
  Counts 𝒜 q d h M → q + h + 1155 * M ≤ 2 ^ 256 → let B := lifted G n 𝒜 f h; let K := later G Q Z C R
  (B.Caps Move.isOracle 1 q d h ∧ Sends Move.isOracle B.shadow M ∧ ∀ i, Same (reduce G n 𝒜.shadow i) (B.shadow i)) ∧
  ((∀ r, Runs 𝒜 (K.forTrapdoor (rules n) r) q d h M) ∧ ∀ i back, Runs 𝒜 (K.solving (rules n) i back Engine.forCk) q d h M ∧
    (∀ j, Runs 𝒜 (K.solving (rules n) i back (Engine.forRk j)) q d h M) ∧ Runs 𝒜 (K.solving (rules n) i back Engine.forUk) q d h M ∧
    Runs 𝒜 (K.solving (rules n) i back Engine.forSk) q d h M) ∧
  forgery G n 𝒜.shadow ≤ total G n 𝒜.shadow (∑ g ∈ range G, IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer
    (MoulinUnaided.Quantum.circuit Q C (MoulinUnaided.Quantum.guessing g C B f h M) (h + 39 * M) (2 * M)).shadow) +
      G * MoulinUnaided.Quantum.added Q q d (h + 39 * M) (2 * M))
end
end MoulinUnaided.Joined.Many
