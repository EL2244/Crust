import MoulinMajority.Strong.Statement
/-! # Strong unforgeability by marks

The mark of a signature is its c̃. Here a release excuses only the mark that its attempt picked, and only once. The adversary names a
message with a list of distinct signatures that Verify_internal accepts. It wins if one of them has a mark that no attempt released on
this message picked, or if two of them have one mark. Model, releases, solvers and loss are those of `Strong/Statement`. The chance that
two released attempts pick one mark at two points, under 2^-246 at 2^64 attempts, lies within the term 2^-133.

A mark is excused at the first honest share of b with b = 1, before any honest share of z. So this is not the strong form of
`Common.Threshold`, which reads a release at a party's last message, and no theorem joins the two. `Marks/Counts` shows that a release
excuses one mark at most for each μ, but for 2^-329 a run. The pick is recomputed here from the true commitment, and no claim equates it
with the one that honest parties hold. MSIS is a term of its own, and no claim ends in the stock
signer's strong game. The bounds say nothing from about 2^256 calls on in the classical claims, or 2^170 classical or sequential quantum calls in
the quantum ones, which rest on `Strong.solvers_are_algorithms`, and for the lattice ending on the ladder's two further reductions. The terms of the keys pass 1 sooner, at the counts that `Strong/Statement` estimates. The quantum term for a collision
on μ is about 2^-125 at 2^128 sequential calls. SampleInBall reads at most 256 bytes (`Model/ShortChallenge`, which covers single forgeries). -/
noncomputable section
namespace MoulinMajority.Strong.Marks
open Common Classical Finset Moulin.Proof
open Shared.Games
open Moulin.Proof.Box (Ora Caps KeyState Attempt)
variable {G : Setup}

/-- The signatures are distinct, and one has a mark outside those that E lists for μ, or two have one mark. -/
def Beats (E : Bytes → Prop) (l : List Sig) : Prop := l.Nodup ∧ ((∃ σ ∈ l, ¬ E σ.ct) ∨ ∃ σ ∈ l, ∃ σ' ∈ l, σ ≠ σ' ∧ σ.ct = σ'.ct)

/-! ## The ideal signer -/
/-- The key number, and μ with the picked mark, of an attempt whose release shows a response. -/
def shown (l : List KeyState) : (x : IdealSigner.Call) → x.Reply → List (ℕ × Bytes)
  | .under κ (.use (.release no i)), some (some _) => match (l[κ]?.bind (·.tries.get no i)).map Attempt.stage with
    | some (.gated mu _ (some p) ..) => [(κ, mu ++ p.ct)]
    | _ => []
  | _, _ => []
def idealWins (o : ℕ × Many) (σ : List KeyState × List (ℕ × Bytes)) : Box.X Bool := (σ.1[o.1]?.bind (·.live)).elim (pure false) fun k => do
  let ok ← o.2.2.mapM (KeyOnly.accepts (fun y => call (Ora.h y)) 55 k.1 o.2.1); let mu ← digest (fun y => call (Ora.h y)) k.1 o.2.1
  pure (decide ((∀ v ∈ ok, v) ∧ Beats (fun ct => (o.1, mu ++ ct) ∈ σ.2) o.2.2))
def idealGame (C : Caps) : Game Unit IdealSigner.Call.Reply (ℕ × Many) := .on Ora.law (pure ((), [], []))
  (fun x (σ : List KeyState × List (ℕ × Bytes)) =>
    (fun y => (y.1, y.2, shown σ.1 x y.1 ++ σ.2)) <$> IdealSigner.answer C (IdealSigner.step C) x σ.1) idealWins

/-! ## The protocol -/
/-- The values at 0 that the honest parties' points fix, in the batch of run a. -/
def secrets (s : State G) (a : OnlineRun G) : OutputShares := secretOf a.transcript.task.parties a.transcript.task.f fun j =>
  (s.runs.find? fun b => b.party = j ∧ b.own.1 = a.own.1).elim 0 (·.own.2)
/-- Each run that sent its shares of the commitments, with the matrix and the public parts that it named, for each attempt. -/
def opened (s : State G) : List (OnlineRun G × Mat × (ℕ → Vec 6 Fq) × ℕ) := s.runs.flatMap fun a => a.log.flatMap fun e =>
  match e.1.step with
  | .w A part => (List.range 32).map fun τ => (a, A, part, τ)
  | _ => []
/-- The pick of each such attempt on μ, from the true commitment: the honest parties' nonce under A, plus the public part. -/
def picks (s : State G) (mu : Bytes) : Box.X (List (OnlineRun G × ℕ × Option Pick)) := (opened s).mapM fun (a, A, part, τ) =>
  (a, τ, ·) <$> pickOffset a.transcript.task.row hash A mu (enc' 14 (imageOf A (fun k => (secrets s a (.nonce τ) k).2) + part τ))
/-- The mark ct was picked by an attempt that was released under the key number, in a signed phase on the message m, or on μ. -/
def Excused (onMu : Bool) (s : State G) (keyNo : ℕ) (m mu : Bytes) (l : List (OnlineRun G × ℕ × Option Pick)) (ct : Bytes) : Prop :=
  ∃ y ∈ s.sessions, y.1 = keyNo ∧ (if onMu then y.2.2.2 = mu else y.2.2.1 = m) ∧ s.Signed y.2.1 ∧ ∃ a τ p, (a, τ, some p) ∈ l ∧
    p.ct = ct ∧ a.transcript.task = y.2.1.task ∧ y.2.1.past <:+ a.transcript.past ∧ Released s y.2.1 (a.own.1, τ)
def wins (onMu : Bool) (o : ℕ × Many) (s : State G) : Box.X Bool := s.stored[o.1]?.elim (pure false) fun (_, key, _) => do
  let pk := key.pk (← call (Ora.a key.rho))
  let ok ← o.2.2.mapM (KeyOnly.accepts hash 55 pk o.2.1); let mu ← digest hash pk o.2.1; let l ← picks s mu
  pure (decide ((∀ v ∈ ok, v) ∧ Beats (Excused onMu s key.keyNo o.2.1 mu l) o.2.2))
def forgery (G : Setup) (A : Adversary G (ℕ × Many)) : ℝ := (game (wins false)).chance A

/-! ## The claims -/
/-- The simulation keeps the released marks. -/
def Simulated : Prop := ∀ (G : Setup) (A : Adversary G (ℕ × Many)), G.Ok →
  (game (wins true)).chance A ≤ checkError G + samplerFactor G * (idealGame G.caps).chance ((simulator G).run A)
/-- The bound at the ideal signer by marks, in the form of `Strong.Ideal.Classical` and `Strong.Ideal.Quantum`. -/
def IdealClassical : Prop := ∀ C B n M, Ideal.Sizes C M → n ≤ 2 ^ 260 → (∀ i, Law.Calls IdealSigner.Call.isOra (B i) n) →
  Common.Sends IdealSigner.Call.isOra B M → (Marks.idealGame C).chance B ≤ Ideal.bound C B ((n + 2 ^ 68 * (M + 8)) / 2 ^ 512)
def IdealQuantum : Prop := ∀ C (B : Quantum.Attacker Unit IdealSigner.Call IdealSigner.Call.Reply (ℕ × Many)) n d h M, Ideal.Sizes C M →
  n + d + h ≤ 2 ^ 260 → B.Caps IdealSigner.Call.isOra 1 n d h → Common.Sends IdealSigner.Call.isOra B.shadow M →
  (Marks.idealGame C).chance B.shadow ≤ Ideal.bound C B.shadow ((Gains.quantum n d h).search 1 (2 ^ 68 * (M + 8)) (1 / 2 ^ 512))
/-- A forgery in the sense of `MoulinMajority.forgery` is a win here, as a list of one signature. -/
def Stronger : Prop := ∀ G (A : Adversary G Win), MoulinMajority.forgery G A ≤ forgery G fun i => asList <$> A i
/-- From key-only forgery of stock ML-DSA-65 with t shown, and from its MSIS instance. -/
def Unforgeable : Prop := ∀ G A n M, Classical G A n M →
  forgery G A ≤ loss G A (fun κ => World.rom.nma65 true (forger G.caps (inner G κ A)) + fixedPoint n M) + collision n M
/-- From EUF-CMA of the stock signer with the standard's public key, as in `MoulinMajority.UnforgeableFromStock`, and from MSIS. The reduction asks
for 2^38 signatures and solves linear inequalities. -/
def UnforgeableFromStock : Prop := ∀ G A n M, Classical G A n M → ∀ L pre S, 814 ≤ L → L ≤ 2 ^ 64 →
  forgery G A ≤ loss G A (fun κ => World.rom.euf65 false L (LowBits.reduce .rom pre S (2 ^ 38)
    (LowBits.silent .rom (forger G.caps (inner G κ A)))) + 1 / 2 ^ 199 + fixedPoint n M) + collision n M
/-- From ML-DSA-65's own instances of MLWE, SelfTargetMSIS and MSIS. -/
def UnforgeableFromLattices : Prop := ∀ G A n M, Classical G A n M → let B κ := forger G.caps (inner G κ A)
  forgery G A ≤ loss G A (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (B κ)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (B κ)) + fixedPoint n M) + collision n M
/-- Against an adversary with n calls in superposition, in d layers, and h classical calls. -/
def UnforgeableQuantum : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply (ℕ × Many)) (n d h M : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  forgery G A.shadow ≤ loss G A.shadow (fun κ => World.rom.nma65 true (forger G.caps (inner G κ A.shadow)) +
    v.search 1 (2 ^ 73 * (M + 2)) (1 / 2 ^ 512)) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
/-- The same from ML-DSA-65's own instances of MLWE, SelfTargetMSIS and MSIS. -/
def UnforgeableQuantumFromLattices : Prop := ∀ (G : Setup) (A : Quantum.Attacker Unit (Move G) Move.Reply (ℕ × Many)) (n d h M : ℕ), G.Ok →
  Clean.Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  let B κ := forger G.caps (inner G κ A.shadow)
  forgery G A.shadow ≤ loss G A.shadow (fun κ => World.rom.mlwe65 (Ladder.toMlwe .rom true 55 (B κ)) +
    World.rom.stmsis65 (Ladder.toStmsis .rom true (B κ)) + v.search 1 (2 ^ 73 * (M + 2)) (1 / 2 ^ 512)) +
    v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
end MoulinMajority.Strong.Marks
