import Common.Channels.Quantum.Statement.Simulator
import Common.Hops.Statement.Reduction
/-! # Pads, echoes and hash commitments realize the board against quantum adversaries

This is the claim of `Common.Channels` for an adversary that calls `G` and the protocol's random oracles in superposition,
in `q` quantum calls over `d` layers and `h` classical calls. Its other moves are classical: the steps that it starts at
honest parties, its calls of the ideal resources, and the keys that it names.

*The simulator.* The classical simulator looks a corrupt party's committed value up in the table of `G`, which fails once
the adversary reads `G` in superposition. The simulator of `Statement/Simulator` makes the pad a function of the
fingerprint, and so computes the value from the commitment alone. It answers a quantum call by at most two calls of its
private functions, with no draw and no change of state, so around a quantum adversary it is a quantum program with the
adversary's own registers, slots and layers (`Named`). `Statement/Solvers` names the solvers against the PRF and the digest
in the same way, shows that the chance of a shadow in the real game is the chance by Born's rule, and states the claim for forgeries.

*The bound* has the root form `Near` of one-way to hiding, `√real ≤ √(ideal + extra) + root`, where `real` is the chance on
real messages less the PRF and digest terms of the classical claim. Two steps count calls of `G`.
* *Hiding.* An honest commitment is a uniform pair plus its value. In the real game `G` answers that pair at the secret
  opening `r` from the start, and in the next game only from the release on. The two games differ at openings that are not
  released, which nothing shows. A point names its context and party, and so one opening, so a guess hits with chance
  `1/|Rnd|` however many commitments are open. The simulator writes the pair at the release, and this step pays for
  that, so there is no further term for reprogramming.
* *Binding.* The pad becomes a function of the fingerprint (`SmallRange`, at `M = |Fp|`). After that step a corrupt
  commitment has one value, so binding has no further term.

*Limits.* The term on fingerprints is cubic in classical calls as well. With fingerprints of 512 bits, `Realizes` and the claim
for forgeries end near `2^170` classical or `2^169` quantum calls. `Deep` ends near `2^168` classical calls, and near `2^167` quantum calls at free
depth or `2^219` at `2^64` layers. `Counted` reaches further for classical adversaries. The figures cover the terms of the channels
alone. The PRF and digest terms depend on sizes that are free here: against keys of 256 bits a key search with `2^140` steps
in `2^64` layers gains about `2^-50`, and with free depth it succeeds near `2^127` steps (an estimate, not a claim). The
simulator's private functions are read in superposition. A solver with no such oracles needs a PRF that is secure against
quantum calls, or a hash family whose independence is twice the number of calls, with work near the square of that and a
cut on the inputs that is not stated here. It also reads the written values from memory at superposed addresses.

*Ideal here, as in the classical claim:* the keys of honest pairs, the coins, and `G`. The protocol's oracles are random
oracles. *Left out:* all that `Common.Channels` leaves out but for quantum calls (how pairs get keys, corruption during the
game, goals that read the parties' states, faults of machines), quantum messages to honest parties, and gates, time and
memory. Calls are counted and work is not. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id}
  {P : Protocol τ O RO ρ} {Γ : Suite ρ}

/-! ## The adversary -/
/-- The calls that the adversary may make in superposition: the protocol's oracles, and `G` in its own name or in that of
corrupt parties. -/
def quantumMove : Move (Real P Γ) → Bool
  | .oracle _ => true
  | .ideal _ (.inr (.G ..)) => true
  | _ => false
/-- A quantum adversary against the protocol on real messages. -/
abbrev Attacker (P : Protocol τ O RO ρ) (Γ : Suite ρ) (α : Type) :=
  _root_.Quantum.Attacker (Start P Γ) (Move (Real P Γ)) Move.Reply α
/-- On each path the adversary starts at most `n` steps, and a step of the protocol makes at most `b` acts. -/
structure Budget (P : Protocol τ O RO ρ) (Γ : Suite ρ) (𝒜 : Attacker P Γ α) (n b : ℕ) : Prop where
  steps : ∀ w, (𝒜.shadow w).Calls (· matches .step ..) n
  acts : ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b

/-! ## The terms -/
/-- The game's own calls of `G`: one for each commitment, and one for each opening that a party tests. -/
def gameCalls (ρ : Rounds τ.Id) (n b : ℕ) : ℕ := n * (b + ρ.N)
/-- The root term: the quantum calls in one-way to hiding, `2 √(d q / |Rnd|)`. -/
def root (Γ : Suite ρ) (n q d h b : ℕ) : ℝ := (Gains.quantum q d h).hideX 1 (gameCalls ρ n b) (1 / Fintype.card Γ.Rnd)
/-- The added terms: guessed tags, the step that makes the pad a function of the fingerprint, `π² (2 q + h + c)³ / (3 |Fp|)`
for `c` calls of the game's own, and the classical calls in one-way to hiding, `(h + c) / |Rnd|`. -/
def extra (Γ : Suite ρ) (n q d h b : ℕ) : ℝ :=
  let v := Gains.quantum q d h; let c := gameCalls ρ n b
  n * ρ.N / Fintype.card Γ.Tag + v.factor 1 c (Fintype.card Γ.Fp) + v.hideE 1 c (1 / Fintype.card Γ.Rnd)

/-! ## The claims -/
/-- **Real channels realize the board against quantum adversaries.** The chance on real messages, less the PRF and digest
terms of the classical claim, is near the chance over the board on the simulator. The PRF solver and the finder of two views
with one digest run the adversary's shadow once, as in `Common.Channels`. -/
def Realizes : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id)
  (win : LogGoal P α) (𝒜 : Attacker P Γ α) (n q d h b : ℕ) (v₀ : Γ.View),
  𝒜.Caps quantumMove 1 q d h → Budget P Γ 𝒜 n b → let E := Env.random ν; let D := openGame M C win 𝒜.shadow
  Near ((wired M).adv E C win.onWire 𝒜.shadow - prfMany E Γ.F (toPrf D) -
      collision E (fun v => pure (Γ.digest v)) (toCollision D v₀))
    (M.adv E C win.onBoard (simulator b 𝒜.shadow)) (root Γ n q d h b) (extra Γ n q d h b)
/-- The same for any program and any bound `v` on what it gains from its calls. `Realizes` and `Counted` are its two cases. -/
def Gained : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id)
  (win : LogGoal P α) (A : Adversary (Real P Γ) α) (v : Gains) (n b : ℕ) (v₀ : Γ.View), v.Bounds quantumMove A →
  (∀ w, (A w).Calls (· matches .step ..) n) → (∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) →
  let E := Env.random ν; let D := openGame M C win A; let c := gameCalls ρ n b; let ε : ℝ := 1 / Fintype.card Γ.Rnd
  Near ((wired M).adv E C win.onWire A - prfMany E Γ.F (toPrf D) - collision E (fun v => pure (Γ.digest v)) (toCollision D v₀))
    (M.adv E C win.onBoard (simulator b A)) (v.hideX 1 c ε)
    (n * ρ.N / Fintype.card Γ.Tag + v.factor 1 c (Fintype.card Γ.Fp) + v.hideE 1 c ε)
/-- **A classical adversary** with `q` calls of the oracles and of `G` pays a birthday term on fingerprints, and a term on
openings that is linear in the calls. -/
def Counted : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id)
  (win : LogGoal P α) (A : Adversary (Real P Γ) α) (n q b : ℕ) (v₀ : Γ.View), (∀ w, Law.Calls quantumMove (A w) q) →
  (∀ w, (A w).Calls (· matches .step ..) n) → (∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) →
  let E := Env.random ν; let D := openGame M C win A; let t : ℝ := q + gameCalls ρ n b
  (wired M).adv E C win.onWire A ≤ M.adv E C win.onBoard (simulator b A) + prfMany E Γ.F (toPrf D) +
    collision E (fun v => pure (Γ.digest v)) (toCollision D v₀) +
    (n * ρ.N / Fintype.card Γ.Tag + t * (t - 1) / 2 / Fintype.card Γ.Fp + t / Fintype.card Γ.Rnd)
/-- The step on fingerprints in root form, by the rule on small range that counts layers, for `t = h + c` classical calls. -/
def deepRoot (Γ : Suite ρ) (n q d h b : ℕ) : ℝ := let t : ℝ := gameCalls ρ n b + h
  2 * Real.pi * √(3 * (2 * q + t) / Fintype.card Γ.Fp) * (2 * √(d * q) + t)
/-- **The same at bounded depth.** It is the better bound where `d` is far below `q`, classical calls are few, and either the
chance over the board is small or `q^4` passes about `5.5 d |Fp|`, which is `q` past `2^145` at `2^64` layers and 512 bits. -/
def Deep : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id)
  (win : LogGoal P α) (𝒜 : Attacker P Γ α) (n q d h b : ℕ) (v₀ : Γ.View),
  𝒜.Caps quantumMove 1 q d h → Budget P Γ 𝒜 n b → let E := Env.random ν; let D := openGame M C win 𝒜.shadow
  Near ((wired M).adv E C win.onWire 𝒜.shadow - prfMany E Γ.F (toPrf D) -
      collision E (fun v => pure (Γ.digest v)) (toCollision D v₀))
    (M.adv E C win.onBoard (simulator b 𝒜.shadow)) (root Γ n q d h b + deepRoot Γ n q d h b)
    (n * ρ.N / Fintype.card Γ.Tag + (gameCalls ρ n b + h) / Fintype.card Γ.Rnd)
/-- **The simulator is a quantum program with the adversary's own registers, slots and layers.** It is a reduction in the
sense of `Hop.Reduction`: it answers a quantum call from its data by at most two calls of its private functions, uniform on
`Fp` and `W`, with no draw and no change of state, and a step makes at most `2 N` calls of them. In the usual model a slot costs four calls, and if the
adversary is itself of that model, with answers coded by type, a slot of the
adversary costs three calls, since the pad is added last. The oracles' answers must have a bounded size. The written values grow by
one for each honest release, and the claim states no bound on them. -/
def Named : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) [Nonempty α] (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (b m : ℕ), (∀ x, Nonempty (RO x ↪ Fin m)) →
  Hop.Reduction (simLayer (P := P) (Γ := Γ) (α := α) b) quantumMove Move.isOracle (simulator b) data (fun _ => True) ans
    [Γ.Fp, Γ.W] 2 (2 * ρ.N) 3
/-- **Counts pass to the board.** The simulator's gains are the adversary's at two calls for one, and for `M` other moves it makes
at most `(b + 3)(M + 2)` moves over the board. So a bound over the board that rests on gains applies to the simulator. -/
def Onward : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) (P : Protocol τ O RO ρ)
  (Γ : Suite ρ) (A : Adversary (Real P Γ) α) (v : Gains) (b M : ℕ), Sends quantumMove A M →
  Sends Move.isOracle (simulator b A) ((b + 3) * (M + 2)) ∧
  (v.Bounds quantumMove A → (v.under (max · 2) 0).Bounds Move.isOracle (simulator b A))
/-- **In numbers.** With tags of 256 bits, openings and fingerprints of 512 bits, at most 256 parties a round, 256 acts a
step and `2^128` steps, and `q + h ≤ 2^140` calls in at most `q` layers. -/
def Figure : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (ρ : Rounds τ.Id) (Γ : Suite ρ) (n q d h b : ℕ),
  Fintype.card Γ.Tag = 2 ^ 256 → Fintype.card Γ.Rnd = 2 ^ 512 → Fintype.card Γ.Fp = 2 ^ 512 → ρ.N ≤ 256 → b ≤ 256 →
  n ≤ 2 ^ 128 → d ≤ q → q + h ≤ 2 ^ 140 → root Γ n q d h b ≤ 1 / 2 ^ 115 ∧ extra Γ n q d h b ≤ 1 / 2 ^ 87
/-- **The same without roots.** At those sizes, a chance `L` that is near a chance `R` exceeds it by at most `2^-87`. -/
def Linear : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (ρ : Rounds τ.Id) (Γ : Suite ρ) (n q d h b : ℕ) (L R : ℝ),
  Fintype.card Γ.Tag = 2 ^ 256 → Fintype.card Γ.Rnd = 2 ^ 512 → Fintype.card Γ.Fp = 2 ^ 512 → ρ.N ≤ 256 → b ≤ 256 →
  n ≤ 2 ^ 128 → d ≤ q → q + h ≤ 2 ^ 140 → 0 ≤ R → R ≤ 1 → Near L R (root Γ n q d h b) (extra Γ n q d h b) → L ≤ R + 1 / 2 ^ 87
/-- **At bounded depth**, with `2^160` quantum calls in `2^64` layers and `2^110` classical calls, where `extra` passes `2^-28`. -/
def DeepFigure : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (ρ : Rounds τ.Id) (Γ : Suite ρ) (n q d h b : ℕ),
  Fintype.card Γ.Tag = 2 ^ 256 → Fintype.card Γ.Rnd = 2 ^ 512 → Fintype.card Γ.Fp = 2 ^ 512 → ρ.N ≤ 256 → b ≤ 256 → n ≤ 2 ^ 64 →
  d ≤ 2 ^ 64 → q ≤ 2 ^ 160 → h ≤ 2 ^ 110 → root Γ n q d h b + deepRoot Γ n q d h b ≤ 1 / 2 ^ 58 ∧
  (n * ρ.N / Fintype.card Γ.Tag + (gameCalls ρ n b + h) / Fintype.card Γ.Rnd : ℝ) ≤ 1 / 2 ^ 183
/-- **The same without the outer root.** A chance `L` that is near a chance `R` with such terms is at most `R + 2^-57 √R + 2^-115`. -/
def DeepLinear : Prop := ∀ L R x e : ℝ, 0 ≤ R → 0 ≤ x → x ≤ 1 / 2 ^ 58 → 0 ≤ e → e ≤ 1 / 2 ^ 183 → Near L R x e →
  L ≤ R + √R / 2 ^ 57 + 1 / 2 ^ 115
end Common.Channels.Quantum
