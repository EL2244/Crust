import RangeKeys.Statement.FullFew
import RangeKeys.Statement.ListsQuantum
import ShortLived.Statement.ManyRows
import ShortLived.Statement.ManyQuantum
/-! # Range keys: one SelfTargetMSIS target for all sessions

Every session has a lot of an honest dealer in its key and in each nonce. So one reduction (`toMany`) treats all sessions as
the target at once: each session gets a signer of `ShortLived.Many`, and no session is guessed. The bound then has one term of
ML-DSA-65's own SelfTargetMSIS for all sessions, and one term of MLWE with a Gaussian secret (MLWE-G) for each session.

What this gains and costs. The loss of `u` leaves SelfTargetMSIS and stays on MLWE-G, an assumption of its own. At the rows its
secret has the widths (25.9, 7.2), where the stock secret has the deviation 2.58. `Common.Ladder.WideGaussian` relates it to
ML-DSA-65's own MLWE at about `2^-7.6` added for each term, which leaves no security level even at one session. The small terms rise from
`2^-249` to `2^-149`. So this bound and `Full.AtRowsFew` do not imply each other.

Limits. The one target serves the keys of sessions on ideal channels. Each identity key adds its own term of EUF, and the
keys and 32-byte secrets of real links add terms that grow with `u` and exceed the small terms printed here (see
`RangeKeys.Statement.Quantum`). The term for planting keys is a mean over a uniform matrix: for a fixed seed it holds up to a
factor `2^s` for all but a share `2^-s` of the seeds. The solution that the reduction outputs meets the norm of SelfTargetMSIS
and need not be a signature. Each of the `u + 1` solvers draws the Gaussians of all sessions, which Lean does not count. The
claims under a root are in `RangeKeys.Statement.ListsRoot`. The limits named in `ShortLived.Statement.Many`, `ShortLived.Statement.ManyQuantum`,
`RangeKeys.Statement.ListsQuantum` and `RangeKeys.Statement.Sampler` stay. -/
noncomputable section
namespace RangeKeys.Tight
open Common ShortLived RangeKeys.Lists Classical Finset Function
variable {G : Setting}

abbrev ToMany (G : Setting) := Many.Move (Pad G.b) (Mat × Pad G.b)
abbrev Above (G : Setting) := Prog (ToMany G ⊕ Own G) (Two Many.Move.Reply Own.Ans)
def hashed (x : Bytes) : Above G Out := call (Sum.inl (Many.Move.hash x : ToMany G))
/-- Messages to the one signer go to signer `j`. -/
def atSigner (j : ℕ) : (y : ToSigner G ⊕ Own G) → Above G (Two ShortLived.Move.Reply Own.Ans y)
  | .inl (.hash x) => hashed x
  | .inl m => call (Sum.inl (Many.Move.signer j m : ToMany G))
  | .inr z => call (Sum.inr z)
/-- The session whose signer a need reaches. -/
def reaches : Need G → Option (Fin G.U) | .openings κ .. | .response κ .. => some κ | _ => none
variable (E : Fin G.f ↪ Party G)
/-- A session gets a new signer at its first opening, and the signer's number is the session's rank. -/
def meets (A : Mat) (y : Need G) (K : List (Fin G.U) × Shown G) : Above G (y.Ans × List (Fin G.U) × Shown G) :=
  match reaches y with
  | none => (fun r => (r.1, K.1, r.2)) <$> (simulated E A none y K.2).via (atSigner 0)
  | some κ => do
    let o ← if κ ∈ K.1 then pure K.1 else (fun _ => K.1 ++ [κ]) <$> call (Sum.inl (Many.Move.new : ToMany G))
    (fun r => (r.1, o, r.2)) <$> (simulated E A (some κ) y K.2).via (atSigner (o.idxOf κ))
/-- An honest party of session `κ` has the forged key, and fewer requests on the digest `mu` are held there than there are
signatures. -/
def Short (a : Rho × Mat) (f : RangeKeys.Forgery G) (mu : Bytes) (s : RangeKeys.State G) (κ : Fin G.U) : Prop :=
  (∃ l t, (s.proc κ l).t = some t ∧ (PK.of a t).encode = f.pk.encode) ∧ #{v ∈ range G.L | ∃ l π r t,
    s.HoldsRequest κ l π v r ∧ r.mu = mu ∧ (s.proc κ l).t = some t ∧ (PK.of a t).encode = f.pk.encode} < f.sigs.length
/-- The forger against many signers. It names the signer of the first such session. -/
def toMany (𝒜 : RangeKeys.Adversary G) : Many.Adversary G.signer := fun a => aside (V := Many.Move.Reply) Own.law do
  let k ← each G.N fun _ => G.Γ.keygen.via hashed
  let r ← ((𝒜 (a, fun i => (k i).1)).serve (RangeKeys.host a) .empty).serve (fun x (K : List (Fin G.U) × Shown G) => match x with
    | .inl y => meets E a.2 y K
    | .inr y => (·, K) <$> (G.Γ.sign (k y.1).2 y.2).via hashed) ([], fun _ => none)
  let mu ← digest hashed r.1.1.pk r.1.1.msg
  pure (r.2.1.findIdx (Short a r.1.1 mu r.1.2 ·), r.1.1.msg, r.1.1.sigs)

/-! ## The claims -/
/-- The value `x` for many signers, with the gains from two openings or messages with one digest, from reading pads by digest
and from finding an opening before it is shown. -/
def lifted (v : Rules) (c : ℕ) (x : ℝ) : ℝ := liftFew v c (v.collide 2 c (1 / 2 ^ 512) + v.factor 1 c (2 ^ 512)) x
/-- **The step to many signers**, in the first game, for an adversary that sends requests in at most `u` sessions. -/
def Reduces : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : RangeKeys.Adversary G) n m u (v : Rules) (Ev : Ending G → Prop),
  (∀ e, Ev e → e.Broken) → RangeKeys.Asks 𝒜 n m → (∀ i, Lists.Names asked (𝒜 i) u) → v.Bounds RangeKeys.Move.isHash 𝒜 →
  RangeKeys.chance 𝒜 Ev ≤ outer 𝒜 m + lifted v (G.extra w n m) (Many.chance G.signer u (toMany E 𝒜)) ∧
    (v.under (max · 2) (G.extra w n m)).Bounds Many.Move.isHash (toMany E 𝒜) ∧ ∀ a, Leaves (·.2.2.length ≤ m) (toMany E 𝒜 a)
/-- The bound of the first game after the terms for identity keys and MSIS. -/
def inner (𝒜 : RangeKeys.Adversary G) (u : ℕ) (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ) (w n m : ℕ) (v : Rules) : ℝ :=
  let c := G.extra w n m; lifted v c (Many.sideRules G.signer W σ0 eS μ u m (toMany E 𝒜) (v.under (max · 2) c))
/-- MLWE-G once for each session, and SelfTargetMSIS-65 once. -/
def oneTarget (𝒜 : RangeKeys.Adversary G) (u : ℕ) (W : Widths) : ℝ :=
  ∑ j ∈ range u, max 0 (Many.mlweG Many.sigma0 (Many.toKeyG W Many.sigma0 u j (toMany E 𝒜))) +
    World.rom.stmsis65 (Many.toSisMany W u (toMany E 𝒜))

/-! ### The game with seeds and identity keys -/
/-- Under the rules on oracles, for each event inside a forged signature or card. -/
def FullRules : Prop := ∀ (G : Setting) (X : Full.Dealing G) E w, G.Fit E w → X.Fit → ∀ W σ0 eS μ, G.signer.Fit W eS μ →
  Many.Splits G.signer W σ0 → ∀ (𝒜 : Full.Adversary G X) n m u (v : Rules) (Ev : Ending G → Prop), (∀ e, Ev e → e.Broken) →
  Full.Asks 𝒜 n m → (∀ i, Lists.Names askedFull (𝒜 i) u) → v.Bounds Full.Move.isHash 𝒜 →
  Full.chance 𝒜 Ev ≤ liftFew v 0 0 (outer (Full.toBase E 𝒜) m + inner E (Full.toBase E 𝒜) u W σ0 eS μ w n m v)
/-- For classical adversaries with at most `k` calls of the three hashes. -/
def FullClassically : Prop := ∀ (G : Setting) (X : Full.Dealing G) E w, G.Fit E w → X.Fit → ∀ W σ0 eS μ, G.signer.Fit W eS μ →
  Many.Splits G.signer W σ0 → ∀ (𝒜 : Full.Adversary G X) (k n m u : ℕ) (Ev : Ending G → Prop), (∀ e, Ev e → e.Broken) →
  Full.Asks 𝒜 n m → (∀ i, Lists.Names askedFull (𝒜 i) u) → (∀ i, Law.Calls Full.Move.isHash (𝒜 i) k) → let c := 2 * k + G.extra w n m
  Full.chance 𝒜 Ev ≤ outer (Full.toBase E 𝒜) m +
    Many.sideRules G.signer W σ0 eS μ u m (toMany E (Full.toBase E 𝒜)) (.counted c) + c ^ 2 / 2 ^ 512 + 2 * c / q ^ 17
/-- With numbers, on ideal channels, up to `2^40` sessions and `2^130` calls in all, with the adversary's counted twice. The last term is that of planting the keys,
as a mean over the matrix. -/
def FullAtRows : Prop := ∀ (G : Setting) (X : Full.Dealing G) E w, G.Fit E w → X.Fit → ∀ row, G.OnRow row →
  ∀ (𝒜 : Full.Adversary G X) (k n m u : ℕ) (Ev : Ending G → Prop), (∀ e, Ev e → e.Broken) → Full.Asks 𝒜 n m →
  (∀ i, Lists.Names askedFull (𝒜 i) u) → (∀ i, Law.Calls Full.Move.isHash (𝒜 i) k) → u ≤ 2 ^ 40 → 2 * k + G.extra w n m ≤ 2 ^ 130 →
  Full.chance 𝒜 Ev ≤ outer (Full.toBase E 𝒜) m + (1 + 1 / 2 ^ 23) * oneTarget E (Full.toBase E 𝒜) u row.widths + 1 / 2 ^ 149
/-- With numbers, against quantum adversaries with `k` calls in superposition, in `d` layers, and `h` classical calls, where `c`
bounds the calls that enter the small terms, those of the parties and the reductions among them. `Solves` counts the solvers'
classical calls more loosely, at `2 (perMove + 3 (L + 7 m + 4)) (n + 2) + 2 h`, which may pass four times `c`. Around these adversaries
a slot costs four calls in the usual model. At `d = 2^64` the small terms are `2^-149` for `c = 2^96`
and `2^-118` for `c = 2^128`, and they pass 1 from `c = 2^167.4` on. By estimate, a search among challenges puts the SelfTargetMSIS term, and that of each ML-DSA-65 identity key, near `d k / 2^225`, which is `2^-33` for `k = 2^128` and passes 1 near `k = 2^113` at full depth. -/
def FullAtRowsQuantum : Prop := ∀ (G : Setting) (X : Full.Dealing G) E w, G.Fit E w → X.Fit → ∀ row, G.OnRow row →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × Keys G) (Full.Move G X) Full.Move.Reply (RangeKeys.Forgery G)) (k d h n m u c : ℕ)
  (Ev : Ending G → Prop), (∀ e, Ev e → e.Broken) → 𝒜.Caps Full.Move.isHash 1 k d h → Full.Asks 𝒜.shadow n m →
  (∀ i, Lists.Names askedFull (𝒜.shadow i) u) → u ≤ 2 ^ 40 → k + h + G.extra w n m + 30000 * (u + 1) ≤ c → d ≤ k → c ≤ 2 ^ 256 →
  Full.chance 𝒜.shadow Ev ≤ 1.001 * outer (Full.toBase E 𝒜.shadow) m + 1.003 * oneTarget E (Full.toBase E 𝒜.shadow) u row.widths +
    (c ^ 3 / 2 ^ 502 + (d + 1) * c / 2 ^ 377 + 1 / 2 ^ 149)

/-! ### Lists chosen during the game -/
variable {Y : Pool G} {X : Full.Dealing G}
def bound (𝒜 : Lists.Adversary Y X) (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ) (w n m : ℕ) (v : Rules) : ℝ :=
  let v' := v.under id (Y.added w n)
  forged 𝒜 + liftFew v' 0 0 ((if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E 𝒜))) +
    inner (G := bare G) E (toFirst E 𝒜) Y.most W σ0 eS μ 0 (sent G n) m v')
/-- **One target for all sessions**, under the rules on oracles. -/
def ListsRules : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → X.Fit → ∀ W σ0 eS μ,
  G.signer.Fit W eS μ → Many.Splits G.signer W σ0 → ∀ (𝒜 : Lists.Adversary Y X) n m (v : Rules), Lists.Asks 𝒜 n m →
  v.Bounds Lists.Move.isHash 𝒜 → Lists.chance 𝒜 ≤ bound E 𝒜 W σ0 eS μ w n m v
/-- At the classical shadow of a quantum adversary. -/
def ListsQuantumly : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → X.Fit → ∀ W σ0 eS μ,
  G.signer.Fit W eS μ → Many.Splits G.signer W σ0 →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin Y.n → G.Γ.PK)) (Lists.Move Y X) Lists.Move.Reply (Lists.Forgery Y)) (k d h n m : ℕ),
  𝒜.Caps Lists.Move.isHash 1 k d h → Lists.Asks 𝒜.shadow n m →
  Lists.chance 𝒜.shadow ≤ bound E 𝒜.shadow W σ0 eS μ w n m (.quantum k d h)
/-- For classical adversaries with at most `k` calls of the three hashes. -/
def ListsClassically : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → X.Fit → ∀ W σ0 eS μ,
  G.signer.Fit W eS μ → Many.Splits G.signer W σ0 → ∀ (𝒜 : Lists.Adversary Y X) (k n m : ℕ), Lists.Asks 𝒜 n m →
  (∀ i, Law.Calls Lists.Move.isHash (𝒜 i) k) → let c := Y.calls w k n m
  Lists.chance 𝒜 ≤ forged 𝒜 + (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E 𝒜))) +
    Many.sideRules G.signer W σ0 eS μ Y.most m (toMany (G := bare G) E (toFirst E 𝒜)) (.counted c) + c ^ 2 / 2 ^ 512 + 2 * c / q ^ 17
/-- With numbers, on ideal channels, up to `2^40` opened sessions and `2^130` calls in all, with the adversary's counted twice. `forged` sums over the pool. -/
def ListsAtRows : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → X.Fit → ∀ row, G.OnRow row →
  Y.most ≤ 2 ^ 40 → ∀ (𝒜 : Lists.Adversary Y X) (k n m : ℕ), Lists.Asks 𝒜 n m → (∀ i, Law.Calls Lists.Move.isHash (𝒜 i) k) →
  Y.calls w k n m ≤ 2 ^ 130 → Lists.chance 𝒜 ≤ forged 𝒜 + (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E 𝒜))) +
    (1 + 1 / 2 ^ 23) * oneTarget (G := bare G) E (toFirst E 𝒜) Y.most row.widths + 1 / 2 ^ 149
/-- With numbers, against quantum adversaries, with the sizes of `FullAtRowsQuantum` and the limits of
`Lists.AtRowsQuantum`. -/
def ListsAtRowsQuantum : Prop := ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → X.Fit → ∀ row, G.OnRow row →
  Y.most ≤ 2 ^ 40 →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin Y.n → G.Γ.PK)) (Lists.Move Y X) Lists.Move.Reply (Lists.Forgery Y)) (k d h n m c : ℕ),
  𝒜.Caps Lists.Move.isHash 1 k d h → Lists.Asks 𝒜.shadow n m →
  k + h + 2 * Y.added w n + (bare G).extra 0 (sent G n) m + 30000 * (Y.most + 1) ≤ c → d ≤ k → c ≤ 2 ^ 256 →
  Lists.chance 𝒜.shadow ≤ forged 𝒜.shadow + 1.001 * (if m ≤ 1 then 0 else World.rom.msis65 (toMsis (toFirst E 𝒜.shadow))) +
    1.003 * oneTarget (G := bare G) E (toFirst E 𝒜.shadow) Y.most row.widths + (c ^ 3 / 2 ^ 502 + (d + 1) * c / 2 ^ 377 + 1 / 2 ^ 149)

/-! ### Quantum programs -/
/-- The two lattice reductions after `toMany`. -/
def keySolver (W : Widths) (σ0 : ℝ × ℝ) (u m j : ℕ) (𝒜 : RangeKeys.Adversary G) (i : (Rho × Mat) × Vec 6 Fq) :=
  Many.toKeyG W σ0 u j (Many.cut m (toMany E 𝒜)) i.1 i.2
def sisSolver (W : Widths) (u m : ℕ) (𝒜 : RangeKeys.Adversary G) (i : (Rho × Mat) × Vec 6 Fq) :=
  Many.toSisMany W u (Many.cut m (toMany E 𝒜)) i.1 i.2
open Solver in
/-- **Both are quantum programs** around a quantum adversary of the game with seeds and of the game with lists. They set at most
`u L` points of `H`, and also read the tables of lots and seeds shown, with up to `u N Λ` entries each, which no clause bounds. The cut changes nothing. The other reductions are those of `Full.Solvers` and `Lists.Solves`. -/
def Solves : Prop :=
  (∀ (G : Setting) E (𝒜 : RangeKeys.Adversary G) m, (∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)) →
    Many.cut m (toMany E 𝒜) = toMany E 𝒜) ∧
  (∀ (G : Setting) (X : Full.Dealing G) E w, G.Fit E w → ∀ W σ0 (u m : ℕ), let n := perMove G w + 3 * (G.L + 7 * m + 4)
    (∀ j, Full.SolvesAfter E X (fun _ : Bytes => true) (keySolver E W σ0 u m j)
      (fun t : Tables G => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 n 3) ∧
    Full.SolvesAfter E X (fun _ : Bytes => true) (sisSolver E W u m)
      (fun t : Tables G => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 n 3) ∧
  ∀ (G : Setting) (Y : Pool G) (X : Full.Dealing G) E w, Y.Fit E w → ∀ W σ0 (u m : ℕ),
    let n := perMove (bare G) 0 + 3 * (G.L + 7 * m + 4)
    (∀ j, RunsAfter Y X E w (fun _ : Bytes => true) (keySolver (G := bare G) E W σ0 u m j)
      (fun t : Tables (bare G) => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 n 3) ∧
    RunsAfter Y X E w (fun _ : Bytes => true) (sisSolver (G := bare G) E W u m)
      (fun t : Tables (bare G) => {x | t.2 x ≠ none}.encard ≤ (u * G.L : ℕ)) reading 2 n 3
end RangeKeys.Tight
