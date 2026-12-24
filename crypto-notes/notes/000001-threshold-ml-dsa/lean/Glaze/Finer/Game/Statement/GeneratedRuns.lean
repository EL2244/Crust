import Glaze.Finer.Game.Statement.Generated
import Glaze.Finer.Game.Statement.Closed
import Glaze.Finer.Game.Statement.HonestWhole
-- A copy of `Glaze.Game.Statement.GeneratedRuns` for cells of 11 bits and more signers.
/-! # Glaze with key generation: all choices made, an honest run and a control

`ClosedKeys` is `Unforged` for the setting of `Statement/Closed`, whose weights and check are not those of the specification and compute with exact reals.
`FactorKeys` gives its whole factor on the lattice advantages. The limits that `Statement/Generated` names hold for both.
`Completes` gives the distribution of the states after an honest key generation, and `SignsAfter` says that these states sign. On the four rows with recentring the key
sums `N` noises, so it is wider than a dealt key. `Rushes` and `Usurps` drop the check of the openings, and one corrupt party then sets `t` and forges. No control
covers the echo, the comparison of digests, the commitments to coins or the threshold under a generated key. -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {test : Pair → Prop} {binds : Prop}

/-- The check of a rest in `Statement/KeyRate`: one of the rules gives a `κ` that clears. -/
def tried (ρ : Row) (x : Pair) : Prop := ∃ κ ∈ ρ.printed x :: ρ.rules.map (ρ.propose x), ρ.Clears x κ
/-- **All choices made.** No premise on weights, check, sampler or figures is left. Here `Q = q + 2³⁰ qM + 2²³ (qM + 1) + 2¹⁸ Qa`. At the cap `Q = 2¹⁸⁰` the bound says nothing
from `R = 2¹²` on. `Qr` has no cap, and the bound is at least `R Qr/2¹³¹` whatever the calls. -/
def ClosedKeys : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L Qa Qs q qM, let Γ := ρ.written L; let n := { Numbers.proved Qa Qs q qM with R := 1 }
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n).total ≤ 2 ^ 180 → ∀ (C : Finset (Party ρ)) Qr R [NeZero R] R₀ (U : PieceSet ρ) j A, C ⊆ U.1 → Counted₅ n A →
  generated (Γ := Γ) (tried ρ) C n Qr R R₀ A ≤ generationLoss n R₀ ρ.N + (1 + 2⁻¹ ^ 53) * R * (guessed n).inPrint Qr
    (lattices U (solver' C (guessed n) Qr U j (picking (tried ρ) C n Qr (planting (tried ρ) C n Qr R₀ R A)))) ∧
  ∀ o a key, Law.Calls (fun _ => true) (solver' (Γ := Γ) C (guessed n) Qr U j (picking (tried ρ) C n Qr (planting (tried ρ) C n Qr R₀ R A)) o a key)
    ((guessed n).total + 2 ^ 22 * Qa)
/-- The plain sum of the two advantages in `lattices`, for the same solvers, with no price for the step to the grid. -/
def plainSum (U : PieceSet Γ.ρ) (B : Forger Γ) : ℝ := let σ : ℝ × ℝ := (Γ.ρ.grid.1, Γ.ρ.grid.2)
  gridMlwe σ (fun r a b => do
      let o ← sample (toOpen U r); let (k, msg, s) ← B o.1 a fun w => b + image a.2 (o.2 - w)
      k.elim (pure False) fun k => accepts call 55 k.pk msg s) +
    World.rom.stmsis65 (solving (do let x ← onGrid σ; (·.1) <$> toOpen U x.1) fun o k => (·.2) <$> B o k.1 fun _ => k.2)
/-- The bound in print at `R = 1`, with the price of the step to the grid inside its factor `2^0.431`. -/
def priced (n : Numbers) (Qr : ℕ) (x : ℝ) : ℝ := n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165 +
  2 ^ (0.431 : ℝ) * (max (2⁻¹ ^ 192) x + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **The step to the grid, joined to the bound in print.** This holds for each forger, with no premise on the sign of the sum. So it serves the term that `ClosedKeys`,
`ClosedWired` and `ClosedEngine` share. -/
def Priced : Prop := ∀ (Γ : Setting) (n : Numbers) Qr (U : PieceSet Γ.ρ) (B : Forger Γ), n.R = 1 → n.spill = 2⁻¹ ^ 272 →
  n.inPrint Qr (lattices U B) ≤ priced n Qr (plainSum U B)
/-- **`ClosedKeys` with its whole factor**, `(1 + 2⁻⁵³) R · 2^0.431` on the plain sum of the two advantages. -/
def FactorKeys : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L Qa Qs q qM, let Γ := ρ.written L; let n := { Numbers.proved Qa Qs q qM with R := 1 }
  Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → (guessed n).total ≤ 2 ^ 180 → ∀ (C : Finset (Party ρ)) Qr R [NeZero R] R₀ (U : PieceSet ρ) j A, C ⊆ U.1 → Counted₅ n A →
  generated (Γ := Γ) (tried ρ) C n Qr R R₀ A ≤ generationLoss n R₀ ρ.N + (1 + 2⁻¹ ^ 53) * R * priced (guessed n) Qr
    (plainSum U (solver' C (guessed n) Qr U j (picking (tried ρ) C n Qr (planting (tried ρ) C n Qr R₀ R A))))
/-- At up to `2⁵⁰` runs of each party, `ε_gen` is at most `Q/2¹⁹⁸`. -/
def GenerationFigure : Prop := ∀ (n : Numbers) R₀ N, N ≤ 25 → R₀ ≤ 2 ^ 50 → (guessed n).total ≤ 2 ^ 180 →
  generationLoss n R₀ N ≤ (guessed n).total / 2 ^ 198
/-- The terms outside the maximum are at most `R/2^63.5` at `Q = 2¹²⁸`, `Qr = 2⁶⁴` and `Qa = 2⁷²`. This is `2^-43.5` at `R = 2²⁰` and `2^-13.5` at `R = 2⁵⁰`, and the bound says
nothing from `R = 2⁶⁴` on. -/
def ViewsFigure : Prop := ∀ (n : Numbers) (R R₀ Qr N : ℕ), N ≤ 25 → 1 ≤ R → R₀ ≤ 2 ^ 50 → (guessed n).total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → n.Qa ≤ 2 ^ 72 →
  generationLoss n R₀ N + (1 + 2⁻¹ ^ 53) * R * ((guessed n).total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165) ≤ R / 2 ^ (63.5 : ℝ)

/-! ## Networks -/
abbrev Net (Γ : Setting) (test : Pair → Prop) (binds : Prop) := Prog (Move (scheme₅ Γ test binds)) Move.Reply
abbrev Held₅ (Γ : Setting) (test : Pair → Prop) (binds : Prop) := Party Γ.ρ → Option (scheme₅ Γ test binds).State
/-- One step of each party in the run 0. The network runs the parties whose states it holds by their code. -/
def everyone (x : Command (types₅ Γ) ⊕ In₅ Γ) (st : Held₅ Γ test binds) : Net Γ test binds ((Party Γ.ρ → Said₅ Γ) × Held₅ Γ test binds) :=
  (List.finRange Γ.ρ.N).foldlM (fun (y, st) i => (st i).elim
    ((fun r => (update y i (r.elim .quiet (·.1)), st)) <$> call (Q := Move (scheme₅ Γ test binds)) (.step i 0 x)) fun s =>
    (·.elim (y, st) fun r => (update y i r.1.1, update st i (some r.2))) <$> Rounds.obey i ((scheme₅ Γ test binds).step i 0 x () s)) (fun _ => .quiet, st)
/-- The messages that the parties sent. -/
def bodies (y : Party Γ.ρ → Said₅ Γ) : Entries Γ.ρ := fun i => match y i with | .signed (.inl (_, b)) => b | _ => {}
/-- Steps 1 to `s + 1`, with all messages relayed. -/
def relayed (st : Held₅ Γ test binds) : ℕ → Net Γ test binds ((Party Γ.ρ → Said₅ Γ) × Held₅ Γ test binds)
  | 0 => everyone (.inl (.keygen ⟨Γ.ρ.T, univ, 0⟩ (⟨fun _ => {}, 0, 0, 0⟩, fun _ => [], 0))) st
  | s + 1 => do let r ← relayed st s; let y ← everyone (.inr (.next (bodies r.1))) r.2; if s = 0 then everyone (.inr (.seal (fun _ => [], 0))) y.2 else pure y
/-- The honest network: eight steps and the last delivery. -/
def relay : Adversary (scheme₅ Γ test binds) (Held₅ Γ test binds) := fun x => do (·.2) <$> everyone (.inr .last) (← relayed x.2 7).2
/-- The chance that all rests of one deal pass. -/
def passRate (Γ : Setting) (test : Pair → Prop) : ℝ := ((deal Γ.ρ).toOuterMeasure {d | ∀ i, Clear Γ.Δ test d i}).toReal
/-- The states of all parties under a certified key. -/
def ended (st : Held₅ Γ test binds) (g : Config (scheme₅ Γ test binds)) : Option (Party Γ.ρ → (scheme₃ Γ).State) :=
  anyOf fun s => ∃ x, g.shared.Certified x ∧ ∀ i, ((st i).getD (g.state i)).2 x = some (s i)
/-- **An honest key generation ends in a key** if all rests pass. Each party, corrupt or not, then holds its part of a deal whose `u₀` has `N` noises and is reduced modulo
`q`, with a uniform matrix and uniform pair keys. With the check of `ClosedKeys`, all rests pass with a chance of at least `1/1.18`. -/
def Completes : Prop := (∀ (Γ : Setting) test C R₀ Qa Qs Qr, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → 0 < R₀ →
    (world₃ Γ).env.law (aside Ora₅.law ((fun r => ended r.1 r.2) <$> (model₅ Γ test True R₀ Qa Qs Qr).play C relay)) =
    (drawing (summed Γ.ρ Γ.ρ.N)).map fun x => let u := x.2.1.estimate ∅
      if ∀ i, Clear Γ.Δ test x.2.1 i then some (begun₃ x (centredPair (modPair u) - u)).2.1 else none) ∧
  ∀ ρ ∈ rows, ∀ L, 1 / 1.18 ≤ passRate (ρ.written L) (tried ρ)
/-- The moves of a session, under the key `x` and in later runs. -/
def inside (x : Ident Γ.ρ) : (y : Move (scheme₃ Γ)) → Net Γ test binds y.Reply :=
  let step (i run y) : Net Γ test binds (Option ((scheme₃ Γ).Out × List (Note (types Γ)))) :=
    (fun | some (.inner o, _) => some (o, []) | _ => none) <$> call (Q := Move (scheme₅ Γ test binds)) (.step i (run + 1) y)
  fun
  | .oracle z => call (Q := Move (scheme₅ Γ test binds)) (.oracle (.inl z))
  | .ideal c y => call (Q := Move (scheme₅ Γ test binds)) (.ideal c (.coins x y))
  | .step i run (.inl (.sign r)) => step i run (.inl (.sign
      ⟨⟨r.share.key, r.share.com.T, r.share.com.parties, r.share.com.label⟩, r.signers, r.msg, x, fun _ => [], 0⟩))
  | .step i run (.inr y) => step i run (.inr (.session x y))
  | .step .. | .corrupt _ => pure none
/-- The honest network of key generation, and then that of `Statement/HonestWhole` under the new key. -/
def signingAfter (J : Job Γ) (last : Party Γ.ρ) : Adversary (scheme₅ Γ test binds) (Option (Ident Γ.ρ × Sig)) := fun x => do
  let r ← everyone (.inr .last) (← relayed x.2 7).2
  let .loaded y := r.1 last | pure none
  (·.map (y, ·)) <$> (J.network₃ last ((y.k, centredPair y.u), fun i => (r.2 i).bind (·.2 y))).via (inside y)
/-- **A generated key signs**, with a positive chance, in the setting of `ClosedKeys`. This holds under each key whose matrix has even cosets and
whose `t` is the image of a deal that passes. On each row each `t` is such an image, so the claim shows that signing is possible and not
that the key works. At 5 of 7, where the key is not recentred, `Completes` gives the states the dealer's distribution. No rate is shown. The rates of `Statement/Signing` are for dealt keys, and on the four rows with recentring a generated key has the variance 271 or 278 `ρ²`, against 100 `ρ²`. -/
def SignsAfter : Prop := ∀ ρ ∈ rows, ρ.T < ρ.N → ∀ L R₀ Qa Qs Qr C (J : Job (ρ.written L)) last, 0 < R₀ → J.Fits Qa Qs → 0 < J.B → ρ.T' ≤ Qr → last ∈ J.S →
  last ∉ C → ∀ a : Rho × Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 a.2 → ∀ d ∈ (given (deal ρ) (ρ.dealer L).pass).support,
  0 < (world₃ _).Pr (aside Ora₅.law ((model₅ _ (tried ρ) True R₀ Qa Qs Qr).game C (fun y g => y.elim (pure False) fun y => do
    pure ((← onOracles (accepts (world₃ _).hash 55 y.1.k.pk J.M y.2)) ∧ g.shared.Certified y.1 ∧ y.1.k = (a, image a.2 d.secret))) (signingAfter J last)))
/-- The corrupt party `l` waits for the honest openings, and opens to the values that give `u₀ = 0` and `t = τ`. It returns what the parties said in step 8. -/
def rush (l : Party Γ.ρ) (τ : Common.Vec 6 Fq) : Adversary (scheme₅ Γ test binds) (Party Γ.ρ → Said₅ Γ) := fun x => do
  let sign (z) := call (Q := Move (scheme₅ Γ test binds)) (R := Move.Reply) (.ideal (some l) (.sign z))
  let (y, st) ← relayed x.2 6
  let .signed (.inl (t, _)) := y l | pure y
  let b : Body Γ.ρ := { part := (0, τ) - ∑ i ∈ univ.erase l, trim Γ.ρ (bodies y i).part }
  let _ ← sign (.inl (t, b))
  let (y, _) ← everyone (.inr (.next (update (bodies y) l b))) st
  let _ ← each _ fun i => match y i with | .signed z => sign z | _ => pure none
  pure y
/-- **Control: the commitments must bind.** Without the check of the openings, one corrupt party gets any `t` certified, at least as often as a deal passes. -/
def Rushes : Prop := ∀ (Γ : Setting) test R₀ Qa Qs Qr l τ, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → 0 < R₀ →
  passRate Γ test ≤ (world₃ Γ).Pr (aside Ora₅.law ((model₅ Γ test False R₀ Qa Qs Qr).game {l}
    (fun _ g => pure (∃ x, g.shared.Certified x ∧ x.k.2 = τ)) (rush l τ)))
/-- Under `t = 0` the response 0 is a signature on each message. -/
def usurp (l : Party Γ.ρ) (M : Bytes) : Adversary (scheme₅ Γ test binds) (Ident Γ.ρ × Bytes × Sig) := fun x => do
  let y ← rush l 0 x; let z := (anyOf fun z => ∃ i, y i = .signed (.inr z)).getD ⟨fun _ => {}, 0, 0, 0⟩
  let hash (b : Bytes) : Net Γ test binds Out := call (Q := Move (scheme₅ Γ test binds)) (.oracle (.inl (.inl b)))
  pure (z, M, ⟨(← challengeOf hash (← digest hash z.k.pk M) 0).1, 0, fun _ => false⟩)
/-- **The same party forges**, at least as often as a deal passes. -/
def Usurps : Prop := ∀ (Γ : Setting) test R₀ Qa Qs Qr l M, Γ.ρ ∈ rows → Γ.ρ.T < Γ.ρ.N → Unweighted Γ.Δ → 0 < R₀ →
  passRate Γ test ≤ (world₃ Γ).Pr (aside Ora₅.law ((model₅ Γ test False R₀ Qa Qs Qr).game {l} (forged 1) (usurp l M)))

end Glaze.Game.Generated
