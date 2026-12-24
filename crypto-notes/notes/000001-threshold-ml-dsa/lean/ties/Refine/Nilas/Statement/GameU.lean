import Refine.Nilas.Statement.Stock
import Nilas.Statement.RowsU
/-!
# Theorem B on the code

Theorem B of proofs/nilas.md is the model's second bound (`Nilas.U`). For `n` identity keys and `U` Offers, it has `U` terms of MLWE on a Gaussian secret
and at most `R n` terms of SelfTargetMSIS, for a verifier whose list holds no key more than `R` times. The game `gameFew` adds this test to
the win. The crate refuses a list that holds a key twice, so the claims hold for it from `R = 1` on (`ListsTested`). The reductions
run the adversary `few R A`, which drops each other forgery.

**Assumptions.** The Gaussian secret has the widths (25.9, 7.2), where the stock secret has the deviation 2.58. MLWE on it is a
separate assumption, and no claim relates it to ML-DSA-65's own MLWE, on which `SecureStock` rests. SelfTargetMSIS is the form with
the standard's two calls of `H`. The term for planting its target, `2^-190` for each Offer, key and rank (the count of a list's places, up to
a signer's own, that hold its key), is a mean over a uniform
matrix. For the one matrix that ExpandA gives the crate it is an assumption on SHAKE128 (`Common.Ladder.PlantedSize`). A reduction
draws about `2816 (cap + 1)` exact Gaussians for each Offer, where `cap` bounds the nonces of a run, `2^63.6` at `U = 2^40` and `cap = 4640`, where those of `SecureStock`
draw about `2^23.6` in all. No term pays for finite precision.
-/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Common Rust ShortLived Classical MeasureTheory
variable {Y : Setting}

/-- The list of the forgery, if its counts are in range, holds no key more than `R` times. -/
def Output.Few (R : ℕ) (o : Output) : Prop := let L := (listOf (bytes o.list.val)).1; L.Ok → ∀ k, L.keys.count k ≤ R
/-- The game of `Statement/Game.lean`, where a forgery counts only on such a list. A call of a party that does not return still wins. -/
def gameFew (R : ℕ) (C : Outside Y) (g : Y.Table) (n : ℕ) (A : Adversary Y) : Nilas.Code Bytes Y.row.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let coins ← each n fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting)
  match (List.ofFn coins).mapM (@enrol (C.X (C.O g a)) Y.ids) with
  | none => pure True
  | some ps => do
    let r ← (A (a, ps.map Party.key)).serve (host C.X (C.O g a)) ⟨ps, [], fun _ => none, 0, [], false, []⟩
    pure (r.2.broke = true ∨ r.1.Few R ∧ @wins Y (C.X (C.O g a)) r.1 r.2)
def chanceFew (R : ℕ) (C : Outside Y) (n : ℕ) (A : Adversary Y) : ENNReal :=
  letI : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ g, Common.fixed g (gameFew R C g n A) True ∂Measure.infinitePi fun z => (Nilas.Point.law z).toMeasure
/-- Each other forgery gets an empty list. -/
def Output.drop (R : ℕ) (o : Output) : Output := if o.Few R then o else { o with list := .from [] (by simp) }
def few (R : ℕ) (A : Adversary Y) : Adversary Y := fun i => Output.drop R <$> A i
/-- A quantum program with `f` as a classical last step. -/
def ending {S : Quantum.Regs} {Q α : Type} {V : Q → Type} (f : α → α) : Quantum.Tree S Q V α → Quantum.Tree S Q V α
  | .ret a => .ret (f a)
  | .draw p k => .draw p fun b => ending f (k b)
  | .ask x k => .ask x fun r => ending f (k r)
  | .act m op k => .act m op fun o => ending f (k o)
  | .layer l g k => .layer l g (ending f k)
/-- The quantum adversary that drops each other forgery, on the registers of `A`. -/
def fewQ (R : ℕ) (A : Attacker Y) : Attacker Y := ⟨A.S, A.start, fun i => ending (Output.drop R) (A.tree i)⟩

/-- **Dropping is exact and free.** The verifier with the test meets `A` just as the crate's verifier meets `few R A`. From `R = 128`
on nothing is dropped, so `chanceFew` is `chance`. Counts, moves, the rules on oracles and quantum counts pass unchanged. -/
def FewLists : Prop := ∀ (Y : Setting) (R : ℕ),
  (∀ A : Adversary Y, (∀ C n, chanceFew R C n A = chance C n (few R A)) ∧ (128 ≤ R → few R A = A) ∧
    (∀ q qS U w, Counted A q qS U w → Counted (few R A) q qS U w) ∧ (∀ qS U w, Moves A qS U w → Moves (few R A) qS U w) ∧
    ∀ v : Rules, v.Bounds Move.isOracle A → v.Bounds Move.isOracle (few R A)) ∧
  ∀ A : Attacker Y, (fewQ R A).shadow = few R A.shadow ∧
    ∀ q d h, A.Caps Move.isOracle 1 q d h → (fewQ R A).Caps Move.isOracle 1 q d h
/-- **The crate tests the list.** From `R = 1` on, the added test changes no win. -/
def ListsTested : Prop := ∀ (Y : Setting) (R : ℕ) (C : Outside Y) (n : ℕ) (A : Adversary Y), 1 ≤ R → chanceFew R C n A = chance C n A
/-- **Theorem B on the code**, for each adversary: against classical ones with `q` oracle calls, and under the rules `v` on oracles.
It makes `qS` other moves, `U` Offers among them, and outputs `w` signatures. The identity scheme calls `H` at most `qI` times a step. -/
def SecureU : Prop := ∀ (Y : Setting) (C : Calls Y) (n R qS U w qI : ℕ) (A : Adversary Y), Y.Ok → Nilas.Bounded Y.I qI →
  (∀ q, Counted A q qS U w → chanceFew R C.toOutside n A ≤ ENNReal.ofReal (Nilas.U.classicalSide Y.P Y.I U Y.row.widths
    Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) n R q qS w qI (toModel C.mat (few R A))) + n / 2 ^ 256) ∧
  ∀ v : Rules, Moves A qS U w → v.Bounds Move.isOracle A → chanceFew R C.toOutside n A ≤ ENNReal.ofReal
    (Nilas.U.rulesSide Y.P Y.I U Y.row.widths Many.sigma0 (1 / 2 ^ 77) (16 / 2 ^ 1000) n R qS w qI (toModel C.mat (few R A)) v) +
    n / 2 ^ 256
/-- The forgeries of identity keys against the standard, MSIS if two signatures may be output, and `f` times the lattice terms of
`Nilas.U.lattice`: MLWE on the Gaussian secret for each Offer, and SelfTargetMSIS for each key and rank up to `R`. -/
def mainTermsU (Λ : Layout) (G : Stream) (n R U w : ℕ) (f : ℝ) (B : Nilas.Adversary Y.P Y.I) : ℝ :=
  ∑ p ∈ Finset.range n, againstStandard G (Mldsa.par Y.ids) (forger Λ n p B) +
    (if 1 < w then World.rom.msis65 (Nilas.toMsis Y.P Y.I n B) else 0) + f *
  (∑ u ∈ Finset.range U, max 0 (Many.mlweG Many.sigma0 (Many.toKeyT Y.row.widths Many.sigma0 U u (Nilas.U.toCoreU _ _ U n none u B))) +
    ∑ g ∈ (Nilas.U.groups n).filter (·.2 ≤ R),
      World.rom.stmsis65 (Many.toSisMany Y.row.widths U (Nilas.U.toCoreU _ _ U n (some g) 0 B).out))
/-- **Theorem B with numbers, and FIPS 204 as the identity scheme** (ML-DSA-65 or ML-DSA-87). The premises and small terms are those
of `Nilas.U.AtRows` and `AtRowsQuantum`. The quantum adversary makes `q` calls in superposition, in `d` layers, and `h` classical calls.
`C` bounds the classical calls of one run, the game's and the layers' own included, and `N` bounds all calls.

**Figures**, at `U = 2^40` and `n = 2^10`. MLWE loses 40 bits, and SelfTargetMSIS 17 at `R = 128` or 10 at `R = 1`. So the bound has fewer
terms than `SecureStock` only if `U` passes `n` times the smaller of `R` and 128. The classical small terms come to `2^-132` or `2^-139` at any
number of calls, where `SecureStock` has `2^-203`. At `N = 2^128`, `d = 2^64`, `C = 2^80` and `R = 128` the quantum ones are about `2^-121`,
`2^-127`, `2^-132` and `2^-150`. As `d` nears `N`, the second grows to `2^-63` and the last to `2^-102`. The first passes 1 from `N = 2^168.4` on,
the second, with `d` near `N`, from `N = 2^159.5` on, and the last, with `d + C` near `N`, from `N = 2^162` on. By estimate, a search among challenges puts the terms for SelfTargetMSIS near `R n d N / 2^225`, which is `2^-16` at these counts and `2^-23` at `R = 1`.

**Further steps.** `SecureStock`, at `few R A` or `fewQ R A`, bounds the forgers of identity keys by forgers on ideal draws. It does so for
ML-DSA-65 alone. Classically it needs `qS ≤ 2^64`. It adds for each key the chance that ExpandA passes its bound, and `2^-126`, which
comes to `2^-116` and lies above each classical term here. The quantum step is in root form. At `d = 2^64` and `q` near `2^128` it adds
about `2^-46.5` a key, or `2^-36.5` in all, to an ideal advantage of `2^-33` a key, the estimate for this search. In the quantum half each term runs a classical shadow. The terms are advantages of quantum programs by `FewLists`, `StaysQuantum`,
`Nilas.Solvers`, `Nilas.U.Solvers` and `ForgersSolve`, and `Direct.Solvers` states the steps after `FewLists` as one claim. The count of classical calls that
`Nilas.U.Solvers` certifies is not `C`: it is about `2^106` at `qS = 2^54` and `2^116` at `qS = 2^64`. -/
def SecureStockU : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (S : Stock Y G Λ) (n R qS U w qI : ℕ),
  Y.Ok → Y.K.Standard G Λ (Mldsa.par Y.ids) → Nilas.Bounded Y.I qI → U ≤ 2 ^ 40 →
  (∀ (A : Adversary Y) q, Counted A q qS U w → Nilas.calls Y.P n q qS w qI ≤ 2 ^ 128 →
    chanceFew R S.toOutside n A ≤ ENNReal.ofReal (mainTermsU Λ G n R U w (1 + 1 / 2 ^ 23) (S.model (few R A)) + 1 / 2 ^ 203 +
      R * n / 2 ^ 149 + n / 2 ^ 240) + n / 2 ^ 256) ∧
  ∀ (A : Attacker Y) (q d h C N : ℕ), A.Caps Move.isOracle 1 q d h → Moves A.shadow qS U w →
    h + Nilas.own Y.P n qS w qI + 30000 * (U + 1) ≤ C → q + C ≤ N → d ≤ q → N ≤ 2 ^ 256 →
    chanceFew R S.toOutside n A.shadow ≤ ENNReal.ofReal (mainTermsU Λ G n R U w 1.002 (S.model (fewQ R A).shadow) +
      N ^ 3 / 2 ^ 505 + U * (d + 1) * N / 2 ^ 359 + R * n / 2 ^ 149 + n * ((d + C) * N ^ 2) / 2 ^ 496) + n / 2 ^ 256
end Refine.Nilas.Code
