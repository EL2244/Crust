import Aggregate.Outer.Statement.Constraints
import Aggregate.Outer.Statement.FieldInstances
import Aggregate.Outer.Statement.Keccak
import Aggregate.Outer.Statement.Levels
/-! # The outer verifier from step 2 to step 7 and its soundness statements

This module joins steps 2 to 7 of the outer verifier into one check that runs after the root of level 0 has been read.
It defines the witness of the constraint system of section 5 of specs/aggregate-proof-system.md, the evaluation `tab`
of the stacked tables (the extension Tab of section 6), and the soundness and control statements for this check. It
also lists 24 systems with their layouts and builds each one over the pinned fields. The last twelve are the systems
of the ring digest in section 1 of specs/two-layer-variants.md, and none of the 24 has a byte of section 10 of specs/aggregate-proof-system.md. -/
open Aggregate.Iop.Fields Aggregate.Iop.Keccak Aggregate.Iop.Levels

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

namespace Sys
variable {K E E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4]
  (S : Sys K E E4)

/-- `W` is a witness of the constraint system of section 5 of specs/aggregate-proof-system.md. It is zero at the physical
address of each logical address from `S.ly.top` on. Items 1 to 4 hold (`Items1to4`), and the conditions on call banks
and AND banks that step 3 checks hold as `Keccak.Item5` states them. -/
def Witness [Algebra K E4] (W : ℕ → K) : Prop :=
  (∀ y, S.ly.top ≤ y → W (S.ly.phys y) = 0) ∧ S.Items1to4 W ∧ Item5 S.β S.ly W

/-- The outer verifier after the root of level 0 is read. It draws `nz` pairs (z, y), makes the distinctness test of
Points (`Distinct`), and reads `nz` pairs of halves (step 2). It then runs step 3 (`Keccak.step3`), steps 4 to 6
(`steps456`), and the opening of section 7.3 of specs/aggregate-proof-system.md over the levels `lvs`, with `cm` and `f` mapped into `E` and `f x t` as
the word of column `t` at row `x` of level 0. -/
noncomputable def check [Fintype E] [Algebra K E] (nz : ℕ) (cm : ℕ → K) (lvs : List Lv)
    (f : ℕ → ℕ → K) : Prot Unit :=
  draw (Fin nz → E × E) fun pt => Prot.check (Distinct pt) <| send (Fin nz → E × E) fun hv =>
  (step3 S.ly).bind fun o => (S.steps456 o.1 o.2).bind fun c =>
  levels (fun x => algebraMap K E (cm x)) c.2 S.ly.mu lvs (fun x t => algebraMap K E (f x t))
    (⟨c.1, [], [], [], [], pt, hv, pt, 0⟩ : St E nz)

/-- Level 0 commits exactly the words below `top`. `cols` columns of 2^(mu - k₀) words each make `S.ly.top` words. Also,
`64 * 2 ^ S.ly.lu` divides `S.ly.cut`. -/
def Commits (cols k₀ : ℕ) : Prop :=
  cols * 2 ^ (S.ly.mu - k₀) = S.ly.top ∧ 64 * 2 ^ S.ly.lu ∣ S.ly.cut

/-- The extension Tab of the stacked tables of section 6, evaluated over `E4` at the point `P`. The point lists `MU`
column coordinates, `M` row coordinates, two selector coordinates and `lty` table coordinates. Entry `S.Ms t j x y`
carries the weight eq(P.tab, t) eq(P.sel, j) eq(P.row, x) eq(P.col, y). -/
def tab (P : ℕ → E4) : E4 :=
  ∑ t ∈ range (2 ^ S.lty), ∑ j : Fin 4, ∑ x ∈ range (2 ^ S.M), ∑ y ∈ range (2 ^ S.MU),
    eqv S.lty (drop (S.MU + S.M + 2) P) t * eqv 2 (drop (S.MU + S.M) P) j *
      eqv S.M (drop S.MU P) x * eqv S.MU P y * S.Ms t j x y

end Sys

/-- The claim that `S.tabLam ρ P` equals lam_rho applied to `tab` at the embedding of `P` into `E4`. It holds for every
system, every `ρ` in `E` and every point `P` over `E`. So an evaluator of the table term in step 7 may work in either
field. -/
def TabLamStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Field E4] [Algebra E E4]
    (S : Sys K E E4) (ρ : E) (P : ℕ → E),
    S.tabLam ρ P = S.lam ρ (S.tab fun b => algebraMap E E4 (P b))

/-- The soundness statement for `check`. It assumes a well-formed system (`S.Ok`, `Keccak.Fits`), a level 0 that commits
the words below `top` (`Commits`), every round's error at most `κ` (`Lines` and `levelsOk`), at least two points, and
`cm` injective below 2^27. It also assumes that `f` is zero from column `cols` on and that no element of the list of
candidate witnesses `Candidates` is a witness. Under these hypotheses, the check is doomed at `κ`. -/
def CoreStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] [Field E4]
    [Algebra E E4] [Algebra K E] [Algebra K E4] [IsScalarTower K E E4] (S : Sys K E E4)
    (nz cols : ℕ) (κ : ℚ) (cm : ℕ → K) (l : Lv) (rest : List Lv) (f : ℕ → ℕ → K),
    S.Ok → Fits S.ly → S.Commits cols l.k → S.Lines (Fintype.card E) κ → 2 ≤ nz →
    levelsOk (Fintype.card E) nz κ S.ly.mu (l :: rest) → Set.InjOn cm (Set.Iio (2 ^ 27)) →
    (∀ x t, cols ≤ t → f x t = 0) → (∀ W ∈ Candidates cm S.ly.mu l f, ¬ S.Witness W) →
    Doomed (ENNReal.ofReal κ) (fun _ => True) (S.check nz cm (l :: rest) f)

/-- A control, since a check that refuses every proof is trivially sound. It assumes a well-formed system (`S.Ok`,
`Keccak.Fits`) with `levelsOk` at `κ`, an honest level 0 (`Honest`) for a witness `W`, and 0 <= `ε`. It also assumes
that `ε` lies below the pass chance of the nonce of the Keccak top layer, of the nonce of step 4, of `gm` and of each
level's `gq`, and below the pass chance of `powG 4` times 1 - (1 + C(nz, 2))/|E|. Under these hypotheses, `check` is
not doomed at `ε`. -/
def CoreCompleteStmt : Prop :=
  ∀ (K E E4 : Type) [Field K] [Algebra (ZMod 2) K] [Field E] [Fintype E] [CharP E 2] [Field E4]
    [Algebra E E4] [Algebra K E] [Algebra K E4] [IsScalarTower K E E4] (S : Sys K E E4)
    (nz : ℕ) (κ ε : ℚ) (cm : ℕ → K) (l : Lv) (rest : List Lv) (W : ℕ → K) (f : ℕ → ℕ → K),
    S.Ok → Fits S.ly → levelsOk (Fintype.card E) nz κ S.ly.mu (l :: rest) →
    Honest cm S.ly.mu l W f → S.Witness W → 0 ≤ ε → ε < pass (powG (13 + S.ly.fv)) →
    ε < pass (powG (S.ly.m + 7)) → ε < pass S.gm →
    ε < pass (powG 4) * (1 - (1 + nz.choose 2) / Fintype.card E) → (∀ l' ∈ l :: rest, ε < pass l'.gq) →
    ¬ Doomed (ENNReal.ofReal ε) (fun _ => True) (S.check nz cm (l :: rest) f)

/-- The fixed data of one system. `byte` is the system byte and `ly` the layout of its circuit. `MU`, `M` and `lty` are
the column, row and table bits of its stack, and `cols` is the count of level 0's columns. -/
structure Pin where
  byte : ℕ
  ly : Layout
  (MU M lty cols : ℕ)

/-- This lists the concrete systems, one entry each, in the order that `PinnedStmt` pairs them with their parameters. Each
entry holds a system byte and the layout of its constraint system. It also holds the stack dimensions `MU`, `M` and
`lty`, and the number `cols` of columns that level 0 commits. -/
def pins : List Pin := [
  ⟨185, ⟨20, 6, 0, 128, 1, 13, 8, 393216⟩, 20, 18, 4, 40⟩,
  ⟨187, ⟨20, 6, 0, 128, 1, 13, 8, 393216⟩, 20, 18, 4, 40⟩,
  ⟨189, ⟨22, 6, 0, 509, 3, 16, 9, 1572864⟩, 22, 21, 4, 40⟩,
  ⟨191, ⟨22, 6, 0, 509, 3, 16, 9, 1572864⟩, 22, 21, 4, 40⟩,
  ⟨231, ⟨20, 6, 0, 149, 1, 14, 9, 294912⟩, 20, 19, 4, 46⟩,
  ⟨233, ⟨20, 6, 0, 149, 1, 14, 9, 294912⟩, 20, 19, 4, 46⟩,
  ⟨235, ⟨22, 6, 0, 592, 3, 16, 9, 1179648⟩, 22, 21, 4, 46⟩,
  ⟨237, ⟨22, 6, 0, 592, 3, 16, 9, 1179648⟩, 22, 21, 4, 46⟩,
  ⟨247, ⟨20, 6, 0, 179, 1, 14, 9, 131072⟩, 21, 19, 4, 56⟩,
  ⟨249, ⟨20, 6, 0, 179, 1, 14, 9, 131072⟩, 21, 19, 4, 56⟩,
  ⟨251, ⟨22, 6, 0, 712, 4, 16, 10, 524288⟩, 22, 21, 4, 56⟩,
  ⟨253, ⟨22, 6, 0, 712, 4, 16, 10, 524288⟩, 22, 21, 4, 56⟩,
  ⟨17, ⟨20, 6, 0, 128, 1, 13, 8, 393216⟩, 20, 18, 4, 40⟩,
  ⟨19, ⟨20, 6, 0, 128, 1, 13, 8, 393216⟩, 20, 18, 4, 40⟩,
  ⟨21, ⟨22, 6, 0, 510, 2, 16, 9, 1572864⟩, 22, 21, 4, 40⟩,
  ⟨23, ⟨22, 6, 0, 510, 2, 16, 9, 1572864⟩, 22, 21, 4, 40⟩,
  ⟨113, ⟨20, 6, 0, 149, 1, 14, 8, 294912⟩, 20, 19, 4, 46⟩,
  ⟨115, ⟨20, 6, 0, 149, 1, 14, 8, 294912⟩, 20, 19, 4, 46⟩,
  ⟨117, ⟨22, 6, 0, 593, 2, 16, 9, 1179648⟩, 22, 21, 4, 46⟩,
  ⟨119, ⟨22, 6, 0, 593, 2, 16, 9, 1179648⟩, 22, 21, 4, 46⟩,
  ⟨25, ⟨20, 6, 0, 179, 1, 14, 9, 131072⟩, 21, 19, 4, 56⟩,
  ⟨27, ⟨20, 6, 0, 179, 1, 14, 9, 131072⟩, 21, 19, 4, 56⟩,
  ⟨121, ⟨22, 6, 0, 713, 2, 16, 10, 589824⟩, 22, 21, 4, 55⟩,
  ⟨123, ⟨22, 6, 0, 713, 2, 16, 10, 589824⟩, 22, 21, 4, 55⟩]

/-- The system of the pin `p` over the pinned fields `Fields.K`, `Fields.E2` and `Fields.E4`. It takes the grinding value
`gm` of step 6, any matrices `Ms` and any statement `stmt`. Its other fields are the layout and stack dimensions of
`p`, the circuit's table number 0, and the constants `Fields.p0L`, `Fields.p1L` and `Fields.β`. -/
noncomputable def Pin.sys (p : Pin) (gm : ℕ) (Ms : ℕ → Fin 4 → ℕ → ℕ → Fields.E4)
    (stmt : List Fields.K) : Sys Fields.K E2 Fields.E4 :=
  ⟨p.ly, gm, p.MU, p.M, p.lty, 0, Ms, p0L, p1L, β, stmt⟩

/-- The lists `pins` and `Levels.classes` name the same system bytes in the same order, and paired entries agree on `mu`
and `sl`. For each pair, take any matrices `Ms`, any statement of at most 2^sl words, and any rows `f` of level 0 that
are zero from column `cols` on. Let `l :: rest` be the pair's levels, and suppose that the list of candidate witnesses
`Candidates` for `f` at level `l` holds no witness of the system. Then `check`, run over the fields of section 1 with
five sample points, the code points `Fields.cm` and the pair's grinding value `gm`, is `Doomed` at 2^-142. That is, no
prover passes each round with a chance above 2^-142. -/
def PinnedStmt : Prop :=
  pins.map Pin.byte = classes.map Prod.fst ∧
  ∀ pc ∈ pins.zip classes, pc.1.ly.mu = pc.2.2.mu ∧ pc.1.ly.sl = pc.2.2.sl ∧
    ∀ (Ms : ℕ → Fin 4 → ℕ → ℕ → Fields.E4) (stmt : List Fields.K) (l : Lv) (rest : List Lv)
      (f : ℕ → ℕ → Fields.K),
      pc.2.2.levels = l :: rest → stmt.length ≤ 2 ^ pc.1.ly.sl → (∀ x t, pc.1.cols ≤ t → f x t = 0) →
      (∀ W ∈ Candidates Fields.cm pc.1.ly.mu l f, ¬ (pc.1.sys pc.2.2.gm Ms stmt).Witness W) →
      Doomed (ENNReal.ofReal ((1 / 2 ^ 142 : ℚ) : ℝ)) (fun _ => True)
        ((pc.1.sys pc.2.2.gm Ms stmt).check 5 Fields.cm (l :: rest) f)

end Aggregate.Iop
