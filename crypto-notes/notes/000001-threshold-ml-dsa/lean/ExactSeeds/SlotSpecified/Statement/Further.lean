import ExactSeeds.SlotSpecified.Statement.Deployed
import ExactSeeds.SlotSpecified.Statement.Written
import SeedEngine.Setup.Statement.Honest
/-! # The whole protocol on slots, on the engine as specified: approvals, the written draw and figures

These claims carry `ApprovedOn` to this game, state the figure of `AtDesign` over the written draw, give figures to the terms of the set-up that are no terms of
solvers, and show what the factor `r + 1` does to the computed terms. The coordinator sets `r + 1`, and no party counts these inputs, so a deployment must cap
it from outside. The terms of solvers for the KEM, for pair keys, for `F` and for the cipher carry no figure, and neither do the terms `hard` and `premises` under the factor. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified
open Classical Finset Function Common Common.Regularity Suite
open SlotRuns (Engine)
open SeedEngine (Sets)
open SeedEngine.Specified (Sizes Dealing dealtSimulator dealtTerms)
open SeedEngine.Setup.Setting (Serves Wire Hedging Derive reorder unhedged freshOpens freshSimulator wiredTerms)
open scoped BigOperators

/-- **A message that counts as signed under a key was approved** by all honest members of a set of approvers, so by at least one honest party. This holds
whatever set-up, engine of key generation and `F` answer. -/
def Approved : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting)
    (B : Type) (RB : B → Type) (C : Finset G.H) (Q : Type) (R : Q → Type) (up : (c : Above Z P B) → Prog Q R (c.Ans RB))
    (under : (kid : S.Kid) → kid.J.E.H → (l : Z.Label (mat kid)) → Prog Q R (Z.Short _ l)) (α : Type)
    (A : Prog (Act Z P B) (Act.Ans RB) α), Γ.Valid → #C ≤ Γ.f →
  Leaves (fun r : α × S.Memory × ((kid : S.Kid) → Store Z kid) => ∀ kid m, (r.2.2 kid).1.1.Signed C m → ∃ D : Finset G.H,
      #D = Γ.approvers ∧ (∀ j ∈ D, j ∉ C → m ∈ ((r.2.2 kid).1.1.party j).mind.approves) ∧ ∃ j ∈ D, j ∉ C)
    (A.serve (parties up C fun kid key x w => (fun y => (y.1, update w kid y.2)) <$> onStore Z H C kid (under kid) key x (w kid))
      (⟨0, fun _ => [], fun _ _ => none⟩, Store.start Z))

section Figures
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {P : SeedEngine.Setup.Setting}
/-- The bound of `Bounded` with figures for the set-up. Take 64 fresh bytes and `2¹²⁸` calls of the hashes of the set-up. On a KEM that fails with a chance of at
most `2⁻¹⁷⁴`, with at most `2⁶⁴` runs among 32 parties, the set-up costs `2⁻¹²⁴` and `2⁻¹⁶⁹` for each run beside the terms of its solvers and finders. With at most
`2⁶⁴` deals it costs `2⁻³¹⁹` beside them, where the terms of solvers are those for `2⁶⁴` deals. -/
def Sharp (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool) (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn)
    (ok : {B : Type} → {RB : B → Type} → Attacker Z P RB → Prop)
    (rest : {B : Type} → {RB : B → Type} → (B → Option (P.Id × P.H × P.Terms)) → P.Simulator B RB → Attacker Z P RB → ℝ) : Prop :=
  (∀ (W : P.Wiring) (D : Hedging W) (A : Attacker Z P (Two (Wire.Ans (W := W)) (Derive.Ans D))), ok A → Fintype.card P.Id ≤ 2 ^ 64 →
    Fintype.card P.H ≤ 32 → W.κ.failure ≤ 1 / 2 ^ 174 → Fintype.card D.Fresh = 2 ^ 512 →
    A.Calls (fun | .setup (.inl (.inl (.hash _))) | .setup (.inl (.inr _)) => true | _ => false) (2 ^ 128) →
    onKem H C cap strong T F D A ≤ wiredTerms (unhedged D ((keyed H C cap strong T F A).via (reorder D))) + 1 / 2 ^ 124 +
      Fintype.card P.Id / 2 ^ 169 + |seedTerms H C cap strong T F (freshOpens D) (freshSimulator D) A| +
      rest (freshOpens D) (freshSimulator D) A) ∧
  ∀ (D : Dealing P) (A : Attacker Z P (Dealing.Post.Ans (D := D))), ok A → Fintype.card D.Fresh = 2 ^ 512 →
    A.Calls (fun | .setup (.inl c) => c.deals | _ => false) (2 ^ 64) → A.Calls (fun | .setup (.inl c) => c.hashes | _ => false) (2 ^ 128) →
    onDealer H C cap strong T F D A ≤ dealtTerms D (keyed H C cap strong T F A) (2 ^ 64) + 1 / 2 ^ 319 +
      |seedTerms H C cap strong T F Dealing.Post.opens (dealtSimulator D) A| + rest Dealing.Post.opens (dealtSimulator D) A
/-- The terms of `AtDesign` that have a figure, beside `hard` and `premises`, at the factor `x`. -/
def computed (brief : Bool) (x : ℝ) : ℝ := machinery brief + 1 / 2 ^ 128 + x * (machinery brief + 1 / 2 ^ 126 + 1.07 / 2 ^ 123)
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- The figure of `AtDesign` for the reduction with the written draw, the same with figures for a set-up with keys of 256 bits and digests of 512, and the
number of requests. -/
def Reaches (X : Xof) (h : ∀ A, (S.J A).D.Sound) (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (C : Finset G.H)
    (strong brief : Bool) (Q r t : ℕ) (m : SeedEngine.Setting.Counts) (n : Counts) (pre : Bytes) (solver : LowBits.Solver) : Prop :=
  let W := plain X .least
  let U := Γ.setting
  let real {B : Type} {RB : B → Type} (opens) (V : P.Simulator B RB) (A : Attacker Z P RB) : Fixed.Forger :=
    toReal X .least (LowBits.reduce W pre solver (2 ^ 38)
      (Online.toStock W U 813 (Protocol.toOnline W Γ (written S.J h) C Q (toWritten S.J h W C (toOne T F opens V X.out C r A)))))
  let hard (D : Fixed.Forger) : ℝ :=
    Fixed.chance X .least strong false D - advantage X .least strong false D (Q + 2 ^ 38) + runsOut X .least strong false D
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm U 813 else U.term) (matrixOf X.G .least rho))
  let rest {B : Type} {RB : B → Type} (opens) (V : P.Simulator B RB) (A : Attacker Z P RB) : ℝ :=
    computed brief (r + 1) + (r + 1) * (1.07 * (hard (real opens V A) + premises))
  Bounded X.out C Q strong T F (Keeps · m n t) rest ∧
  (Fintype.card P.K = 2 ^ 256 → Fintype.card P.Dg = 2 ^ 512 → Sharp X.out C Q strong T F (Keeps · m n t) rest) ∧
  ∀ (B : Type) (RB : B → Type) opens (V : P.Simulator B RB) A, Keeps A m n t → ∀ pk, (real opens V A pk).Calls (·.isRight) (Q + 2 ^ 38)
end Figures

/-- **The set-up at the sizes of the specification.** Each bound of the form `Bounded` has these figures. -/
def SetUpAtSize : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Z : Paging S) (P : SeedEngine.Setup.Setting)
    (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (C : Finset G.H) (cap : ℕ) (strong : Bool)
    (ok : {B : Type} → {RB : B → Type} → Attacker Z P RB → Prop)
    (rest : {B : Type} → {RB : B → Type} → (B → Option (P.Id × P.H × P.Terms)) → P.Simulator B RB → Attacker Z P RB → ℝ),
  Fintype.card P.K = 2 ^ 256 → Fintype.card P.Dg = 2 ^ 512 → Bounded H C cap strong T F @ok @rest → Sharp H C cap strong T F @ok @rest
open Fips204 in
/-- **The figure at the design with the written draw,** under the premises of `AtDesign`. -/
def WrittenAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (h : ∀ A, (S.J A).D.Sound) (Z : Paging S)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Z.top.short P) (F : P.Dg → Z.top.short.Fn) (C : Finset G.H) (strong brief : Bool)
    (Q l l' r t β : ℕ) (z : Sizes) (m : SeedEngine.Setting.Counts) (n : Counts) (pre : Bytes) (solver : LowBits.Solver),
    P.Ok → Z.Fits (matrixOf X.G .least) C z → Z.Sized z l l' m n t β brief → m.names ≤ r + 1 → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
  Reaches X h T F C strong brief Q r t m n pre solver
open Fips204 in
/-- **The same for one deployment,** under the premises of `DeployedAtDesign`. -/
def WrittenDeployed : Prop := ∀ (X : Xof) (Γ : Profile) (I : Installation Γ) (strong brief : Bool) (Q l l' r t β : ℕ) (z : Sizes)
    (m : SeedEngine.Setting.Counts) (n : Counts) (pre : Bytes) (solver : LowBits.Solver), I.P.Ok →
    I.Z.Fits (matrixOf X.G .least) ∅ z → I.Z.Sized z l l' m n t β brief → m.names ≤ r + 1 → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  ∃ h : ∀ A, (I'.S.J A).D.Sound, Reaches (Z := I'.Z) X h I'.T I'.F (I.holders D) strong brief Q r t m n pre solver
/-- **The factor.** The computed terms lie between `2⁻¹¹⁹` and `2⁻¹¹⁸` for one input of key generation, between `2⁻¹⁰⁰` and `2⁻⁹⁹` for `2²⁰` inputs, and between `2⁻⁵⁶` and
`2⁻⁵⁵` for `2⁶⁴`, the count of names in `Met`. With short verdicts they lie within one percent above `2⁻⁸⁵`, `2⁻⁶⁶` and `2⁻²²`. -/
def Factor : Prop :=
  ((1 / 2 ^ 119 < computed false 1 ∧ computed false 1 < 1 / 2 ^ 118) ∧
    (1 / 2 ^ 100 < computed false (2 ^ 20) ∧ computed false (2 ^ 20) < 1 / 2 ^ 99) ∧
    1 / 2 ^ 56 < computed false (2 ^ 64) ∧ computed false (2 ^ 64) < 1 / 2 ^ 55) ∧
  (1 / 2 ^ 85 < computed true 1 ∧ computed true 1 < 1.01 / 2 ^ 85) ∧
    (1 / 2 ^ 66 < computed true (2 ^ 20) ∧ computed true (2 ^ 20) < 1.01 / 2 ^ 66) ∧
    1 / 2 ^ 22 < computed true (2 ^ 64) ∧ computed true (2 ^ 64) < 1.01 / 2 ^ 22
end ExactSeeds.SlotBatch.Joined.Specified
