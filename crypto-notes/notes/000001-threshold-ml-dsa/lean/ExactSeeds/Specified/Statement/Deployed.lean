import ExactSeeds.Specified.Statement.Claims
import ExactSeeds.Specified.Statement.Moves
/-! # The whole protocol on the engine as specified: one deployment for all corrupt sets

The data of `Statement.Claims` fit one corrupt set. A *deployment* is one engine of runs, one suite, one way to hash and to read streams, one set-up and one
function `F`, written for no corrupt holder. This file moves them, field by field, to each set `D` of corrupt parties of the set-up and each set `U` of `f`
holders that holds the corrupt holders. The claims say that the moved data meet all premises, and that one deployment has the bounds of `Unforgeable` and
`AtDesign` for each such pair of sets. These bounds hold for each KEM and each dealer of the moved set-up, and `Move.wiring` moves the KEM, the listed keys and
the PRF of a deployment. No definition moves a `Hedging` or a `Dealing`. The moved data still name `U`. By reading, only the proof needs it, and no claim says
so. -/
noncomputable section
namespace ExactSeeds.Joined.Specified
open Classical Finset Function Common Common.Regularity Suite
open Shares (Engine)
open SeedEngine (Sets)
open SeedEngine.Specified (Sizes price)
open SeedEngine.Setup.Setting (Serves)
open scoped BigOperators

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Z : Paging S) (C : Finset G.H) (U : Sets G.H Γ.f)
/-- Hashes, streams and strings for the corrupt set `C` and the set `U` of the proof. -/
def Paging.under : Paging (S.under C U) where
  Y₀ := Move.hashing (E := S.E) _ Z.Y₀
  own := Move.streaming (E := S.E) _ Z.own
  fill₀ := Move.fill (E := S.E) _ Z.fill₀
  Y A := Move.hashing (E := (S.J A).E) _ (Z.Y A)
  low A := Move.streaming (E := (S.J A).E) _ (Z.low A)
  fill A := Move.fill (E := (S.J A).E) _ (Z.fill A)
  label A := ⟨fun u => Z.label A (Move.runLabel U u), fun u v e => by
    have := (Z.label A).injective e
    cases u <;> cases v <;> cases this <;> rfl⟩
  read A u y := Move.runValue U u (Z.read A _ y)
  seeds A u h := by
    obtain ⟨x, V, e⟩ := Z.seeds A _ h
    cases u <;> cases e
    exact ⟨_, _, rfl⟩
  degree := Z.degree
/-- Each label, as the deployment names it, with the same type of answers. -/
def Paging.back : (Z.under C U).top.short.Label → Z.top.short.Label
  | .inl u => .inl (Move.label (E := S.E) _ u)
  | .inr (a, ⟨kid, .inl u⟩) => .inr (a, ⟨kid, .inl (Move.label (E := Kid.J (S := S) kid |>.E) _ u)⟩)
  | .inr (a, ⟨kid, .inr y⟩) => .inr (a, ⟨kid, .inr y⟩)
def Paging.same : (l : (Z.under C U).top.short.Label) → Z.top.short.Ans (Z.back C U l) ≃ (Z.under C U).top.short.Ans l
  | .inl _ | .inr (_, ⟨_, .inl _⟩) | .inr (_, ⟨_, .inr _⟩) => .refl _
theorem Paging.back_injective : Injective (Z.back C U) := by
  refine LeftInverse.injective (g := fun
    | .inl u => .inl (Move.label (E := (S.under C U).E) S.E.corrupt u)
    | .inr (a, ⟨kid, .inl u⟩) => .inr (a, ⟨kid, .inl (Move.label (E := (kid.J.under C U).E) kid.J.E.corrupt u)⟩)
    | .inr (a, ⟨kid, .inr y⟩) => .inr (a, ⟨kid, .inr y⟩)) ?_
  rintro (u | ⟨a, kid, u | y⟩)
  · cases u <;> rfl
  · cases u <;> rfl
  · rfl

variable (Γ) in
/-- The data of the whole protocol. -/
structure Installation where
  G : Engine Γ
  S : Suite Γ G
  Z : Paging S
  P : SeedEngine.Setup.Setting
  T : Serves S.E Z.top.short P
  F : P.Dg → Z.top.short.Fn
namespace Installation
variable (I : Installation Γ)
/-- The holders among the parties `D` of the set-up. -/
def holders (D : Finset I.P.H) : Finset I.G.H := {j | I.T.same (I.S.holder j) ∈ D}
/-- The installation for the corrupt parties `D` and the set `U` of the proof. -/
def under (D : Finset I.P.H) (U : Sets I.G.H Γ.f) : Installation Γ where
  G := toward I.G U
  S := I.S.under (I.holders D) U
  Z := I.Z.under _ U
  P := Move.parties I.P D
  T := { same := I.T.same, fits := I.T.fits, all := I.T.all, set := I.T.set, key := I.T.key
         corrupt := fun j => (mem_map_equiv.trans (mem_filter.trans
           ((and_iff_right (mem_univ _)).trans (Eq.to_iff (congrArg (I.T.same · ∈ D) (I.S.holder.apply_symm_apply j)))))).symm
         has := fun τ h V => (I.T.has τ h V).trans (by rcases V with _ | _ <;> rfl)
         label := (⟨_, I.Z.back_injective _ U⟩ : _ ↪ _).trans I.T.label
         answer := fun l => (I.T.answer _).trans (I.Z.same _ U l) }
  F n k l := I.Z.same _ U l (I.F n k _)
end Installation

/-- **A deployment serves each pair of sets.** The moved data meet all premises and have the same sizes. The terms for batches and the reads in a step are
those of the deployment, and the prices are no larger. -/
def Deploys : Prop := ∀ (expandA : Rho → Mat) (Γ : Profile) (I : Installation Γ) (z : Sizes), I.P.Ok → I.Z.Fits expandA ∅ z →
    ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  I'.P.Ok ∧ I'.Z.Fits expandA (I.holders D) z ∧ (∀ m p c, price I'.Z.Y₀ I'.S.X z m p c ≤ price I.Z.Y₀ I.S.X z m p c) ∧
  (∀ A, (I'.S.J A).stepReads = (I.S.J A).stepReads ∧ (∀ n, (I'.S.J A).term n z.k = (I.S.J A).term n z.k) ∧
    ∀ n t, reading I'.Z A z n t ≤ reading I.Z A z n t) ∧
  ∀ l l' m n t β, I.Z.Sized z l l' m n t β → I'.Z.Sized z l l' m n t β
/-- **The form of Theorem 10 for one deployment.** The bound of `Unforgeable` holds for each set of corrupt parties whose holders lie in a set of `f`. All
terms but the chance of the stock forger and those for the set-up and for `F` read the deployment alone. -/
def Deployed : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (I : Installation Γ) (Q L r t β : ℕ) (z : Sizes)
    (η ε : ℝ) (strong : Bool) (m : SeedEngine.Setting.Counts) (n : Counts), I.P.Ok → I.Z.Fits expandA ∅ z → m.names ≤ r + 1 →
    (∀ M, (I.S.J M).stepReads ≤ β) → (∀ M, reading I.Z M z n t ≤ η) → (∀ M, (I.S.J M).term (more n) z.k ≤ ε) → Γ.σ.delta < 1 →
    ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  let C := I.holders D
  ∃ h : ∀ A, (I'.S.J A).D.Sound,
  let W : World := .plain H expandA
  let Y := Γ.setting
  let stock {B : Type} {RB : B → Type} (opens) (V : I'.P.Simulator B RB) (A : Attacker I'.Z I'.P RB) :=
    Online.toStock W Y L (toOnline I'.S.J h W C Q (toOne I'.T I'.F opens V H C r A))
  Bounded (Z := I'.Z) H C Q strong I'.T I'.F (Keeps · m n t) (fun opens V A => price I.Z.Y₀ I.S.X z (raw m) m.hashes (allReads I.G m n t β) + (r + 1) *
    ((n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + I.G.bound (more n).runs z.k + Y.theta ^ Q *
      ((if strong then W.suf65 true (L + 1) (stock opens V A) else W.euf65 true (L + 1) (stock opens V A)) +
        (𝔼 rho, min 1 (Q * (if strong then Further.strongTerm Y L else Y.term) (expandA rho))) + Q / 2 ^ 299))) ∧
  ∀ (B : Type) (RB : B → Type) opens (V : I'.P.Simulator B RB) A pk, (stock opens V A pk).Calls Sum.isRight Q
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **One deployment at the design.** The figure of `AtDesign` holds for each such set. -/
def DeployedAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (I : Installation Γ) (strong : Bool) (Q l l' r t β : ℕ) (z : Sizes)
    (m : SeedEngine.Setting.Counts) (n : Counts) (pre : Bytes) (solver : LowBits.Solver), I.P.Ok →
    I.Z.Fits (matrixOf X.G .least) ∅ z → I.Z.Sized z l l' m n t β → m.names ≤ r + 1 → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  let C := I.holders D
  ∃ h : ∀ A, (I'.S.J A).D.Sound,
  let W := plain X .least
  let Y := Γ.setting
  let real {B : Type} {RB : B → Type} (opens) (V : I'.P.Simulator B RB) (A : Attacker I'.Z I'.P RB) : Fixed.Forger :=
    toReal X .least (LowBits.reduce W pre solver (2 ^ 38)
      (Online.toStock W Y 813 (toOnline I'.S.J h W C Q (toOne I'.T I'.F opens V X.out C r A))))
  let hard (D : Fixed.Forger) : ℝ :=
    Fixed.chance X .least strong false D - advantage X .least strong false D (Q + 2 ^ 38) + runsOut X .least strong false D
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm Y 813 else Y.term) (matrixOf X.G .least rho))
  Bounded (Z := I'.Z) X.out C Q strong I'.T I'.F (Keeps · m n t) (fun opens V A => 1 / 2 ^ 120 + 1 / 2 ^ 128 +
    (r + 1) * (1 / 2 ^ 120 + 1 / 2 ^ 126 + 1.07 * (hard (real opens V A) + premises + 1 / 2 ^ 123))) ∧
  ∀ (B : Type) (RB : B → Type) opens (V : I'.P.Simulator B RB) A, Keeps A m n t → ∀ pk, (real opens V A pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.Joined.Specified
