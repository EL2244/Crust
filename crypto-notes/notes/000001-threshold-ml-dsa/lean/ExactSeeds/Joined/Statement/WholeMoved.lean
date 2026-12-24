import ExactSeeds.Joined.Statement.WholeDeployed
/-! # The whole protocol: one deployment for all corrupt sets

As in `Statement.Deployed`, the types of the engine and of the set-up of keys name the corrupt set. A *deployment* of the whole protocol is
one engine of runs, one suite, one way to read streams, one set-up with its KEM, and one function `F`, written for no corrupt holder. This
file moves them, field by field, to each set `D` of corrupt parties of the set-up and each set `U` of `f` holders that holds the corrupt
holders. The claims say that the moved data meet all premises, and that one deployment has the bounds of `WholeUnforgeable` and
`WholeAtDesign` for each such pair of sets. The reductions run the conditional draw of `rule`. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity
open Shares (Engine)
open SeedEngine (Setting Sets)
open SeedEngine.Setup.Setting (Serves)
open Suite
open scoped BigOperators

namespace Move
/-! ## Labels and their values -/

section Engine
variable {E : Setting} (C : Finset E.H)
/-- A label of the engine, as the deployment names it. -/
def label : (setting E C).Use → E.Use
  | .seed n U => .seed n U | .join n j v => .join n j v | .pad r g a => .pad r g a | .verdict g v a => .verdict g v a
  | .cover r g B => .cover r g B
def side (s : E.Side) : (setting E C).Side :=
  ⟨s.nu, s.coin, s.nbit, s.kbit, s.part, fun c i m => element C c (s.level c i m), fun c x => element C c (s.last c x)⟩
def value : (u : (setting E C).Use) → (label C u).Ans → u.Ans
  | .seed .., y => (y.1, side C y.2.1, fun j c t => element C c (y.2.2 j c t))
  | .join .., y | .cover .., y => y
  | .pad .., y => msg C y
  | .verdict .., y => fun c => element C c (y c)
end Engine
section Runs
variable {Γ : Profile} {G : Engine Γ} (U : Sets G.H Γ.f)
/-- The same for the labels of runs. -/
def runLabel : Use (toward G U) → Use G
  | .seed x V => .seed x V | .pad r g a => .pad r g a | .verdict g v a => .verdict g v a | .mac g j v => .mac g j v
def places (y : G.One) : (toward G U).One
  | .plain c x => y (.plain c x) | .level c t m => y (.level c t m) | .opened c => y (.opened c)
def runValue : (u : Use (toward G U)) → (runLabel U u).Ans → u.Ans
  | .seed .., y => (places U y.1, y.2)
  | .pad .., y => fun a => places U (y a)
  | .verdict .., y | .mac .., y => y
end Runs

/-! ## Key generation and the set-up of keys -/

@[reducible] def keySets (K : Prep.Key.Design) (C : Finset K.base.H) (U : K.base.Sets) : Prep.Key.Design :=
  { K with base := setting K.base C, chosen := ⟨U⟩ }
variable {K : Prep.Key.Design} (C : Finset K.base.H) (U : K.base.Sets)
def keyOrder (y : K.Order) : (keySets K C U).Order := ⟨y.dealer, program (E := K.setting) C y.frame⟩
/-- The order of a program is the moved order. By `WholeDeploys` the test refuses no program of an input that parses. -/
def keyPicker (π : K.Picker) : (keySets K C U).Picker where
  get P := ((π.get (program (E := (keySets K C U).setting) K.base.corrupt P)).map (keyOrder C U)).filter
    fun y => Prep.Key.Design.program y = P
  ok _ _ e :=
    let ⟨a, b⟩ := Option.filter_eq_some_iff.1 e
    let ⟨y, c, d⟩ := Option.map_eq_some_iff.1 a
    ⟨of_decide_eq_true b, d ▸ (π.ok _ y c).2⟩
@[reducible] def parties (P : SeedEngine.Setup.Setting) (D : Finset P.H) : SeedEngine.Setup.Setting := { P with corrupt := D }
def wiring {P : SeedEngine.Setup.Setting} (D : Finset P.H) (W : P.Wiring) : (parties P D).Wiring where
  κ := W.κ
  ek := W.ek
  F k
    | (n, a, .inl (.key V)) => W.F k (n, a, .inl (.key V))
    | (n, a, .inl (.send V j l)) => W.F k (n, a, .inl (.send V j l))
    | (n, a, .inl (.echo j l h)) => W.F k (n, a, .inl (.echo j l h))
    | (n, a, .inr y) => W.F k (n, a, .inr y)
end Move

variable {Γ : Profile} {G : Engine Γ}
/-- The suite for the corrupt set `C` and the set `U` of the proof. -/
def Suite.under (S : Suite Γ G) (C : Finset G.H) (U : Sets G.H Γ.f) : Suite Γ (toward G U) :=
  let C' := C.map S.holder.toEmbedding
  let U' : S.K.base.Sets := if h : #(U.1.map S.holder.toEmbedding) = S.K.base.f then ⟨_, h⟩ else S.K.base.plus
  ⟨Move.keySets S.K C' U', Move.profile (E := S.E) C' S.X, Move.keyPicker C' U' S.π, S.holder, fun A => (S.J A).under C U⟩
variable {S : Suite Γ G} (Y : S.Keyring) (C : Finset G.H) (U : Sets G.H Γ.f)
/-- Streams have the same types, and programs read them as in the deployment. -/
def Suite.Keyring.under : (S.under C U).Keyring where
  Key := Y.Key
  Raw₀ u := Y.Raw₀ (Move.label (E := S.E) _ u)
  Raw₁ A u := Y.Raw₁ A (Move.label (E := (S.J A).E) _ u)
  Raw₂ u := Y.Raw₂ (Move.runLabel U u)
  raw₀ _ := Y.raw₀ _
  raw₁ _ _ := Y.raw₁ ..
  raw₂ _ := Y.raw₂ _
  some₀ _ := Y.some₀ _
  some₁ _ _ := Y.some₁ ..
  some₂ _ := Y.some₂ _
  read₀ p u y := Move.value (E := S.E) _ u (Y.read₀ (Move.program (E := (S.under C U).E) S.E.corrupt p) _ y)
  read₁ A p u y := Move.value (E := (S.J A).E) _ u
    (Y.read₁ A (Move.program (E := ((S.J A).under C U).E) (S.J A).E.corrupt p) _ y)
  read₂ u y := Move.runValue U u (Y.read₂ _ y)
  degree := Y.degree
/-- Each label, as the deployment names it, with the same type of streams. -/
def Suite.Keyring.back : (Y.under C U).keying.Label → Y.keying.Label
  | .inl u => .inl (Move.label (E := S.E) _ u)
  | .inr (a, ⟨kid, .inl u⟩) => .inr (a, ⟨kid, .inl (Move.label (E := Kid.J (S := S) kid |>.E) _ u)⟩)
  | .inr (a, ⟨kid, .inr u⟩) => .inr (a, ⟨kid, .inr (Move.runLabel U u)⟩)
def Suite.Keyring.same : (l : (Y.under C U).keying.Label) → Y.keying.Ans (Y.back C U l) ≃ (Y.under C U).keying.Ans l
  | .inl _ | .inr (_, ⟨_, .inl _⟩) | .inr (_, ⟨_, .inr _⟩) => .refl _
theorem Suite.Keyring.back_injective : Injective (Y.back C U) := by
  refine LeftInverse.injective (g := fun
    | .inl u => .inl (Move.label (E := (S.under C U).E) S.E.corrupt u)
    | .inr (a, ⟨kid, .inl u⟩) => .inr (a, ⟨kid, .inl (Move.label (E := (kid.J.under C U).E) kid.J.E.corrupt u)⟩)
    | .inr (a, ⟨kid, .inr u⟩) => .inr (a, ⟨kid, .inr (Move.runLabel (G := toward G U) G.plus u)⟩)) ?_
  rintro (u | ⟨a, kid, u | u⟩) <;> cases u <;> rfl

variable (Γ) in
/-- All data of the whole protocol. -/
structure Installation where
  G : Engine Γ
  S : Suite Γ G
  Y : S.Keyring
  P : SeedEngine.Setup.Setting
  T : Serves S.E Y.keying P
  F : P.Dg → Y.keying.Fn
  W : P.Wiring
namespace Installation
variable (I : Installation Γ)
/-- The premises, for the corrupt holders `C`. -/
structure Fits (expandA : Rho → Mat) (C : Finset I.G.H) (k : ℕ) (δ : ℝ) (apart : ℕ) : Prop where
  setUp : I.P.Ok
  key : I.S.Fits expandA C k
  batches : ∀ A, (I.S.J A).Fits A C k
  runs : I.G.Fits C k
  reads : I.Y.Reads δ apart
/-- The holders among the parties `D` of the set-up. -/
def holders (D : Finset I.P.H) : Finset I.G.H := {j | I.T.same (I.S.holder j) ∈ D}
/-- The installation for the corrupt parties `D` and the set `U` of the proof. -/
def under (D : Finset I.P.H) (U : Sets I.G.H Γ.f) : Installation Γ where
  G := toward I.G U
  S := I.S.under (I.holders D) U
  Y := I.Y.under _ U
  P := Move.parties I.P D
  T := { same := I.T.same, fits := I.T.fits, all := I.T.all, set := I.T.set, key := I.T.key
         corrupt := fun j => (mem_map_equiv.trans (mem_filter.trans
           ((and_iff_right (mem_univ _)).trans (Eq.to_iff (congrArg (I.T.same · ∈ D) (I.S.holder.apply_symm_apply j)))))).symm
         has := fun τ h V => (I.T.has τ h V).trans (by rcases V with _ | _ <;> rfl)
         label := (⟨_, I.Y.back_injective _ U⟩ : _ ↪ _).trans I.T.label
         answer := fun l => (I.T.answer _).trans (I.Y.same _ U l) }
  F n k l := I.Y.same _ U l (I.F n k _)
  W := Move.wiring D I.W
end Installation

/-- **A deployment serves each pair of sets.** The moved data meet all premises and have the same sizes. Their terms are those of the
deployment, and the prices of reading are no larger. -/
def WholeDeploys : Prop := ∀ (expandA : Rho → Mat) (Γ : Profile) (I : Installation Γ) (k apart : ℕ) (δ : ℝ),
    I.Fits expandA ∅ k δ apart → ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  I'.Fits expandA (I.holders D) k δ apart ∧ (∀ m, SeedEngine.Setting.bound I'.S.X m k 1 = SeedEngine.Setting.bound I.S.X m k 1) ∧
  (∀ m c, I'.S.E.readCost m c δ apart ≤ I.S.E.readCost m c δ apart) ∧
  (∀ A n, (I'.S.J A).term n k = (I.S.J A).term n k ∧ reading (I'.S.J A) n δ apart ≤ reading (I.S.J A) n δ apart) ∧
  (∀ l n, Sized I.S.J l n → Sized I'.S.J l n) ∧
  ∀ l m, I.S.E.Paired l ∧ I.S.E.Rings l I.S.X.used ∧ SeedEngine.Setting.Counts.Capped m I.S.X →
    I'.S.E.Paired l ∧ I'.S.E.Rings l I'.S.X.used ∧ SeedEngine.Setting.Counts.Capped m I'.S.X
/-- **The form of Theorem 10 for one deployment.** The bound of `WholeUnforgeable` holds for each set of corrupt parties whose holders lie in a set
of `f`. All terms but the chance of the stock forger, the terms of the solvers and finders, the failures of the KEM and the price of reading in key generation read the
deployment alone. -/
def WholeDeployed : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (I : Installation Γ)
    (Q L k r pairs apart : ℕ) (δ η ε : ℝ) (m : SeedEngine.Setting.Counts) (n : Counts), I.Fits expandA ∅ k δ apart →
    m.names ≤ r + 1 → (∀ A, reading (I.S.J A) n δ apart ≤ η) → (∀ A, (I.S.J A).term n k ≤ ε) → Γ.σ.delta < 1 →
    ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  let C := I.holders D
  ∃ h : ∀ A, (I'.S.J A).D.Sound, ∀ B : I'.S.Attacker I'.W, B.Keeps m n pairs →
  let V : World := .plain H expandA
  let Z := Γ.setting
  let B' := Online.toStock V Z L (toOnline I'.S.J h V C Q (toOne I'.Y I'.T I'.F I'.W H C r B))
  let first (strong : Bool) := forKeys I'.Y I'.T I'.F I'.W H C Q strong B m pairs δ apart + SeedEngine.Setting.bound I.S.X m k 1
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + I.G.bound n.runs k
  wholeGame I'.Y I'.T I'.F I'.W H C Q false B ≤ first false + (r + 1) * (each + Z.theta ^ Q *
    (V.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Z.term (expandA rho))) + Q / 2 ^ 299)) ∧
  wholeGame I'.Y I'.T I'.F I'.W H C Q true B ≤ first true + (r + 1) * (each + Z.theta ^ Q *
    (V.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm Z L (expandA rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **One deployment at the design.** The figure of `WholeAtDesign` holds for each such set. -/
def WholeDeployedAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (I : Installation Γ) (strong : Bool) (Q l l' r pairs apart : ℕ)
    (δ η : ℝ) (m : SeedEngine.Setting.Counts) (n : Counts) (pre : Bytes) (solver : LowBits.Solver),
    I.Fits (matrixOf X.G .least) ∅ (q ^ 11) δ apart → m.names ≤ r + 1 → (∀ A, reading (I.S.J A) n δ apart ≤ η) →
    I.S.E.Paired l → I.S.E.Rings l I.S.X.used → m.Capped I.S.X → Sized I.S.J l' n → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    ∀ (D : Finset I.P.H) (U : Sets I.G.H Γ.f), I.holders D ⊆ U.1 →
  let I' := I.under D U
  let C := I.holders D
  ∃ h : ∀ A, (I'.S.J A).D.Sound, ∀ B : I'.S.Attacker I'.W, B.Keeps m n pairs →
  let V := plain X .least
  let Z := Γ.setting
  let B' := toOnline I'.S.J h V C Q (toOne I'.Y I'.T I'.F I'.W X.out C r B)
  let A : Fixed.Forger := toReal X .least (LowBits.reduce V pre solver (2 ^ 38) (Online.toStock V Z 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false A - advantage X .least strong false A (Q + 2 ^ 38) + runsOut X .least strong false A
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical V pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm Z 813 else Z.term) (matrixOf X.G .least rho))
  wholeGame I'.Y I'.T I'.F I'.W X.out C Q strong B ≤ forKeys I'.Y I'.T I'.F I'.W X.out C Q strong B m pairs δ apart + 1 / 2 ^ 120 +
    (r + 1) * (1 / 2 ^ 120 + 1 / 2 ^ 127 + η + 1.07 * (hard + premises + 1 / 2 ^ 123))
end ExactSeeds.Joined
