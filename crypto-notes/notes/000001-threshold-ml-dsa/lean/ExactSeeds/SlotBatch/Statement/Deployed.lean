import ExactSeeds.SlotBatch.Statement.WholeCalls
import ExactSeeds.Joined.Statement.WholeMoved
/-! # The signer on slots: one deployment for all corrupt sets

The types of the engine and of the set-up of keys name the corrupt set `C` and the set `C⁺` of the proof. As in `Joined.Statement.Deployed` and
`Joined.Statement.WholeMoved`, a *deployment* is written for no corrupt holder, and it moves field by field to each pair of sets. The move
of programs and profiles of the engine is taken from there. Slots, routes and layouts move unchanged. The game still names `C⁺`, and the
reductions run the conditional draw of `rule`, which `Statement.Written` and `Statement.WrittenMore` write out. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common Common.Regularity
open SlotRuns (Engine)
open SeedEngine (Setting Sets)
open SeedEngine.Setup.Setting (Serves)
open Prep (Design)
open Suite
open scoped BigOperators

namespace Move
export ExactSeeds.Joined.Move (setting wire form role address program profile label value parties wiring)

/-! ## Designs and set-ups under another pair of sets -/

@[reducible] def forSets {N : ℕ} (D : Design N) (C : Finset D.base.H) (U : D.base.Sets) : Design N :=
  { D with base := setting D.base C, chosen := ⟨U⟩ }
section Batches
variable {N : ℕ} {D : Design N} (C : Finset D.base.H) (U : D.base.Sets)
def order (y : D.Order) : (forSets D C U).Order :=
  ⟨y.r, y.dealer, y.leader, y.further, y.source, program (E := D.setting) C y.frame,
    ⟨y.slots.place, y.slots.carried, y.slots.number, y.slots.tie, y.slots.holds⟩⟩
/-- The order of a program is the moved order. The test is the one that each picker meets, and by `Deploys` it refuses no program that an input names. -/
def picker (π : D.Picker) : (forSets D C U).Picker where
  get P := ((π.get (program (E := (forSets D C U).setting) D.base.corrupt P)).map (order C U)).filter
    fun y => y.Ok ∧ Design.program y = P
  ok _ _ e := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
end Batches

/-! ## Key generation -/

@[reducible] def keySets (K : Prep.Key.Design) (C : Finset K.base.H) (U : K.base.Sets) : Prep.Key.Design :=
  { K with base := setting K.base C, chosen := ⟨U⟩ }
section Key
variable {K : Prep.Key.Design} (C : Finset K.base.H) (U : K.base.Sets)
def keyOrder (y : K.Order) : (keySets K C U).Order :=
  ⟨y.dealer, program (E := K.setting) C y.frame, ⟨y.slots.place, y.slots.number, y.slots.tie, y.slots.holds⟩⟩
/-- The order of a program is the moved order. By `WholeDeploys` the test refuses no program that an input names. -/
def keyPicker (π : K.Picker) : (keySets K C U).Picker where
  get P := ((π.get (program (E := (keySets K C U).setting) K.base.corrupt P)).map (keyOrder C U)).filter
    fun y => Prep.Key.Design.program y = P
  ok _ _ e :=
    let ⟨a, b⟩ := Option.filter_eq_some_iff.1 e
    let ⟨y, c, d⟩ := Option.map_eq_some_iff.1 a
    ⟨of_decide_eq_true b, d ▸ (π.ok _ y c).2⟩
end Key
end Move

variable {Γ : Profile}
/-- The engine of runs with the set `U` of the proof. -/
@[reducible] def toward (G : Engine Γ) (U : Sets G.H Γ.f) : Engine Γ := { G with plus := U }
/-- The set-up for the corrupt set `C` and the set `U` of the proof. -/
def Setup.under {G : Engine Γ} (J : Setup Γ G) (C : Finset G.H) (U : Sets G.H Γ.f) : Setup Γ (toward G U) :=
  let C' := C.map J.holder.toEmbedding
  let U' : J.D.base.Sets := if h : #(U.1.map J.holder.toEmbedding) = J.D.base.f then ⟨_, h⟩ else J.D.base.plus
  ⟨Move.forSets J.D C' U', Move.profile (E := J.E) C' J.X, Move.picker C' U' J.π, J.online, J.holder, J.slot, J.bits, J.digest,
    J.keyed⟩

namespace Move
variable {G : Engine Γ} (U : Sets G.H Γ.f)
/-- A label of runs, as the deployment names it, and its values. -/
def runLabel : Use (toward G U) → Use G
  | .seed x V => .seed x V | .pad r g a => .pad r g a | .verdict g v a => .verdict g v a | .mac g j v => .mac g j v
  | .cover r g B => .cover r g B
def places (y : G.One) : (toward G U).One
  | .plain c x => y (.plain c x) | .level c t m => y (.level c t m) | .opened c s => y (.opened c s)
def runValue : (u : Use (toward G U)) → (runLabel U u).Ans → u.Ans
  | .seed .., y => (places U y.1, y.2)
  | .pad .., y => fun a => places U (y a)
  | .verdict .., y | .mac .., y => y
  | .cover .., y => fun | .two => y .two | .short => y .short | .long => y .long
end Move

variable (Γ) in
/-- One engine of runs, and one set-up for each matrix. -/
structure Deployment where (G : Engine Γ) (J : Mat → Setup Γ G)
namespace Deployment
variable (P : Deployment Γ)
/-- The premises, for no corrupt holder. -/
def Ok (k : ℕ) : Prop := P.G.Fits ∅ k ∧ ∀ A, (P.J A).Fits A ∅ k
def under (C : Finset P.G.H) (U : Sets P.G.H Γ.f) (A : Mat) : Setup Γ (toward P.G U) := (P.J A).under C U
end Deployment

variable {G : Engine Γ}
/-- The suite for the corrupt set `C` and the set `U` of the proof. -/
def Suite.under (S : Suite Γ G) (C : Finset G.H) (U : Sets G.H Γ.f) : Suite Γ (toward G U) :=
  let C' := C.map S.holder.toEmbedding
  let U' : S.K.base.Sets := if h : #(U.1.map S.holder.toEmbedding) = S.K.base.f then ⟨_, h⟩ else S.K.base.plus
  ⟨Move.keySets S.K C' U', Move.profile (E := S.E) C' S.X, Move.keyPicker C' U' S.π, S.holder, S.slot,
    fun A => (S.J A).under C U, S.keyed⟩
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

end ExactSeeds.SlotBatch.Joined
