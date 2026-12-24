import ExactSeeds.Joined.Statement.AtDesign
/-! # The signer on the engine: one deployment for all corrupt sets

The types of the engine name the corrupt set `C`, and a set-up names `C` and the set `C⁺` of the proof. So one set-up fits one corrupt set.
A *deployment* is one engine of runs and one family of set-ups, written for no corrupt holder. This file moves its programs, rules and
orders, field by field, to each pair of sets. The claims say that the moved set-ups fit, that they read the same requests, and that
one deployment has the bounds of `Unforgeable` and `AtDesign` for each corrupt set of at most `f` holders. The set `C⁺` in a deployment is a placeholder
that nothing reads after the move. The game still names `C⁺`, since the adversary names all streams and points that `C⁺` can read. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity
open Shares (Engine)
open SeedEngine (Setting Sets)
open Prep (Design)
open scoped BigOperators

namespace Move
/-! ## The engine under another corrupt set -/

@[reducible] def setting (E : Setting) (C : Finset E.H) : Setting := { E with corrupt := C }
variable {E : Setting} (C : Finset E.H) {k : SeedEngine.Kind E.H E.σ}
def wire (w : E.Wire k) : (setting E C).Wire k := ⟨w.slot, w.piece, w.carried, w.lasting, w.const, w.piece_mem, w.const_mem⟩
def form (φ : E.Form k) : (setting E C).Form k := ⟨φ.prods.map fun t => (wire C t.1, wire C t.2), φ.lin.map (wire C)⟩
def role : E.Role k → (setting E C).Role k
  | .idle => .idle
  | .input j value => .input j fun o => value ⟨o.t, o.vals, o.priv⟩
  | .note j value => .note j fun o => value ⟨o.t, o.vals, o.priv⟩
  | .kept S φ => .kept S (form C φ)
  | .opened S φ how => .opened S (form C φ) how
  | .loose S φ w => .loose S (form C φ) w
  | .sum S term ws cut fixed => .sum S (fun j o => term j ⟨o.t, o.vals, o.priv⟩) (ws.map (wire C)) cut fixed
def address (a : E.Address) : (setting E C).Address := ⟨a.rid, a.tag, a.slot, a.knows⟩
def leaf : E.Leaf → (setting E C).Leaf | .num l i => .num l i | .nu t i => .nu t i | .quot t i => .quot t i
def line : E.Line → (setting E C).Line
  | .place p => .place p | .claim c => .claim c | .coin b => .coin b | .layer j i => .layer j i | .leaves j => .leaves j
/-- An element of a check ring, a way into it, and a joined product over it. -/
def element : (c : E.Rg) → (E.ring c).Λ → ((setting E C).ring c).Λ | .two, y | .odd _, y | .more _, y => y
def into : (c : E.Rg) → k.Into (E.ring c) → k.Into ((setting E C).ring c) | .two, y | .odd _, y | .more _, y => y
def joined : (c : E.Rg) → SeedEngine.JoinedProduct (E.ring c).Λ → SeedEngine.JoinedProduct ((setting E C).ring c).Λ
  | .two, y | .odd _, y | .more _, y => y
def coins (y : E.Coins) : (setting E C).Coins | .two => y .two | .odd m => y (.odd m) | .more r => y (.more r)
def msg (m : E.Msg) : (setting E C).Msg
  | .prog p => m (.prog p) | .nbit j t i => m (.nbit j t i) | .coin b => m (.coin b) | .note j t => m (.note j t)
  | .kbit j t i => m (.kbit j t i) | .part j i => m (.part j i) | .bundle b => m (.bundle b)
  | .level c i n => element C c (m (.level c i n)) | .opened c s => element C c (m (.opened c s))
def program (P : E.Program) : (setting E C).Program where
  role p := role C (P.role p)
  claim c := (P.claim c).map fun y => (y.1, form C y.2)
  reads s c := (P.reads s c).map (address C)
  out s x := (P.out s x).map fun u => ⟨wire C u.wire, u.tag, u.knows⟩
  bit j l i := wire C (P.bit j l i)
  side ι := wire C (P.side ι)
  leafAt j x := (P.leafAt j x).map (leaf C)
  lines := P.lines.map (line C)
  pair l := P.pair (line (E := setting E C) E.corrupt l)
  scale c l := element C c (P.scale c (line (E := setting E C) E.corrupt l))
  into s c := (P.into s c).map (into C c)
  preparers := P.preparers
  targets := P.targets
  round := P.round
  mask := P.mask
  maskSlot := P.maskSlot
  depth := P.depth
  test := P.test
  allowed := P.allowed
  needs := P.needs
  early := P.early
  late := P.late
  dealers := P.dealers
  numbers := P.numbers
  weight := P.weight
  factor := P.factor
  tied := P.tied
  layers := P.layers
  order := P.order
  wide := P.wide
  narrow := P.narrow
  blocks := P.blocks
  layout := P.layout
  bundle := P.bundle
  pack := P.pack
  tail := P.tail
  rings := P.rings
  coins r y := coins C (P.coins r (coins (E := setting E C) E.corrupt y.1, y.2))
  expand := P.expand
  under := P.under
  joins c s := (P.joins c s).map (List.map (joined C c))
/-- The public rules. A reply is read for the program as the deployment holds it. -/
def profile (X : E.Profile) : (setting E C).Profile where
  parse x := (X.parse x).map fun z => ⟨program C z.prog, z.salt, z.source⟩
  read P r e := (X.read (program (E := setting E C) E.corrupt P) r e).map (msg C)
  used := X.used
  rowed := X.rowed
  width := X.width

/-! ## Designs and set-ups under another pair of sets -/

@[reducible] def forSets {N : ℕ} (D : Design N) (C : Finset D.base.H) (U : D.base.Sets) : Design N :=
  { D with base := setting D.base C, chosen := ⟨U⟩ }
variable {N : ℕ} {D : Design N} (C : Finset D.base.H) (U : D.base.Sets)
def order (y : D.Order) : (forSets D C U).Order :=
  ⟨y.r, y.dealer, y.leader, y.further, y.source, program (E := D.setting) C y.frame⟩
/-- The order of a program is the moved order. The test is the one that each picker meets, and by `Deploys` it refuses no program of an input that parses. -/
def picker (π : D.Picker) : (forSets D C U).Picker where
  get P := ((π.get (program (E := (forSets D C U).setting) D.base.corrupt P)).map (order C U)).filter
    fun y => y.Ok ∧ Design.program y = P
  ok _ _ e := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
end Move

variable {Γ : Profile}
/-- The engine of runs with the set `U` of the proof. -/
@[reducible] def toward (G : Engine Γ) (U : Sets G.H Γ.f) : Engine Γ := { G with plus := U }
/-- The set-up for the corrupt set `C` and the set `U` of the proof. -/
def Setup.under {G : Engine Γ} (J : Setup Γ G) (C : Finset G.H) (U : Sets G.H Γ.f) : Setup Γ (toward G U) :=
  let C' := C.map J.holder.toEmbedding
  let U' : J.D.base.Sets := if h : #(U.1.map J.holder.toEmbedding) = J.D.base.f then ⟨_, h⟩ else J.D.base.plus
  ⟨Move.forSets J.D C' U', Move.profile (E := J.E) C' J.X, Move.picker C' U' J.π, J.online, J.holder, J.bits, J.digest⟩

variable (Γ) in
/-- One engine of runs, and one set-up for each matrix. -/
structure Deployment where (G : Engine Γ) (J : Mat → Setup Γ G)
namespace Deployment
variable (P : Deployment Γ)
/-- The premises, for no corrupt holder. -/
def Ok (k : ℕ) : Prop := P.G.Fits ∅ k ∧ ∀ A, (P.J A).Fits A ∅ k
def under (C : Finset P.G.H) (U : Sets P.G.H Γ.f) (A : Mat) : Setup Γ (toward P.G U) := (P.J A).under C U
end Deployment

/-- **A deployment serves each pair of sets.** The moved set-ups fit, have the same terms and sizes, and read each input as the same
request. Each set of at most `f` holders lies in a set of `f`. -/
def Deploys : Prop := ∀ (Γ : Profile) (P : Deployment Γ) (k : ℕ), P.Ok k →
  (∀ (C : Finset P.G.H) (U : Sets P.G.H Γ.f), C ⊆ U.1 → (toward P.G U).Fits C k ∧ (∀ A, (P.under C U A).Fits A C k ∧
    (∀ n, (P.under C U A).term n k = (P.J A).term n k) ∧
    ∀ x b number, (P.under C U A).request x b number = (P.J A).request x b number) ∧
    ∀ l n, Sized P.J l n → Sized (P.under C U) l n) ∧
  ∀ C : Finset P.G.H, #C ≤ Γ.f → ∃ U : Sets P.G.H Γ.f, C ⊆ U.1
/-- **Unforgeability for one deployment.** The bound of `Unforgeable` holds for each corrupt set within a set of `f` holders, with terms
that read the deployment alone. -/
def Deployed : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (P : Deployment Γ) (Q L k : ℕ) (n : Counts) (ε : ℝ),
    P.Ok k → (∀ A, (P.J A).term n k ≤ ε) → Γ.σ.delta < 1 → ∀ (C : Finset P.G.H) (U : Sets P.G.H Γ.f), C ⊆ U.1 →
  ∃ h : ∀ A, (P.under C U A).D.Sound, ∀ B : Forger (P.under C U), (∀ pk, Setup.Keeps (B pk) n) →
  let W : World := .plain H expandA
  let S := Γ.setting
  let B' := Online.toStock W S L (toOnline (P.under C U) h W C Q B)
  W.Pr (game (P.under C U) H expandA C Q false B) ≤ ε + P.G.bound n.runs k + S.theta ^ Q *
    (W.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * S.term (expandA rho))) + Q / 2 ^ 299) ∧
  W.Pr (game (P.under C U) H expandA C Q true B) ≤ ε + P.G.bound n.runs k + S.theta ^ Q *
    (W.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm S L (expandA rho))) + Q / 2 ^ 299) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
open Fips204 in
open Fips204.Fixed (plain toReal advantage runsOut) in
/-- **One deployment at the design.** The figure of `AtDesign` holds for each corrupt set within a set of `f` holders. -/
def DeployedAtDesign : Prop := ∀ (X : Xof) (Γ : Profile) (P : Deployment Γ) (strong : Bool) (Q l : ℕ) (n : Counts) (pre : Bytes)
    (solver : LowBits.Solver), P.Ok (q ^ 11) → Sized P.J l n → (Q : ℝ) ≤ 5.14 * 2 ^ 64 →
    ∀ (C : Finset P.G.H) (U : Sets P.G.H Γ.f), C ⊆ U.1 →
  ∃ h : ∀ A, (P.under C U A).D.Sound, ∀ B : Forger (P.under C U), (∀ pk, Setup.Keeps (B pk) n) →
  let W := plain X .least
  let S := Γ.setting
  let B' := toOnline (P.under C U) h W C Q B
  let F : Fixed.Forger := toReal X .least (LowBits.reduce W pre solver (2 ^ 38) (Online.toStock W S 813 B'))
  let hard : ℝ := Fixed.chance X .least strong false F - advantage X .least strong false F (Q + 2 ^ 38) + runsOut X .least strong false F
  let premises : ℝ := matrixFails X.G .least + LowBits.atypical W pre Stock.key (813 + 1) +
    𝔼 rho, min 1 (Q * (if strong then Further.strongTerm S 813 else S.term) (matrixOf X.G .least rho))
  W.Pr (game (P.under C U) X.out (matrixOf X.G .least) C Q strong B) ≤ 1 / 2 ^ 120 + 1.07 * (hard + premises + 1 / 2 ^ 123) ∧
  ∀ pk, (F pk).Calls (·.isRight) (Q + 2 ^ 38)
end ExactSeeds.Joined
