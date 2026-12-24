import SeedEngine.Proof.Game.SwapSide
import SeedEngine.Proof.Game.Front
/-! The public state, the tests on hidden streams in both modes, and what a step must show. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The functionality with the hidden streams `a`. -/
def hidF (F : G.Func) (a : G.Dg → G.Stream) : G.Func := { F with hid := a }
/-- The state with the hidden streams `ω`. -/
def plug (s : Vault G) (ω : Omega G) : Vault G := { s with F := hidF s.F ω.1, side := ω.2 }
/-- Fixed streams that stand in a public state. -/
def blankΩ : Omega G := Classical.arbitrary _
/-- The tape without the value of its mark. -/
def wipe (T : Tape G) : Tape G := { T with marked := T.marked.map fun _ => Classical.arbitrary _ }
/-- The host of the tape, on such tapes. -/
def tape' (X : G.Profile) (c : Low G) (T : Tape G) : PMF (Low.Ans c × Tape G) := (tape X c T).map fun r => (r.1, wipe r.2)

/-- The host on public states, for the hidden streams `ω`. -/
def pubHost (X : G.Profile) (M : G.Program → G.Matching) (mode : Bool) (ω : Omega G) (c : Ext G) (z : Vault G × Tape G) :
    PMF (Ext.Ans c × Vault G × Tape G) :=
  (lawWith (tape' X) (vault₀ X M mode c (plug z.1 ω)) z.2).map fun r => (r.1.1, plug r.1.2 blankΩ, r.2)

/-- The hidden streams give the pins, the logged values on their views and the classes of opened streams. -/
def Left (M : G.Program → G.Matching) (s : Vault G) : Prop := ∀ rid B, s.F.records rid = some B →
  some ((M B.req.prog).rest (s.F.streams B.req.prog rid)) = s.pin rid ∧
  (∀ y l x, s.log rid y = some l → actual B.req.prog (s.world rid B) (B.privs x) l.1 l.2.1 y = l.2.2) ∧
  ∀ a, s.opened rid = some a → ∀ p, B.req.prog.Matched p → ¬ B.req.prog.Loose p →
    (M B.req.prog).piece (pick a (s.F.streams B.req.prog rid)) p = (M B.req.prog).piece (s.F.streams B.req.prog rid) p

/-- The hidden streams give the pins and the asked values on the run of the functionality. -/
def Right (M : G.Program → G.Matching) (s : Vault G) : Prop := ∀ rid B, s.F.records rid = some B →
  some ((M B.req.prog).rest (s.F.streams B.req.prog rid)) = s.pin rid ∧
  ∀ p l x, s.asked rid p → s.log rid (.prog p) = some l →
    B.req.prog.truth (B.hand (s.F.streams B.req.prog rid)) (B.privs x) (B.run (s.F.streams B.req.prog rid) x) p = l.2.2

/-- Late reads agree on both sides. -/
def Late (M : G.Program → G.Matching) (s : Vault G) (rid : G.Dg) (P : G.Program) : Prop :=
  ∀ ω ω', Left M (plug s ω) → Right M (plug s ω') → ∀ j,
    P.late j (Program.held j ((plug s ω).F.streams P rid)) = P.late j (Program.held j ((plug s ω').F.streams P rid))

/-- What holds of a record. -/
structure Kept (X : G.Profile) (M : G.Program → G.Matching) (s : Vault G) (rid : G.Dg) (B : G.Record) : Prop where
  known : s.F.known.isSome
  parse : X.parse B.x = some B.req
  values : ∀ t, B.req.prog.Values (B.hand t)
  pin : (s.pin rid).isSome
  own : ∀ p, (B.own p).isSome → ¬ B.req.prog.Formed p
  spoiled : B.spoiled → ¬ B.req.prog.Sealed ∧ B.Joined
  log : ∀ y l, s.log rid y = some l → B.Joined ∧ s.kside.isSome ∧ Serves B.req.prog y l.1
  asked : ∀ p, s.asked rid p → (s.log rid (.prog p)).isSome ∧ B.req.prog.round p ≤ B.stage + 1
  opened : (s.opened rid).isSome → B.spoiled
  late : B.first.isSome → Late M s rid B.req.prog

/-- What holds of the functionality's own tables. -/
structure Tables (F : G.Func) : Prop where
  salt : ∀ i, (F.salt i).isSome → i ∉ G.corrupt ∧ F.known.isSome
  store : ∀ k l y, F.store k l = some y → y.1 ∈ (G.kind k).W
  made : ∀ g o k u y, F.made g = some o → o k u = some y → y.2 ∈ (G.kind k).W
  went : ∀ i n y, F.went i n = some y → ∃ B, F.records y.2 = some B ∧ B.req.prog = y.1

/-- What holds of a public state. -/
structure Inv (X : G.Profile) (M : G.Program → G.Matching) (s : Vault G) : Prop where
  tables : Tables s.F
  empty : ∀ rid, s.F.records rid = none →
    s.pin rid = none ∧ (∀ y, s.log rid y = none) ∧ (∀ p, ¬ s.asked rid p) ∧ s.opened rid = none
  kept : ∀ rid B, s.F.records rid = some B → Kept X M s rid B

/-- The link for two families of answers from the public state `z`. -/
abbrev Link (X : G.Profile) (M : G.Program → G.Matching) {A : Type} (z : Vault G × Tape G) (ok : Omega G → Prop)
    (p p' : Omega G → PMF (A × Vault G × Tape G)) : Prop :=
  Linked (fun z : Vault G × Tape G => Inv X M z.1) (fun z ω => Left M (plug z.1 ω)) (fun z ω => Right M (plug z.1 ω)) z ok p p'

/-- A call keeps the link. -/
def Step (X : G.Profile) (M : G.Program → G.Matching) (c : Ext G) : Prop :=
  ∀ z : Vault G × Tape G, Inv X M z.1 → (∃ ω, Left M (plug z.1 ω)) → (∃ ω, Right M (plug z.1 ω)) →
    Link X M z (fun ω => Fair M (plug z.1 ω) c) (fun ω => pubHost X M true ω c z) fun ω => pubHost X M false ω c z

/-- How a record may change in a step that shows nothing new. -/
structure Grows (M : G.Program → G.Matching) (s : Vault G) (rid : G.Dg) (B B' : G.Record) : Prop where
  x : B'.x = B.x
  req : B'.req = B.req
  car : B'.car = B.car
  las : B'.las = B.las
  priv : B.Joined → B'.priv = B.priv
  stage : B.stage ≤ B'.stage
  named : ∀ p, B.req.prog.round p ≤ B.stage → B'.named p = B.named p
  own : ∀ p, (B'.own p).isSome → ¬ B.req.prog.Formed p
  spoiled : B.spoiled → B'.spoiled
  spoiled' : B'.spoiled → ¬ B.req.prog.Sealed ∧ B.Joined
  first : B'.first.isSome → Late M s rid B.req.prog

/-- How the functionality may change in such a step. -/
structure Follows (M : G.Program → G.Matching) (s : Vault G) (F : G.Func) : Prop where
  tables : Tables F
  known : s.F.known.isSome → F.known = s.F.known
  empty : ∀ rid, s.F.records rid = none → F.records rid = none
  grows : ∀ rid B, s.F.records rid = some B → ∃ B', F.records rid = some B' ∧ Grows M s rid B B'

/-- An answer of the functionality with its hidden streams struck. -/
def blank {α : Type} (r : α × G.Func) : α × G.Func := (r.1, hidF r.2 blankΩ.1)

end SeedEngine.Proof.Game.Swap
