import OutsideTables.Statement.Engine.Joined

/-! # Frazil for outside signers, on the engine: one deployment for all corrupt sets

The engine's types name the set `C` of corrupt helpers and the set `C⁺` of the proof, and so do `Layout` and `Rules`. A *deployment* holds the same public data in
types of the frame alone. It gives rules for each pair of sets, and its premises name no set. The game itself still names `C⁺`, since the adversary
names all streams and points that `C⁺` can read. -/
noncomputable section
namespace OutsideTables.Run
open Common Finset Function Classical SeedEngine SeedEngine.Setting Wire
open MoulinCores (bits)
open MoulinTables (ChainsFit KeyShown feigning drawn devs roundings factors floor)
namespace Frame
variable {p : Profile} (F : Frame p)

/-- The check rings: for bits (`false`), and for values modulo powers of 2. -/
@[reducible] def check : Bool → CheckRing p.Helper (Slot F.R) | false => F.K | true => F.words.check
/-- A reply, at the places of the program, of the levels and of Open, and at bundles. -/
structure Reply where
  prog : F.Values
  (level : (c : Bool) → Fin F.top → Fin 14 → (F.check c).Λ) (opened : (c : Bool) → Slot F.R → (F.check c).Λ)
  bundle : (b : F.Bundle) → (F.carrier b).T
/-- `Layout`, in plain types. Only places have rows with a value. -/
structure Plan where
  (panel : F.Spot → Finset p.Helper) (rows : List F.Spot) (pair : F.Spot → F.A × Option F.B) (scale : (c : Bool) → F.Spot → (F.check c).Λ)
  (blocks : Bool → List ℕ) (layout : Bool → Slot F.R → ℕ → Option ℕ)
  (bundle : F.Spot → Option F.Bundle) (pack : (x : F.Spot) → (b : F.Bundle) → (F.kind x.sort).Pack (F.carrier b))
  spare : F.A × Option F.B
/-- A plan for each request, and the reading of a string as the reply to a round, from the rounds of the places, the levels and the bundles. -/
structure Deployment where
  plan : F.Order → F.Plan
  read : (F.Spot → ℕ) → (Bool → List ℕ) → (F.Spot → Option F.Bundle) → ℕ → F.Str → Option F.Reply

section Maps
variable {F} (C : Finset p.Helper) (C' : Sets p.Helper p.h)
/-- The engine's name of a ring. -/
def ringAt : Bool → (F.setting C C').Rg | false => .two | true => .more ()
def Reply.at (y : F.Reply) : (F.setting C C').Msg
  | .prog x => y.prog x | .bundle b => y.bundle b
  | .level .two i m => y.level false i m | .level (.more _) i m => y.level true i m
  | .opened .two s => y.opened false s | .opened (.more _) s => y.opened true s
  | _ => 0
/-- The rows of the link, which no batch has, come last. All helpers send each level and Open. -/
def Plan.at (L : F.Plan) : F.Layout C C' where
  panel := L.panel
  wide := univ
  narrow := univ
  lines := L.rows.map (fun x => .place x) ++ {l : (F.setting C C').Line | ∀ x, l ≠ .place x}.toFinset.toList
  pair | .place x => L.pair x | _ => L.spare
  scale | .two, .place x => L.scale false x | .more _, .place x => L.scale true x | _, _ => 0
  blocks | .two => L.blocks false | .more _ => L.blocks true | .odd _ => []
  layout | .two => L.layout false | .more _ => L.layout true | .odd _ => fun _ _ => none
  bundle := L.bundle
  pack := L.pack
def Deployment.rules (D : F.Deployment) : F.Rules C C' where
  layout o := (D.plan o).at C C'
  read P r s := (D.read P.round (fun c => P.blocks (ringAt C C' c)) P.bundle r s).map (Reply.at C C')
end Maps

variable {F}
/-- The number of products in the form of a place. -/
def Spot.products : F.Spot → ℕ
  | square _ => 1 | wide _ _ x => (F.wide.gates.form x).prods.length | narrow _ _ x => (F.narrow.gates.form x).prods.length
  | toss _ x => (F.kit.toss.form x).prods.length | cells _ x => (F.kit.cells.form x).prods.length
  | lifted (.wide _ _ b) => (F.wide.out b).prods.length | lifted (.narrow _ _ b) => (F.narrow.out b).prods.length
  | lifted (.low _ b) => (F.kit.low b).prods.length | cover .. => 2816 | difference _ => 0
/-- The place is in use, and the ring `c` checks it. -/
def Order.Checks (o : F.Order) (c : Bool) (x : F.Spot) : Prop := o.Has x.item ∧ (x.sort = .bit ↔ c = false)
variable (F) in
/-- The engine's rule on spare parties, for `κ` slots: sizes, keys for sets of `κ + 1`, and an anchor in each set that lacks at most `h` helpers. -/
def Spare : Prop := let κ := F.R.κ
  2 * p.h + κ ≤ p.M ∧ κ ≤ p.h + 1 ∧ (∀ B ∈ F.family, #B = κ + 1) ∧
  ∀ A : Finset p.Helper, p.M ≤ #A + p.h → ∃ O ⊆ A, #O = κ ∧ ∀ j ∉ O, insert j O ∈ F.family
/-- The engine's rules on panels, rows and bundles, for one request. -/
structure Plan.Ok (L : F.Plan) (o : F.Order) : Prop where
  panels : ∀ x, o.Has x.item → p.h + 1 ≤ #(L.panel x) ∧ (x.products ≠ 0 → 2 * p.h + 1 ≤ #(L.panel x))
  rows : L.rows.Nodup ∧ ∀ x, x ∈ L.rows
  blocks : ∀ c, (L.blocks c).length ≤ F.top ∧ ∀ b ∈ L.blocks c, 1 ≤ b ∧ b ≤ 8
  /-- A ring that folds has in each slot a position for each product and for the last mask. -/
  folds : ∀ c s, let n := (L.rows.map fun x => if o.Checks c x ∧ slotAt x.item = s then x.products else 0).sum
    if L.blocks c ≠ [] then ∀ i ≤ n, ∃! m, m < (L.blocks c).prod ∧ L.layout c s m = some i else n = 0 ∨ 3 * p.h + 1 ≤ p.M
  /-- The factors of the rows that share a pair of weights are independent over a subring. -/
  groups : ∀ c a, ∃ A : Subring (F.check c).Λ, LinearIndependent A fun x : {x // o.Checks c x ∧ L.pair x = a} => L.scale c x
  /-- A bundle joins places of one round. -/
  bundles : ∀ x b, L.bundle x = some b → F.Spare ∧ o.Has x.item ∧ ∀ y, L.bundle y = some b → y.round = x.round
/-- The premises of the joined claims. They name no corrupt set. -/
structure Deployment.Ok (D : F.Deployment) (k : ℕ) (ε ε' : ℝ) : Prop where
  (profile : p.Ok) (rings : F.R.Ok ε ε') (frame : F.Ok) (one : 1 ≤ p.h)
  plans : ∀ o : F.Order, o.toOrder.Fits → (D.plan o).Ok o
  fields : 1 ≤ k ∧ k ≤ Fintype.card F.R.K ∧ k ≤ residues F.words.check.Λ
end Frame

/-- **A deployment in bounds serves all corrupt sets,** and each set of at most `h` helpers lies in a set of `h`. -/
def Deploys : Prop := ∀ (p : Profile) (F : Frame p) (X : F.Deployment) (k : ℕ) (ε ε' : ℝ), X.Ok k ε ε' →
  (∀ (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder), C ⊆ C'.1 → #Cs < p.T → Joined Cs (X.rules C C') k ε ε') ∧
  ∀ C : Finset p.Helper, #C ≤ p.h → ∃ C' : Sets p.Helper p.h, C ⊆ C'.1
/-- **The premises can hold,** at the fields of proofs/outside-tables.md for `ℓ = 256`, for each size of its Table 2, each size of batches and each way to read
replies. No premise asks that a
batch can pass, and the claims also hold for a reading that refuses all replies. -/
def SomeFrame : Prop := ∀ M h κ N T most : ℕ, 1 ≤ h → 1 ≤ κ → 2 * h + κ ≤ M → M ≤ 25 → ∃ (p : Profile) (F : Frame p),
  p.M = M ∧ p.h = h ∧ p.N = N ∧ p.T = T ∧ F.R.κ = κ ∧ p.most = most ∧ p.rank = Moulin.ranked ∧ Fintype.card F.Dg = 2 ^ 512 ∧ Fintype.card F.Mac = 2 ^ 256 ∧
  ∀ read, ∃ plan, Frame.Deployment.Ok (F := F) ⟨plan, read⟩ (2 ^ 256) (bits 256) (1 / MoulinTables.prime ^ 4)
/-- **The joined bound for a deployment.** Each set of at most `h` corrupt helpers lies in a set `C⁺` of `h`. Under each such set, and beside fewer than `T` corrupt holders,
the bound of `JoinedOnEngine` holds for the rules of the deployment. -/
def DeployedBound : Prop := ∀ (p : Profile) (F : Frame p) (Y : F.Deployment) (k : ℕ) (ε ε' : ℝ) (d : MoulinTables.Chains) (cap : ℕ), Y.Ok k ε ε' → ChainsFit d →
  p.dev = devs 17 d → cap ≤ 2 ^ 65 → ∀ (C : Finset p.Helper) (Cs : Finset p.Holder), #C ≤ p.h → #Cs < p.T →
    (∃ C' : Sets p.Helper p.h, C ⊆ C'.1) ∧ ∀ C' : Sets p.Helper p.h, C ⊆ C'.1 →
    ∀ (P : KeyShown → F.MailPlayer C C' (Bytes × Sig)) (h g h' m u b : ℕ) (a : ℝ), (∀ w, Frame.MailCalls (P w) h g h' m u b) →
    let X := Y.rules C C'; let m₁ := m + (4 * p.most + 1) * b; let h₂ := h + 34 * m₁; let m₂ := 3 * m₁ + p.most * u
    let A := Wire.moving (roundings 17) (feigning fun w => Frame.translate X (Frame.through X (P w)))
    Frame.onMessagesShown (drawn 17 d) Cs cap X P ≤ F.error k (h' + b) m + (h' + b : ℕ) ^ 2 / Fintype.card F.Dg +
      factors p.M * (layer p cap g u ε ε' + m₂ * bits 256 + floor cap h₂ m₂ +
        2 ^ (0.19 + a / 256) * max (endTerm C Cs cap (Wire.translate C C'.1 Cs cap A) h₂ m₂) (bits a))

end OutsideTables.Run
