import MoulinTables.Statement.Engine.Joined

/-! # Frazil on the engine: one deployment for all corrupt sets

The engine's types name the corrupt set `C` and the set `C⁺` of the proof, and so do `Layout` and `Rules`. A *deployment* holds the same public data in
types of the frame alone. It gives rules for each pair of sets, and its premises name no set. The game itself still names `C⁺`, since the adversary
names all streams and points that `C⁺` can read. -/
noncomputable section
namespace MoulinTables.Run
open Common Finset Function Classical SeedEngine SeedEngine.Setting
namespace Frame
variable {p : Profile} (F : Frame p)

/-- The check rings: for bits (`none`), the whole ring for values modulo powers of 2 (`some false`) and the second ring (`some true`). -/
@[reducible] def check : Option Bool → CheckRing p.Party F.R.Slot | none => F.K | some b => F.more b
/-- A reply, at the places of the program, of the levels and of Open, and at bundles. -/
structure Reply where
  prog : F.Values
  (level : (c : Option Bool) → Fin F.top → Fin 14 → (F.check c).Λ) (opened : (c : Option Bool) → F.R.Slot → (F.check c).Λ)
  bundle : (b : F.Bundle) → (F.carrier b).T
/-- The coins of a round: for each ring two vectors of weights and the coin of a level. -/
abbrev Coins := (c : Option Bool) → ((F.A → (F.check c).Λ) × (F.B → (F.check c).Λ)) × (F.check c).Λ
/-- `Layout`, in plain types. Only places have rows with a value. `blocks` and `layout` serve the check of bits (`false`) and the check of values modulo powers
of 2, in the ring that `small` names. -/
structure Plan where
  (panel : F.Spot → Finset p.Party) (rows : List F.Spot) (pair : F.Spot → F.A × Option F.B) (scale : (c : Option Bool) → F.Spot → (F.check c).Λ)
  (blocks : Bool → List ℕ) (layout : Bool → F.R.Slot → ℕ → Option ℕ)
  (bundle : F.Spot → Option F.Bundle) (pack : (x : F.Spot) → (b : F.Bundle) → (F.kind x.sort).Pack (F.carrier b))
  spare : F.A × Option F.B
  small : Bool := false
  coins : ℕ → F.Coins × F.Tail → F.Coins := fun _ => Prod.fst
/-- A plan for each request, and the reading of a string as the reply to a round, from the rounds of the places, the levels of each ring and the bundles. -/
structure Deployment where
  plan : F.Order → F.Plan
  read : (F.Spot → ℕ) → (Option Bool → List ℕ) → (F.Spot → Option F.Bundle) → ℕ → F.Str → Option F.Reply

section Maps
variable {F} (C : Finset p.Party) (C' : Sets p.Party p.f)
/-- The engine's name of a ring. -/
def ringAt : Option Bool → (F.setting C C').Rg | none => .two | some b => .more b
def Reply.at (y : F.Reply) : (F.setting C C').Msg
  | .prog x => y.prog x | .bundle b => y.bundle b
  | .level .two i m => y.level none i m | .level (.more b) i m => y.level (some b) i m
  | .opened .two s => y.opened none s | .opened (.more b) s => y.opened (some b) s
  | _ => 0
/-- Coins in the types of the engine, and back. -/
def Coins.at (z : F.Coins) : (F.setting C C').Coins | .two => z none | .more b => z (some b)
def Coins.of (z : (F.setting C C').Coins) : F.Coins | none => z .two | some b => z (.more b)
/-- The rows of the link, which no batch has, come last. All preparers send each level and Open. -/
def Plan.at (L : F.Plan) : F.Layout C C' where
  panel := L.panel
  wide := p.preparers
  narrow := p.preparers
  lines := L.rows.map (fun x => .place x) ++ {l : (F.setting C C').Line | ∀ x, l ≠ .place x}.toFinset.toList
  pair | .place x => L.pair x | _ => L.spare
  scale | .two, .place x => L.scale none x | .more b, .place x => L.scale (some b) x | _, _ => 0
  blocks | .two => L.blocks false | .more b => if b = L.small then L.blocks true else [] | .odd _ => []
  layout | .two => L.layout false | .more _ => L.layout true | .odd _ => fun _ _ => none
  bundle := L.bundle
  pack := L.pack
  small := L.small
  coins r y := (L.coins r (Coins.of C C' y.1, y.2)).at C C'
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
/-- The ring of a check. -/
def Plan.ring (L : F.Plan) : Bool → Option Bool | false => none | true => some L.small
/-- The place is in use, and falls under the check `c`. -/
def Order.Checks (o : F.Order) (c : Bool) (x : F.Spot) : Prop := o.Has x.item ∧ (x.sort = .bit ↔ c = false)
variable (F) in
/-- The engine's rule on spare parties, for `κ` slots: sizes, keys for sets of `κ + 1`, and an anchor in each set that lacks at most `f` preparers. -/
def Spare : Prop := let κ := Fintype.card F.R.Slot; let M := p.preparers
  2 * p.f + κ ≤ #M ∧ κ ≤ p.f + 1 ∧ (∀ B ∈ F.family, #B = κ + 1) ∧
  ∀ A ⊆ M, #M ≤ #A + p.f → ∃ O ⊆ A, #O = κ ∧ ∀ j ∈ M, j ∉ O → insert j O ∈ F.family
/-- The engine's rules on panels, rows, bundles and coins, for one request. -/
structure Plan.Ok (L : F.Plan) (o : F.Order) : Prop where
  panels : ∀ x, o.Has x.item → L.panel x ⊆ p.preparers ∧ p.f + 1 ≤ #(L.panel x) ∧ (x.products ≠ 0 → 2 * p.f + 1 ≤ #(L.panel x))
  rows : L.rows.Nodup ∧ ∀ x, x ∈ L.rows
  blocks : ∀ c, (L.blocks c).length ≤ F.top ∧ ∀ b ∈ L.blocks c, 1 ≤ b ∧ b ≤ 8
  /-- A check that folds has in each slot a position for each product and for the last mask. -/
  folds : ∀ c s, let n := (L.rows.map fun x => if o.Checks c x ∧ slotOf x.item = s then x.products else 0).sum
    if L.blocks c ≠ [] then ∀ i ≤ n, ∃! m, m < (L.blocks c).prod ∧ L.layout c s m = some i else n = 0 ∨ 3 * p.f + 1 ≤ #p.preparers
  /-- The factors of the rows that share a pair of weights are independent over a subring. -/
  groups : ∀ c a, ∃ A : Subring (F.check (L.ring c)).Λ, LinearIndependent A fun x : {x // o.Checks c x ∧ L.pair x = a} => L.scale (L.ring c) x
  /-- A bundle joins places of one round. -/
  bundles : ∀ x b, L.bundle x = some b → F.Spare ∧ o.Has x.item ∧ ∀ y, L.bundle y = some b → y.round = x.round
  /-- Uniform answers of the hash give uniform coins. -/
  fair : ∀ r, (unif (F.Coins × F.Tail)).map (L.coins r) = unif F.Coins
  /-- The second ring is large enough for the places of a batch that takes it. -/
  sizes : L.small → ∀ (x : F.Spot) n, o.Has x.item → x.sort = .ring n → n ≤ F.small.size
/-- The premises of the joined claims. They name no corrupt set. -/
structure Deployment.Ok (D : F.Deployment) (k : ℕ) (ε : ℝ) : Prop where
  (profile : p.Ok) (rings : F.R.Ok ε) (frame : F.Ok) (one : 1 ≤ p.f)
  plans : ∀ o : F.Order, o.Fits → (D.plan o).Ok o
  fields : 1 ≤ k ∧ k ≤ Fintype.card F.R.K ∧ k ≤ residues F.words.check.Λ ∧ k ≤ residues F.small.check.Λ
end Frame

/-- **A deployment in bounds serves each pair of sets,** and each set of at most `f` holders lies in a set of `f`. -/
def Deploys : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (k : ℕ) (ε : ℝ), D.Ok k ε →
  (∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → Joined (D.rules C C') k ε) ∧
  ∀ C : Finset p.Party, #C ≤ p.f → ∃ C' : Sets p.Party p.f, C ⊆ C'.1
/-- **The joined bound for a deployment.** Each corrupt set of at most `f` holders lies in a set `C⁺` of `f`, and under each such set the bound of
`JoinedOnEngine` holds for the rules of the deployment. -/
def DeployedBound : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (k : ℕ) (ε : ℝ) (d : Chains) (N : ℕ), D.Ok k ε → ChainsFit d →
  p.dev = devs 17 d → N ≤ 2 ^ 65 → ∀ C : Finset p.Party, #C ≤ p.f → (∃ C' : Sets p.Party p.f, C ⊆ C'.1) ∧ ∀ C' : Sets p.Party p.f, C ⊆ C'.1 →
    ∀ (P : KeyShown → F.MailPlayer C C' (Bytes × Sig)) (h h' h'' m b : ℕ) (a : ℝ), (∀ w, Frame.MailCalls (P w) h h' h'' m b) →
    let X := D.rules C C'; let m' := m + 6 * F.most * b
    let A := Wire.moving (roundings 17) (feigning fun w => Frame.translate X (Frame.through X (P w)))
    Frame.onMessagesShown (drawn 17 d) N X P ≤ F.error k h'' m + factors p.N * (2 * (h' + m') * ε + floor N (h + 544 * m') (33 * m') +
      2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (h + 544 * m') (33 * m')) (MoulinCores.bits a))

end MoulinTables.Run
