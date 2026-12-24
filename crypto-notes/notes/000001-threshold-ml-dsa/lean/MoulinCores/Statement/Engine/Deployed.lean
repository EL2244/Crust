import MoulinCores.Statement.Engine.Joined

/-! # Serac on the engine: one deployment for all corrupt sets

The engine's types name the corrupt set `C` and the set `C⁺` of the proof, and so do `Layout` and `Rules`. A *deployment* holds the same public data
in types of the frame alone. It gives rules for each pair of sets, and its premises name no set. So the joined bound holds for one deployment
and each corrupt set. The game itself still names `C⁺`, since the adversary names all streams and points that `C⁺` can read. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Circuits
namespace Frame
variable {p : Profile} (F : Frame p)

/-! ## Plain types -/
/-- The check rings: for bits, for residues, and for values modulo `2^17` (`false`) and `2^41`. -/
abbrev Ring := Ring3 Unit Bool
@[reducible] def check : Ring → CheckRing p.Party F.Position
  | .two => F.K | .odd _ => F.F | .more b => if b then F.long.check else F.short.check
/-- The ring that checks a kind. -/
def Sort'.ring : Sort' → Option Ring | .bit => some .two | .short _ => some (.more false) | .long _ => some (.more true) | _ => none
/-- A leaf of the tree of a dealer: a bit of `B`, of some `N_t` or of some `k_t`. -/
inductive Leaf | num (c : F.Column) (i : Fin 23) | nu (t : Fin F.sums) (i : Fin 23) | quot (t : Fin F.sums) (i : Fin 43)
/-- A row of the check. -/
inductive Row
  | place (x : F.Spot) | claim (c : F.Column × Fin 3) | coin (second : Bool) | layer (j : p.Party) (i : Fin (parts F.deep)) | leaves (j : p.Party)
/-- A reply, at the places of the program, of the link, of the levels and of Open, and at bundles. -/
structure Reply where
  prog : F.Values
  (nbit : p.Party → Fin F.sums → Fin 23 → Bit) (coin : Bool → F.K.Λ) (note : p.Party → Fin F.sums → Fq)
  (kbit : p.Party → Fin F.sums → Fin 43 → Bit) (part : p.Party → Fin (parts F.deep) → F.K.Λ × F.K.Λ)
  (level : (c : Ring) → Fin F.top → Fin 14 → (F.check c).Λ) (opened : (c : Ring) → F.Position → (F.check c).Λ)
  bundle : (b : F.Bundle) → (F.carrier b).T
/-- The coins of a round, and the expansion of an opened coin. -/
abbrev Coins := (c : Ring) → ((F.A → (F.check c).Λ) × (F.B → (F.check c).Λ)) × (F.check c).Λ
@[inherit_doc Coins] abbrev Expansion := ((_ : Unit) × Fin F.sums → F.Column → Fq) × ((_ : Unit) × Fin F.sums → ZMod F.star)
/-- `Layout`, in plain types. -/
structure Plan where
  (panel : F.Spot → Finset p.Party) (wide narrow : Finset p.Party) (layers : p.Party → ℕ) (leafAt : p.Party → List Bool → Option F.Leaf)
  (rows : List F.Row) (pair : F.Row → F.A × Option F.B) (scale : (c : Ring) → F.Row → (F.check c).Λ)
  (blocks : Ring → List ℕ) (layout : Ring → F.Position → ℕ → Option ℕ)
  (bundle : F.Spot → Option F.Bundle) (pack : (x : F.Spot) → (b : F.Bundle) → (F.kind x.sort).Pack (F.carrier b))
  order : p.Party → ℕ → ℕ := fun _ k => k
  rings : Option (Finset Ring) := none
  coins : ℕ → F.Coins × F.Tail → F.Coins := fun _ => Prod.fst
  expand : Bool → F.Expansion × F.Tail → F.Expansion := fun _ => Prod.fst
  beside : Bool := false
/-- What fixes the form of a reply: the rounds of the places, the dealers with their trees, the levels and the bundles. -/
structure Outline where
  (round : F.Spot → ℕ) (depth : ℕ) (dealers : Finset p.Party) (layers : p.Party → ℕ) (blocks : Ring → List ℕ)
  bundle : F.Spot → Option F.Bundle
/-- A plan for each request, and the reading of a string as the reply to a round. -/
structure Deployment where
  plan : F.Order → F.Plan
  read : F.Outline → ℕ → F.Str → Option F.Reply

/-! ## Rules for a pair of sets -/
section Maps
variable {F} (C : Finset p.Party) (C' : Sets p.Party p.f)
def Leaf.at : F.Leaf → (F.setting C C').Leaf | .num c i => .num c i | .nu t i => .nu ⟨(), t⟩ i | .quot t i => .quot ⟨(), t⟩ i
def Row.at : F.Row → (F.setting C C').Line
  | .place x => .place x | .claim c => .claim c | .coin b => .coin b | .layer j i => .layer j i | .leaves j => .leaves j
variable {C C'} in
def Row.of : (F.setting C C').Line → F.Row
  | .place x => .place x | .claim c => .claim c | .coin b => .coin b | .layer j i => .layer j i | .leaves j => .leaves j
variable {C C'} in
/-- An element of a check ring, under the engine's name of this ring. -/
def element : (c : Ring) → (F.check c).Λ → ((F.setting C C').ring c).Λ | .two, y | .odd _, y | .more _, y => y
def Reply.at (y : F.Reply) : (F.setting C C').Msg
  | .prog x => y.prog x | .nbit j t i => y.nbit j t.2 i | .coin b => y.coin b | .note j t => y.note j t.2 | .kbit j t i => y.kbit j t.2 i
  | .part j i => y.part j i | .level c i m => element c (y.level c i m) | .opened c s => element c (y.opened c s) | .bundle b => y.bundle b
/-- Coins, under the engine's names of the rings. -/
def Coins.at : F.Coins ≃ (F.setting C C').Coins := Equiv.piCongrRight fun | .two | .odd _ | .more _ => .refl _
def Plan.at (L : F.Plan) : F.Layout C C' where
  panel := L.panel
  wide := L.wide
  narrow := L.narrow
  layers := L.layers
  leafAt j x := (L.leafAt j x).map (Leaf.at C C')
  lines := L.rows.map (Row.at C C')
  pair l := L.pair (.of l)
  scale c l := element c (L.scale c (.of l))
  blocks := L.blocks
  layout := L.layout
  bundle := L.bundle
  pack := L.pack
  order := L.order
  rings := L.rings
  coins r a := Coins.at C C' (L.coins r ((Coins.at C C').symm a.1, a.2))
  expand := L.expand
  beside := L.beside
def Deployment.rules (D : F.Deployment) : F.Rules C C' where
  layout o := (D.plan o).at C C'
  read P r s := (D.read ⟨P.round, P.depth, P.dealers, P.layers, P.blocks, P.bundle⟩ r s).map (Reply.at C C')
end Maps

/-! ## The premises -/
variable {F}
namespace Order
variable (o : F.Order)
/-- The number of products in the form of a kept or open place that is in use. -/
def products : F.Spot → Option ℕ
  | .make a g x => if o.New a (F.home g) then some (F.core.make.form x).prods.length else none
  | .carry a _ x => if o.Has .attempts a then some (F.core.carry.form x).prods.length else none
  | .gate a _ x => if o.Has .nonces a then some (F.nonce.gates.form x).prods.length else none
  | .square a .. | .sign a _ => if o.Has .nonces a then some 1 else none
  | .lifted a _ b => if o.Has .nonces a then some (F.nonce.out b).prods.length else none
  | .cover a _ => if o.Has .nonces a then some 1280 else none
  | .toss a x => if o.Has .kits a then some (F.kit.toss.form x).prods.length else none
  | .root a _ => if o.Has .kits a then some 1 else none
  | .difference a => if o.Has .kits a then some 0 else none
  | .add a x => if o.Has .kits a then some (F.kit.add.form x).prods.length else none
  | _ => none
def dealers : Finset p.Party := image o.dealer {c | o.New c.1 (F.home c.2.1)}
/-- The leaf belongs to the tree of `j`. -/
def Owns (j : p.Party) : F.Leaf → Prop | .num c _ => o.New c.1 (F.home c.2.1) ∧ o.dealer c = j | _ => True
/-- The number of products in a row, if the ring checks it. A layer of a tree has one row, at its last part. -/
def row (L : F.Plan) (c : Ring) : F.Row → Option ℕ
  | .place x => if x.sort.ring = some c then o.products x else none
  | .claim n => if c = .two ∧ o.New n.1.1 (F.home n.1.2.1) then some (F.core.upper n.2).prods.length else none
  | .coin _ => if c = .two ∧ o.dealers.Nonempty then some 0 else none
  | .layer j i => if c = .two ∧ j ∈ o.dealers ∧ ∃ k < L.layers j, i.val + 1 = parts (k + 1) then some 1 else none
  | .leaves j => if c = .two ∧ j ∈ o.dealers then some 0 else none
/-- The slot of the products of a row. -/
def rowSlot : F.Row → F.Position | .place x => o.slot x | .claim n => F.groupSlot n.1.1 n.1.2.1 | _ => default
/-- The engine's rule on spare parties, for `κ` slots: sizes, keys for sets of `κ + 1`, and an anchor in each set that lacks at most `f` preparers. -/
def Spare : Prop := let κ := Fintype.card F.Position; let M := F.preparers o.crew
  2 * p.f + κ ≤ #M ∧ κ ≤ p.f + 1 ∧ (∀ B ∈ F.family, #B = κ + 1) ∧
  ∀ A ⊆ M, #M ≤ #A + p.f → ∃ O ⊆ A, #O = κ ∧ ∀ j ∈ M, j ∉ O → insert j O ∈ F.family
end Order
/-- Rows of places and claims take values in the integers of their ring. Rows of the link take any values. -/
def Row.Whole : F.Row → Prop | .place _ | .claim _ => False | _ => True
/-- The engine's rules on panels, trees, rows and bundles, for one request. -/
structure Plan.Ok (L : F.Plan) (o : F.Order) : Prop where
  panels : ∀ x n, o.products x = some n → L.panel x ⊆ F.preparers o.crew ∧ p.f + 1 ≤ #(L.panel x) ∧ (n ≠ 0 → 2 * p.f + 1 ≤ #(L.panel x))
  wide : L.wide ⊆ F.preparers o.crew ∧ 2 * p.f + 1 ≤ #L.wide
  narrow : L.narrow ⊆ F.preparers o.crew ∧ p.f + 1 ≤ #L.narrow
  trees : ∀ j ∈ o.dealers, L.layers j ≤ F.deep ∧ (∀ x l, L.leafAt j x = some l → o.Owns j l) ∧
    ∀ l, o.Owns j l → ∃! x, x.length = L.layers j ∧ L.leafAt j x = some l
  rows : L.rows.Nodup ∧ ∀ l, l ∈ L.rows
  blocks : (∀ c, (L.blocks c).length ≤ F.top ∧ ∀ b ∈ L.blocks c, 1 ≤ b ∧ b ≤ 8) ∧ L.blocks (.odd ()) = []
  /-- A ring that folds has in each slot a position for each product and for the last mask. -/
  folds : ∀ c s, let n := (L.rows.map fun l => if o.rowSlot l = s then (o.row L c l).getD 0 else 0).sum
    if L.blocks c ≠ [] then ∀ i ≤ n, ∃! m, m < (L.blocks c).prod ∧ L.layout c s m = some i else n = 0 ∨ 3 * p.f + 1 ≤ #(F.preparers o.crew)
  /-- The factors of the rows that share a pair of weights are independent over a subring that holds their values. -/
  groups : ∀ c a, ∃ A : Subring (F.check c).Λ, (∀ l, (o.row L c l).isSome → L.pair l = a → l.Whole → A = ⊤) ∧
    LinearIndependent A fun l : {l // (o.row L c l).isSome ∧ L.pair l = a} => L.scale c l
  /-- A bundle joins kept and open places of one round. -/
  bundles : ∀ x b, L.bundle x = some b → o.Spare ∧ (o.products x).isSome ∧ ∀ y, L.bundle y = some b → o.round y = o.round x
  /-- The panels of tags. -/
  tags : ∀ a v, o.Tags a v → ∀ x, x = .tagLow a v ∨ x = .tagTop a v → L.panel x ⊆ F.preparers o.crew ∧ 2 * p.f + 1 ≤ #(L.panel x)
  /-- Named rings hold the ring for bits, the ring for residues if there is a dealer, the further ring of the program, and each ring that folds. -/
  rings : ∀ R, L.rings = some R → .two ∈ R ∧ (o.dealers.Nonempty → .odd () ∈ R) ∧ (o.program = .nonces → .more false ∈ R) ∧
    (o.program = .kits → .more true ∈ R) ∧ ∀ c, L.blocks c ≠ [] → c ∈ R := by exact nofun
  /-- Uniform answers of the hash give uniform coins and expansions. -/
  fair : (∀ r, (unif (F.Coins × F.Tail)).map (L.coins r) = unif F.Coins) ∧ ∀ b, (unif (F.Expansion × F.Tail)).map (L.expand b) = unif F.Expansion
/-- The premises of the joined claims, with residue fields of at least `k` elements. They name no corrupt set. -/
structure Deployment.Ok (D : F.Deployment) (k : ℕ) : Prop where
  (profile : p.Ok) (frame : F.Ok) (sizes : 1 ≤ p.f ∧ p.f ≤ p.N)
  link : IsField F.K.Λ ∧ CharP F.K.Λ 2 ∧ orderOf F.w = F.star ∧ ∀ d : Fin F.sums → Fq, ∑ t, F.θ t * F.embQ (d t) = 0 → d = 0
  plans : ∀ o : F.Order, o.size ≤ F.most → (D.plan o).Ok o
  fields : 1 ≤ k ∧ ∀ c, k ≤ residues (F.check c).Λ
variable (F) in
/-- The engine's error `ε_run` for `h` calls of its hash, `m` other moves and `b` names, in the sizes of the frame. -/
def error (k h m b : ℕ) : ℝ :=
  let calls := h + (2 + (p.N + 1) * parts F.deep) * m
  3 * ((p.N + F.most * p.slots + 3) * calls + m : ℕ) ^ 2 / Fintype.card F.Dg + m * (1 / Fintype.card F.Mac + 1 / k) +
    calls * (14 * (1 / residues F.K.Λ + 1 / residues F.short.check.Λ + 1 / residues F.long.check.Λ)) +
    b * (1 / Common.q ^ F.sums + (Common.q + 1) * 2 ^ 43 / F.star)
end Frame
open Frame

/-- The set `C⁺` for `C`: it adds the first holders outside `C`, up to `f`. -/
def widen (p : Profile) (C : Finset p.Party) : Finset p.Party := C ∪ ((Cᶜ.sort (· ≤ ·)).take (p.f - #C)).toFinset

/-- **A deployment in bounds serves each pair of sets.** -/
def Deploys : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (k : ℕ), D.Ok k →
  (∀ (C : Finset p.Party) (C' : Sets p.Party p.f), C ⊆ C'.1 → Joined (D.rules C C') k) ∧
  ∀ C : Finset p.Party, #C ≤ p.f → C ⊆ widen p C ∧ #(widen p C) = p.f
/-- **The joined bound for one deployment.** It holds for each corrupt set `C` of at most `f` holders, with `C⁺` from `widen`. The model and the limits are
those of `JoinedOnEngine`. Only the forger at the end reads `C`. -/
def DeployedBound : Prop := ∀ (p : Profile) (F : Frame p) (D : F.Deployment) (N : Counts) (d : Chains) (k : ℕ) (ε a : ℝ), D.Ok k → d.Serve p N →
  F.rings.Ok ε → ∀ (C : Finset p.Party) (C' : Sets p.Party p.f), #C ≤ p.f → C'.1 = widen p C →
  ∀ (P : Opened → F.MailPlayer C C' (Bytes × Sig)) (h h' h'' m b : ℕ), (∀ w, MailCalls (P w) h h' h'' m) → (∀ w, Names (P w) b) →
    let m' := F.perMove * m
    onMessagesShown d.draw N (D.rules C C') P ≤ F.error k h'' m b +
      joinedBound p N a ((h' + m') * ε) (endTerm C N (joinedAdversary N (D.rules C C') P) (h + 4 * m + 4 * m') (2 * m'))

end MoulinCores.Run
