import RobustTables.Proof.Batches.Over.Defs

/-! # The relation between the two sides, under a guess of how each batch ends -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} (X : Rules F C C') (N : ℕ)

/-! ## Guesses -/
variable (F) in
/-- For each name that gets a record: the known streams with zeros for the drawn pieces, the preparers, and whether the batch is spoiled in the end. -/
abbrev Guess := F.Dg → Option (F.Streams × Finset p.Party × Bool)
/-- The known streams under a name. -/
def knownAt (f : (F.setting C C').Func) (P : (F.setting C C').Program) (rid : F.Dg) : F.Streams := (f.known.map (· P rid)).getD fun _ => (default, 0)
/-- The guess that is true of a state. -/
def guessOf (f : (F.setting C C').Func) : Guess F := fun rid => (f.records rid).map fun B =>
  (withRounds (knownAt f B.req.prog rid) 0, B.req.prog.preparers, decide B.spoiled)
/-- The guess can no longer come true. -/
def Dead (c : Guess F) (f : (F.setting C C').Func) : Prop := f.known.isSome ∧ ∃ rid B, f.records rid = some B ∧
  ∀ b, c rid = some (withRounds (knownAt f B.req.prog rid) 0, B.req.prog.preparers, b) →
    (B.spoiled ∧ b = false) ∨ (B.first ≠ none ∧ ¬ B.spoiled ∧ b = true)
variable (Y) in
/-- The true streams u give the items that the draws w give beside the known streams k, and the keys of the tables. -/
def Yields (g : Ora Y) (k u : F.Streams) (w : Raw F) (rid : F.Dg) (S : Finset p.Party) : Prop := ∀ a,
  nonceX u a = (nonceFrom (F := F) 0 0 (w.1.1 a)).x ∧ ∑ U, (u U).1.μ a = (w.1.1 a).2.2.2 ∧ kitOf C' u a = kitsOf C' k w a ∧
  F.R.enc (w.1.2.2 a) = tossOf u a ∧ Run.Over.Keys C' u a (g.coinKeys (Y.name rid S a)) (g.kitKeys (Y.name rid S a))
/-- How the first draws of the two sides are tied under a guess. -/
structure Linked (g : Fns Y E) (c : Guess F) (υ : F.Dg → Finset p.Party → F.Rounds) (t : F.Dg → F.Sources × F.Values) (ω : Drawn F) : Prop where
  rounds : ∀ rid S, υ rid S = roundsOf C' (ω.1 rid S)
  hidden : ∀ rid S a, g.hidden (Y.name rid S a) = ((ω.1 rid S).1.1 a).2.2.1
  streams : ∀ rid k S b, c rid = some (k, S, b) →
    let k' := withRounds k (υ rid S); let h := dialed (C' := C') k' (ω.2 rid) fun a => (kitsOf C' k (ω.1 rid S) a).reply
    let u : F.Streams := pick (G := F.setting C C') (t rid) k'
    (b = true → t rid = h) ∧ (∀ y, Shows y → shown u 0 y = shown (pick (G := F.setting C C') h k') 0 y) ∧
      (b = false → Yields (C' := C') Y g.right k u (ω.1 rid S) rid S)

/-! ## The functionality and its copy -/
/-- The record under a name holds this request. -/
def Recorded (f : (F.setting C C').Func) (rid : F.Dg) (o : Request F) : Prop := ∃ B t, f.records rid = some B ∧ B.x = .inr t ∧ X.request t = some o
/-- The run m of j stands on the name rid. -/
def Bound (f : (F.setting C C').Func) (j : p.Party) (m : ℕ) (rid : F.Dg) : Prop :=
  f.stand j m = .joined rid ∨ (∃ r, f.stand j m = .going rid r) ∨ f.stand j m = .over ∨
    ∃ out B y got, f.stand j m = .passed out ∧ f.records rid = some B ∧ B.first = some (out.digest, y) ∧
      out = B.result (f.streams B.req.prog rid) () rid j out.digest got y
structure Sound (f : (F.setting C C').Func) : Prop where
  store : f.store = fun _ _ => none
  salt : ∀ j, (f.salt j).isSome → j ∉ C ∧ f.known.isSome ∧ f.stand j (f.count j) = .idle
  later : ∀ j m, f.count j < m → f.stand j m = .idle
  request : ∀ rid B, f.records rid = some B → f.known.isSome ∧ (∀ y, B.own y = none) ∧
    ∃ t o, B.x = .inr t ∧ X.request t = some o ∧ B.req.prog = o.program (X.layout o)
  first : ∀ rid B, f.records rid = some B → B.first ≠ none → F.depth ≤ B.stage
/-- Two states of a run that show the same. -/
def StandRel : (F.setting C C').Stand → (F.setting C C').Stand → Prop
  | .passed _, .passed _ => True
  | .passed _, _ | _, .passed _ => False
  | a, b => a = b
structure Twin (c : Guess F) (f f' : (F.setting C C').Func) : Prop where
  same : f' = { f with hid := f'.hid, stand := f'.stand, made := f'.made }
  stand : ∀ j m, StandRel (f.stand j m) (f'.stand j m)
  made : ∀ d, (f.made d).isSome = (f'.made d).isSome
  link : ∀ rid B, f.records rid = some B → let P := B.req.prog
    ∃ b, c rid = some (withRounds (knownAt f P rid) 0, P.preparers, b) ∧ (B.spoiled → b = true) ∧ (B.first ≠ none → b = false) ∧
      (b = true → f.hid rid = f'.hid rid) ∧ ∀ y, Shows y → shown (f.streams P rid) 0 y = shown (f'.streams P rid) 0 y
/-- What a call that names no stream, draws no salt and starts no run leaves as it is. -/
structure Grows (f f₁ : (F.setting C C').Func) : Prop where
  (hid : f₁.hid = f.hid) (known : f₁.known = f.known) (count : f₁.count = f.count)
  fresh : ∀ rid, f.records rid = none → f₁.records rid = none
  records : ∀ rid B, f.records rid = some B → ∃ B₁, f₁.records rid = some B₁ ∧ B₁.x = B.x ∧ B₁.req = B.req ∧ (B.first ≠ none → B₁.first = B.first)
  bound : ∀ j m rid, Bound f j m rid → Bound f₁ j m rid
/-- The calls of the batches that are of this kind and read no result. -/
def Quiet : E.Call → Prop
  | .inr (.fix ..) | .inr (.draw _) | .inr (.start ..) | .inr (.result ..) => False
  | _ => True

/-! ## Points -/
section Points
variable (g : Ora Y) (V : Vault p) (j : p.Party) (m n : Named F.R)
variable (C') in
/-- The points and values m of party j for an item are those that the named points n, the values and the tables give. -/
def Matches : Item → Prop
  | .attempt a => let x := V.nonces a
    m.slot = n.slot ∧ (∀ i, m.x₁ i j = F.R.pts₁.fill (F.R.slot₁ n.slot) C'.1 (x.x.1 i) (n.x₁ i) j) ∧
    (∀ i, m.x₂ i j = F.R.pts₂.fill (F.R.slot₂ n.slot) C'.1 (x.x.2 i) (n.x₂ i) j) ∧ m.μ₀ j = n.atZero C'.1 x.mask j ∧
    ∀ i s, i.val % (p.T - p.f) = s.val → m.μ j i = F.R.ptsQ.fill (F.R.lanes.x s) C'.1 (x.mask i) (n.μ · i) j
  | .kit κ => let s := g.kitKeys κ; let k := F.R.ptsK.fill (F.R.slotK n.slot) C'.1; let l := F.R.ptsL.fill 0 C'.1
    m.slot = n.slot ∧ m.mask j = l (F.R.up (V.kits κ).mask) n.mask j ∧
    (∀ b, m.bit b j = k (if (V.kits κ).Passes .three b.val then 1 else 0) (n.bit b) j) ∧
    (∀ o, (m.seed o).2 j = (k (n.seeds C'.1 s o).1 ((n.seed o).2 · |>.1) j, k (n.seeds C'.1 s o).2 ((n.seed o).2 · |>.2) j)) ∧
    (∀ o, (m.guard o).2 j = (l (n.guardKey C'.1 s o) ((n.guard o).2 · |>.1) j, l (s o).2.2 ((n.guard o).2 · |>.2) j)) ∧
    (m.seed j).1 = n.seeds C'.1 s j ∧ (m.guard j).1 = n.guardKey C'.1 s j
  | .coin c => let s := g.coinKeys c; let k := F.R.ptsK.fill 0 C'.1; let κ := F.R.enc (V.coins c)
    m.toss j = (k κ.1 (n.toss · |>.1) j, k κ.2 (n.toss · |>.2) j) ∧
    (∀ o, (m.gate o).2 j = (k (n.gateKey C'.1 s o) ((n.gate o).2 · |>.1) j, k (s o).2.1 ((n.gate o).2 · |>.2.1) j, k (s o).2.2 ((n.gate o).2 · |>.2.2) j)) ∧
    (m.gate j).1 = n.gateKey C'.1 s j
variable (C') in
/-- The points of the second form of the product. -/
def Second (a : Name) : Prop := ∀ c, m.second c j = F.R.ptsL.fill 0 C'.1 (F.R.up ((V.nonces a).second c)) (n.second c) j
variable (C') in
/-- The points of the key. -/
def KeyMatches (key : Key) : Prop := (∀ t l, m.s₁ t j l = F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) (n.s₁ t · l) j) ∧
  ∀ i, m.gram i j = F.R.ptsL.fill 0 C'.1 (F.R.up (Row.three.gain * gram key.2 i)) (n.gram i) j
/-- The Commit that keys, shares and points give under fixed oracles. -/
def remade (A : Mat) (a : Name) (c : Y.firm.Claimed) : Sent := Y.firm.cut (Y.firm.commitTerms A a j c.μ (g.early (.noise a j c.η c.shares))
  fun l => if l ∈ (members a).erase j then g.early (.pad a s(j, l) (c.keys l)) else 0)
end Points
/-- What is named for an item at the index a, from the known streams k, the points y of a first pass, the pieces r of the masks and the vault. -/
def namedFor (k : F.Streams) (y : (F.setting C C').Outs) (r : Name → Sets p.Party p.f → Fin 256 → Short) (V : Vault p) (a : F.Index) : Item → Named F.R
  | .attempt n => { naming k y a (.attempt n) with second := lifted (r n) (V.nonces n).reply }
  | z => naming k y a z
/-- The items of a list that a party has sent on are held there, and the counts of its view fit the list. -/
def Kept (B : Book p) (j : p.Party) (n : Name) (o : Open p) : Prop := o.view.list.coin = n ∧ B.mark j (.coin n) ≠ none ∧
  (∀ y ∈ o.view.list.items, B.mark j y ≠ none) ∧ o.view.list.positions.length ≤ 16 ∧ o.chals.length ≤ o.view.list.positions.length ∧
  o.chals.length = (o.view.steps.map (·.2)).sum ∧ o.sent = done o.view

/-! ## The relation -/
variable (g : Fns Y E) (key : Key) (c : Guess F) (υ : F.Dg → Finset p.Party → F.Rounds) (ω : Drawn F)
/-- The public part of the memory of the holders, as the translator keeps it. -/
structure Copied (s : Home Y) (r : Copy Y E) : Prop where
  (fixed : r.home.fixed = s.fixed) (salts : r.home.salts = s.salts) (runs : r.home.runs = s.runs) (has : r.home.has = s.has)
  (takers : r.home.takers = s.takers) (under : r.home.under = s.under) (leaf : r.home.leaf = s.leaf) (set : r.home.set = s.set)
  (stage : r.home.front.stage = s.front.stage) (chosen : r.home.front.chosen = s.front.chosen)
  (keyed : r.keyed ↔ s.held.desk.book.keyed) (key : r.key = s.held.desk.book.key)
  leaves : ∀ z, (∀ a j t m, z ≠ .leaf a j t m) → s.set z = none
/-- The memory of the holders against the functionality. -/
structure Noted (s : Home Y) (f : (F.setting C C').Func) : Prop where
  (salts : s.salts = f.count) (fixed : s.fixed.isSome ↔ f.known.isSome)
  /-- The known streams are one table with the drawn pieces put in. -/
  known : f.known.isSome → ∃ k : F.Dg → F.Streams, ∀ P rid, knownAt f P rid = withRounds (k rid) (υ rid P.preparers)
  runs : ∀ j m rid o, s.runs j m = some (rid, o) → Recorded X f rid o ∧ Bound f j m rid ∧ j ∈ o.crew \ C ∧ s.held.desk.book.key ≠ none
  has : ∀ j y, y ∈ s.has j → ∃ rid o, Recorded X f rid o ∧ o.Makes Y rid y
  takers : ∀ b l, l ∈ s.takers b → ∃ rid o, Recorded X f rid o ∧ b = Y.lot rid o.crew ∧ ∀ y, o.Makes Y rid y → y ∈ s.has l
/-- The items that were made, against the draws. -/
structure Stocked (s : Home Y) (f : (F.setting C C').Func) (r : Copy Y E) (W : Desk F.R) (V : Vault p) : Prop where
  made : ∀ y, y ∈ W.book.made ↔ ∃ rid S a, (r.rounds rid S).isSome ∧ Y.At rid S a y
  recorded : ∀ rid o, Recorded X f rid o → (r.rounds rid o.crew).isSome
  values : ∀ rid S z, r.rounds rid S = some z → s.fixed.isSome ∧ ∀ P a, let n := Y.name rid S a; let κ := kitsOf C' (knownAt f P rid) (ω.1 rid S)
    z = (υ rid S, fun a => (κ a).reply) ∧ V.nonces n = noncesOf (Y := Y) C' key (s.fixed.getD 0).1 rid S (ω.1 rid S) a ∧ V.kits n = κ a ∧
      V.coins n = (ω.1 rid S).1.2.2 a ∧ r.replies n = (V.nonces n).reply
/-- The records ahead of the message. -/
structure Fronts (s : Home Y) (f : (F.setting C C').Func) (G : Y.firm.Front) (V : Vault p) : Prop where
  (chosen : G.chosen = s.front.chosen) (summed : G.summed = s.front.summed) (spoiled : G.spoiled = ∅)
  stage : ∀ j b, (s.front.stage j b = .fresh ∨ s.front.stage j b = .locked → G.stage j b = .fresh) ∧
    (G.stage j b = .ready ↔ s.front.stage j b = .ready) ∧ (G.stage j b = .passed ↔ s.front.stage j b = .passed)
  audits : ∀ j b K a, s.front.stage j b = .passed → s.front.chosen b = some K → a ∈ K → .attempt a ∈ s.has j
  chose : ∀ j b, s.front.stage j b = .passed → s.front.chosen b ≠ none
  dealer : (s.held.desk.book.keyed → ∃ n, G.names none = some n ∧ ∀ j, KeyMatches C' j (s.mine j none) n key) ∧
    (¬ s.held.desk.book.keyed → G.names none = none ∧ s.held.desk.book.key = none) ∧ ∀ k, s.held.desk.book.key = some k → k = key.pub
  /-- What was named for an item comes from the first pass on its name. -/
  named : ∀ y n, G.names (some y) = some n → ∃ rid o a B d z, Recorded X f rid o ∧ f.records rid = some B ∧ B.first = some (d, z) ∧
    Y.At rid o.crew a y ∧ n = namedFor (knownAt f B.req.prog rid) z (s.fixed.getD 0).1 V a y ∧ ∀ a', y = .attempt a' → G.points a' = (s.fixed.getD 0).2 a'
  has : ∀ j y, y ∈ s.has j → j ∉ C ∧ s.held.desk.book.key ≠ none ∧ s.front.stage j (Y.batch y) ≠ .fresh ∧ s.front.stage j (Y.batch y) ≠ .locked ∧
    ∃ n, G.names (some y) = some n ∧ Matches C' g.right V j (s.mine j (some y)) n y ∧ ∀ a, y = .attempt a →
      (s.front.stage j (Y.batch y) = .passed ∨ s.held.desk.book.mark j y ≠ none → Second C' V j (s.mine j (some y)) n a) ∧
      (j ∈ members a → s.front.formed j a = G.formed j a ∧ (G.formed j a).2 =
        remade g.right j key.1.2 a (claimed C'.1 n a (V.nonces a).x (V.nonces a).mask (g.right.keys a) j))
/-- The records after the message. -/
structure Desks (s : Home Y) (G : Y.firm.Front) (W : Y.firm.Held) (V : Vault p) : Prop where
  held : W = { s.held with desk := { s.held.desk with book := { s.held.desk.book with made := W.desk.book.made }, named := W.desk.named } }
  (all : s.held.desk.book.made = Set.univ) (shifts : V.shifts = s.shifts)
  named : ∀ y n, W.desk.named y = some n → G.names y = some n
  marks : ∀ j y, s.held.desk.book.mark j y ≠ none → y ∈ s.has j ∧ W.desk.named none = G.names none ∧ W.desk.named (some y) = G.names (some y)
  lists : ∀ j n o, s.held.desk.book.lists j n = some o ∨ s.held.seen j n = some o → Kept s.held.desk.book j n o
/-- The whole relation. -/
structure Rel (l : Left Y E) (r : Right Y E) : Prop where
  linked : Linked g c υ l.2.2.hid ω
  sim : (r.1.mem, r.1.sim) = l.2.1
  (sound : Sound X l.2.2) (twin : Twin c l.2.2 r.1.func)
  (copied : Copied l.1 r.1) (noted : Noted X υ l.1 l.2.2) (stocked : Stocked X key υ ω l.1 l.2.2 r.1 r.2.2.1.desk r.2.2.2)
  (fronts : Fronts X g key l.1 l.2.2 r.2.1 r.2.2.2) (desks : Desks l.1 r.2.1 r.2.2.1 r.2.2.2)
/-- The two sides agree on the move x, until the guess fails. -/
def Agree (x : Turn Y E) : Prop := ∀ l r, Rel X g key c υ ω l r →
  Coupled (fun a b => Dead c a.2.2.2 ∨ (a.1 = b.1 ∧ Rel X g key c υ ω a.2 b.2)) 1 0 (left X N g key υ x l) (ahead X N g key true ω x r)

end RobustTables.Batch.Over
