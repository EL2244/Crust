import MoulinTables.Proof.Engine.Plan

/-! # The relation between the two sides under fixed oracles, and one claim for each kind of move -/
noncomputable section
namespace MoulinTables.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : ℕ) (X : F.Rules C C') (g : (z : Z F C C') → ZV F C C' z)

/-- The store under the key `s` and the named points. -/
def storeOf (s : Pair) (ring : F.R.Slot × Entry → p.Party → F.words.R) : (F.setting C C').Store
  | .ring n, l => let v : F.words.R := (Sum.elim s.1 s.2 l.2 : ℤ)
    if n = 16 then some (v, F.words.pts.fill (F.words.slot l.1) C'.1 v (ring l)) else none
  | .bit, l | .zero, l | .lane _, l | .wide, l | .key, l | .toss, l | .guard, l => l.elim
/-- The invariant of the functionality under the key `s`. It holds for the true one and, at `s = 0`, for the copy. -/
structure Sound (s : Pair) (f : (F.setting C C').Func) (ρ : F.Dg → Option F.Rounds) : Prop where
  touched : ∀ rid, (ρ rid).isSome → f.known.isSome
  even : ∀ P rid, f.streams P rid = under f rid
  salt : ∀ j, (f.salt j).isSome → j ∉ C ∧ f.known.isSome ∧ f.stand j (f.count j) = .idle ∧ ∃ ring, f.store = storeOf s ring
  later : ∀ j m, f.count j < m → f.stand j m = .idle
  request : ∀ rid B, f.records rid = some B → (ρ rid).isSome ∧ ∃ o, B.x = .inl o ∧ o.Fits ∧ B.req.prog = o.program (X.layout o) ∧ ¬ B.spoiled ∧
    (∀ t, Fair s (B.hand t)) ∧ (∀ y, B.own y = none) ∧ ∀ j, (B.priv j).isSome → j ∉ C ∧ j ∈ p.preparers
  first : ∀ rid B d y, f.records rid = some B → B.first = some (d, y) → F.depth ≤ B.stage
  passed : ∀ j m out, f.stand j m = .passed out → ∃ rid B y got, f.records rid = some B ∧ B.first = some (out.digest, y) ∧
    (B.priv j).isSome ∧ out = B.result (f.streams B.req.prog rid) () rid j out.digest got y
/-- Two states of a run that show the same. -/
def StandRel : (F.setting C C').Stand → (F.setting C C').Stand → Prop
  | .passed o, .passed o' => o.digest = o'.digest
  | .passed _, _ | _, .passed _ => False
  | a, b => a = b
structure Twin (s : Pair) (f f' : (F.setting C C').Func) (ρ : F.Dg → Option F.Rounds) : Prop where
  (known : f.known = f'.known) (count : f.count = f'.count) (salt : f.salt = f'.salt)
  store : (f.store = (fun _ _ => none) ∧ f'.store = fun _ _ => none) ∨ ∃ ring, f.store = storeOf s ring ∧ f'.store = storeOf 0 ring
  stood : ∀ j k l, (f.stood j k l).isSome = (f'.stood j k l).isSome
  stand : ∀ j m, StandRel (f.stand j m) (f'.stand j m)
  records : ∀ rid, Option.Rel (fun B B' => B' = { B with las := B'.las }) (f.records rid) (f'.records rid)
  made : ∀ d, (f.made d).isSome = (f'.made d).isSome
  link : ∀ rid, (ρ rid).isSome → Link C' (under f rid) s (under f' rid)
/-- The runs that the honest code has noted. -/
structure Runs (s : F.Home) (f : (F.setting C C').Func) : Prop where
  (salts : s.salts = f.count) (fixed : s.fixed ↔ f.known.isSome)
  key : (s.desk.book.key = none → f.store = (fun _ _ => none) ∧ ∀ j, f.salt j = none) ∧ (s.desk.book.key ≠ none → s.desk.book.keyed ∧ f.store ≠ fun _ _ => none)
  keyed : ∀ j m, s.runs j m ≠ none → s.desk.book.key ≠ none
  runs : ∀ j m rid o, s.runs j m = some (rid, o) → m ≤ f.count j ∧ f.stand j m ≠ .idle ∧ ∃ B, f.records rid = some B ∧ B.x = .inl o ∧
    (f.stand j m = .joined rid ∨ (∃ r, f.stand j m = .going rid r) ∨ f.stand j m = .over ∨
      ∃ out y got, f.stand j m = .passed out ∧ B.first = some (out.digest, y) ∧ out = B.result (f.streams B.req.prog rid) () rid j out.digest got y)
/-- The item belongs to the name `rid`, at the index `a`. -/
def Under' (y : Item) (rid : F.Dg) (a : F.Index) : Prop := y = .attempt (F.name rid a) ∨ y = .kit (F.name rid a) ∨ y = .coin (F.name rid a)
/-- The vault and the tables against the true streams. -/
structure Secrets (key : Key) (f : (F.setting C C').Func) (ρ : F.Dg → Option F.Rounds) (W : Desk F.R) (V : Vault p) : Prop where
  made : ∀ y, y ∈ W.book.made ↔ ∃ rid a, (ρ rid).isSome ∧ Under' y rid a
  values : ∀ rid a, (ρ rid).isSome → let t := under f rid; let n := F.name rid a
    V.nonces n = nonceOf C' t key.2 a ∧ V.kits n = kitOf C' t a ∧ F.R.enc (V.coins n) = tossOf t a ∧
    Keys C' t a (g (.inr (.coinKeys n))) (g (.inr (.kitKeys n)))
/-- What party `j` holds of an item is what the named points, the values and the tables give. -/
def Matches (m : Mine F.R) (j : p.Party) (n : Named F.R) (V : Vault p) : Item → Prop
  | .attempt a => let x := V.nonces a
    m.nonceSlot a = n.slot ∧ (∀ i, m.x₁ a i = F.R.pts₁.fill (F.R.slot₁ n.slot) C'.1 (x.x.1 i) (n.x₁ i) j) ∧
    (∀ i, m.x₂ a i = F.R.pts₂.fill (F.R.slot₂ n.slot) C'.1 (x.x.2 i) (n.x₂ i) j) ∧ m.μ₀ a = n.atZero C'.1 x.mask j ∧
    (∀ i s, i.val % (p.T - p.f) = s.val → m.μ a i = F.R.ptsQ.fill (F.R.lanes.x s) C'.1 (x.mask i) (n.μ · i) j) ∧
    (∀ c, m.second a c = F.R.ptsL.fill 0 C'.1 (F.R.up (x.second c)) (n.second c) j) ∧ n.move₁ = 0 ∧ n.move₂ = 0
  | .kit κ => let s : KitKeys F.R := g (.inr (.kitKeys κ)); let k := F.R.ptsK.fill (F.R.slotK n.slot) C'.1; let l := F.R.ptsL.fill 0 C'.1
    m.kitSlot κ = n.slot ∧ m.mask κ = l (F.R.up (V.kits κ).mask) n.mask j ∧
    (∀ b, m.bit κ b = k (if (V.kits κ).Passes .three b.val then 1 else 0) (n.bit b) j) ∧
    (∀ o, m.seed κ o = (k (n.seeds C'.1 s o).1 ((n.seed o).2 · |>.1) j, k (n.seeds C'.1 s o).2 ((n.seed o).2 · |>.2) j)) ∧
    (∀ o, m.guard κ o = (l (n.guardKey C'.1 s o) ((n.guard o).2 · |>.1) j, l (s o).2.2 ((n.guard o).2 · |>.2) j)) ∧
    m.ownSeed κ = n.seeds C'.1 s j ∧ m.ownGuard κ = n.guardKey C'.1 s j
  | .coin c => let s : CoinKeys F.R := g (.inr (.coinKeys c)); let k := F.R.ptsK.fill 0 C'.1; let κ := F.R.enc (V.coins c)
    m.toss c = (k κ.1 (n.toss · |>.1) j, k κ.2 (n.toss · |>.2) j) ∧
    (∀ o, m.gate c o = (k (n.gateKey C'.1 s o) ((n.gate o).2 · |>.1) j, k (s o).2.1 ((n.gate o).2 · |>.2.1) j, k (s o).2.2 ((n.gate o).2 · |>.2.2) j)) ∧
    m.ownGate c = n.gateKey C'.1 s j
/-- The items of a list at a party are held there, and the counts of a view fit its list. -/
def Lists (B : Book p) : Prop := ∀ j n o, B.lists j n = some o → o.view.list.coin = n ∧ B.mark j (.coin n) ≠ none ∧
  (∀ y ∈ o.view.list.items, B.mark j y ≠ none) ∧ o.view.list.positions.length ≤ 16 ∧ o.chals.length ≤ o.view.list.positions.length ∧
  o.chals.length = (o.view.steps.map (·.2)).sum ∧ o.sent = done o.view
/-- The desks of the two sides. -/
structure Desks (key : Key) (s : F.Home) (f : (F.setting C C').Func) (c : F.Copy C C') (W : Desk F.R) (V : Vault p) : Prop where
  (book : W.book = { s.desk.book with made := W.book.made }) (all : s.desk.book.made = Set.univ) (committed : W.committed = s.desk.committed)
  (shifts : V.shifts = s.shifts) (lists : Lists s.desk.book) (copy : (c.keyed ↔ s.desk.book.keyed) ∧ c.key = s.desk.book.key)
  pub : ∀ k, s.desk.book.key = some k → k = key.pub
  key : s.desk.book.keyed → ∀ j, (∀ t l, (s.mine j).s₁ t l = F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) (c.named.s₁ t · l) j) ∧
    ∀ i, (s.mine j).gram i = F.R.ptsL.fill 0 C'.1 (F.R.up (Row.three.gain * gram key.2 i)) (c.named.gram i) j
  keyNamed : ∀ n, W.named none = some n → s.desk.book.keyed ∧ n = c.named
  /-- What was named for an item are the points of the first pass on its name. -/
  named : ∀ y n, W.named (some y) = some n → ∃ rid a B d z, Under' y rid a ∧ f.records rid = some B ∧ B.first = some (d, z) ∧
    n = naming (under c.func rid) z a y ∧ ∃ o, B.x = .inl o ∧ y ∈ o.items rid
  held : ∀ j y, s.desk.book.mark j y ≠ none → s.desk.book.key ≠ none ∧ j ∈ p.preparers \ C ∧ (W.named none).isSome ∧ y ∈ W.book.made ∧
    ∃ n, W.named (some y) = some n ∧ Matches g (s.mine j) j n V y
/-- The whole relation. -/
structure Rel (key : Key) (l : Left F C C') (r : Right F C C') : Prop where
  (rounds : r.1.rounds = l.2.2) (salts : r.1.salts = l.1.salts) (runs : r.1.runs = l.1.runs)
  (sound : Sound X key.2 l.2.1 l.2.2) (copy : Sound X 0 r.1.func l.2.2) (twin : Twin key.2 l.2.1 r.1.func l.2.2) (noted : Runs l.1 l.2.1)
  (secrets : Secrets g key l.2.1 l.2.2 r.2.1 r.2.2) (desks : Desks g key l.1 l.2.1 r.1 r.2.1 r.2.2)
/-- The two sides agree on the move `x`. -/
def Agree (key : Key) (x : Move' F C C') : Prop := ∀ l r, Rel X g key l r →
  Coupled (fun a b => a.1 = b.1 ∧ Rel X g key a.2 b.2) 1 0 (fixed g (lateLeft N X key x l)) (fixed g (right N X key x r))
end Over
open Over

/-- A family of moves on which the two sides agree. -/
def AgreeOn (S : ∀ {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}, Move' F C C' → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ) g (key : Key) (ε : ℝ)
    (x : Move' F C C'), Given X ε → S x → Agree N X g key x
def SimSmall : Prop := AgreeOn fun | .hash _ | .key .. | .fix _ | .draw _ => True | _ => False
def SimTouch : Prop := AgreeOn fun | .read _ | .start .. => True | _ => False
def SimEngine : Prop := AgreeOn fun | .engine _ => True | _ => False
def SimCollect : Prop := AgreeOn fun | .collect .. => True | _ => False
def SimLate : Prop := AgreeOn fun | .commit .. | .show .. | .late _ => True | _ => False

end MoulinTables.Run
