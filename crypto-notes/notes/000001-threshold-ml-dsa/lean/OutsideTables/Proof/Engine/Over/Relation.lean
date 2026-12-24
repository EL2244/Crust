import OutsideTables.Proof.Engine.Over.Plan

/-! # The relation between the two sides under fixed oracles, and one claim for each kind of move -/
noncomputable section
namespace OutsideTables.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame
open MoulinTables (Name Item Row Short Dial Fp Nonce Kit prime scaled scaledSum product up widened cross KeyTest gram)
namespace Over
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} (Cs : Finset p.Holder) (cap : ℕ) (X : F.Rules C C') (g : (z : Z F C C') → ZV F C C' z)

/-- The store under the key `s` and the named points. -/
def storeOf (s : Pair) (ring : Slot F.R × Entry → p.Helper → F.words.R) : (F.setting C C').Store
  | .ring n, l => let v : F.words.R := (Sum.elim s.1 s.2 l.2 : ℤ)
    if n = 16 then some (v, F.words.pts.fill (F.words.slot l.1) C'.1 v (ring l)) else none
  | .bit, l | .wide, l | .key, l | .guard, l => l.elim
/-- The invariant of the functionality under the key `s`. It holds for the true one and, at `s = 0`, for the copy. -/
structure Sound (s : Pair) (f : (F.setting C C').Func) (ρ : F.Dg → Option F.Rounds) : Prop where
  touched : ∀ rid, (ρ rid).isSome → f.known.isSome
  even : ∀ P rid, f.streams P rid = under f rid
  salt : ∀ j, (f.salt j).isSome → j ∉ C ∧ f.known.isSome ∧ f.stand j (f.count j) = .idle ∧ ∃ ring, f.store = storeOf s ring
  later : ∀ j m, f.count j < m → f.stand j m = .idle
  request : ∀ rid B, f.records rid = some B → (ρ rid).isSome ∧ ∃ o, B.x = .inl o ∧ o.toOrder.Fits ∧ B.req.prog = o.program (X.layout o) ∧ ¬ B.spoiled ∧
    (∀ t, Fair s (B.hand t)) ∧ (∀ y, B.own y = none) ∧ ∀ j, (B.priv j).isSome → j ∉ C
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
  link : ∀ rid, (ρ rid).isSome → Mirrors C' (under f rid) s (under f' rid)
/-- The runs that the honest code has noted. -/
structure Runs (s : F.Home) (f : (F.setting C C').Func) : Prop where
  (salts : s.salts = f.count) (fixed : s.fixed ↔ f.known.isSome)
  key : (s.desk.book.key = none → f.store = (fun _ _ => none) ∧ ∀ j, f.salt j = none) ∧ (s.desk.book.key ≠ none → f.store ≠ fun _ _ => none)
  keyed : ∀ j m, s.runs j m ≠ none → s.desk.book.key ≠ none
  runs : ∀ j m rid o, s.runs j m = some (rid, o) → m ≤ f.count j ∧ f.stand j m ≠ .idle ∧ ∃ B, f.records rid = some B ∧ B.x = .inl o ∧ (B.priv j).isSome ∧
    (f.stand j m = .joined rid ∨ (∃ r, f.stand j m = .going rid r) ∨ f.stand j m = .over ∨
      ∃ out y got, f.stand j m = .passed out ∧ B.first = some (out.digest, y) ∧ out = B.result (f.streams B.req.prog rid) () rid j out.digest got y)
  /-- A helper has one run on a name. -/
  one : ∀ j m m' rid o o', s.runs j m = some (rid, o) → s.runs j m' = some (rid, o') → m = m'
/-- The item belongs to the name `rid`, at the index `a`. -/
def Under' (y : Item) (rid : F.Dg) (a : F.Index) : Prop := y = .attempt (item rid a) ∨ y = .kit (item rid a)
/-- The vault and the tables against the true streams. -/
structure Secrets (key : Key) (f : (F.setting C C').Func) (ρ : F.Dg → Option F.Rounds) (W : Desk F.R) (V : Vault p) : Prop where
  made : ∀ y, y ∈ W.book.made ↔ ∃ rid a, (ρ rid).isSome ∧ Under' y rid a
  values : ∀ rid a, (ρ rid).isSome → let t := under f rid; let n := item rid a
    V.items.nonces n = nonceOf C' t key.2 (V.items.nonces n).mask a ∧ V.items.kits n = kitOf C' t a ∧ Keys t a (g (.inr (.guards n)))
/-- The desks of the two sides. -/
structure Desks (key : Key) (s : F.Home) (f : (F.setting C C').Func) (c : F.Copy C C') (W : Desk F.R) (V : Vault p) : Prop where
  (book : W.book = { s.desk.book with made := W.book.made }) (points : W.key = s.desk.key) (shifts : V.shifts = s.shifts) (copy : c.key = s.desk.book.key)
  pub : ∀ k, s.desk.book.key = some k → k = key.pub
  handed : ∀ a b, (a, b) ∈ W.handed ↔ ∃ n rid o, (a, n) ∈ s.done ∧ s.runs a n = some (rid, o) ∧ b = F.number rid
  done : ∀ a n, (a, n) ∈ s.done → s.runs a n ≠ none
  /-- The request of each run stands under its name. -/
  orders : ∀ a n rid o, s.runs a n = some (rid, o) → s.desk.book.orders (F.number rid) = some o.toOrder
  /-- What was named for a batch are the points of the first pass on its name. -/
  named : ∀ b, Option.Rel (fun ν ν' : Named F.R => ν' = { ν with points := ν'.points } ∧ ν.slot = (fun n => F.nonceSlot n.unpair.2) ∧ ν.move = 0 ∧
    ∃ rid B d y, b = F.number rid ∧ f.records rid = some B ∧ B.first = some (d, y) ∧
      ∀ l, { ν'.points l with toKeyPart := {} } = learn fun k o => y k o l) (s.desk.named b) (W.named b)
/-- The whole relation. -/
structure Rel (key : Key) (l : Left F C C') (r : Right F C C') : Prop where
  (rounds : r.1.rounds = l.2.2) (salts : r.1.salts = l.1.salts) (runs : r.1.runs = l.1.runs)
  (sound : Sound X key.2 l.2.1 l.2.2) (copy : Sound X 0 r.1.func l.2.2) (twin : Twin key.2 l.2.1 r.1.func l.2.2) (noted : Runs l.1 l.2.1)
  (secrets : Secrets g key l.2.1 l.2.2 r.2.1 r.2.2) (desks : Desks key l.1 l.2.1 r.1 r.2.1 r.2.2)
/-- The two sides agree on the move `x`, unless it gives two requests one name. -/
def Agree (key : Key) (x : Move' F C C') : Prop := ∀ l r, Rel X g key l r →
  Coupled (fun a b => a.2.1.clash ∨ a.1 = b.1 ∧ Rel X g key a.2 b.2) 1 0 (fixed g (lateLeft Cs cap X key x l)) (fixed g (right Cs cap X key x r))
end Over
open Over

/-- A family of moves on which the two sides agree. -/
def AgreeOn (S : ∀ {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h}, Move' F C C' → Prop) : Prop :=
  ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (cap : ℕ) (X : F.Rules C C') g (key : Key) (ε ε' : ℝ)
    (x : Move' F C C'), Given X ε ε' → S x → Agree Cs cap X g key x
def SimSmall : Prop := AgreeOn fun | .key .. | .fix _ | .draw _ => True | _ => False
def SimTouch : Prop := AgreeOn fun | .read _ | .start .. => True | _ => False
def SimEngine : Prop := AgreeOn fun | .engine _ => True | _ => False
def SimHand : Prop := AgreeOn fun | .hand .. => True | _ => False
def SimLate : Prop := AgreeOn fun | .join .. | .late _ => True | _ => False

end OutsideTables.Run
