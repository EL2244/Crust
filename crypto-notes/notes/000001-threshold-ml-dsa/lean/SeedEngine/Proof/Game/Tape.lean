import SeedEngine.Statement.Simulator
import SeedEngine.Proof.Layouts
import Common.Tools.OracleTable
/-! The oracle with a record of salts, of clashes and of counts, the views that its table holds, and the lucky events. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen]

variable (G) in
/-- The streams of sources and of the link and check, under all names, for each program. -/
abbrev Streams := G.Program → (G.Dg → G.Sets → G.Stream) × (G.Dg → G.Sets → G.Side)

variable (G) in
/-- Calls of the hash, a fresh salt with the lasting values that are stored, the mark that fixes all streams, and a look at the
table. -/
inductive Low
  | hash (z : G.Hash)
  | salt (las : G.Lass)
  | mark (t : Streams G)
  | seen (z : G.Hash)

@[reducible] def Low.Ans : Low G → Type
  | .hash z => Hash.Ans G z
  | .salt _ => G.Dg
  | .mark _ => Unit
  | .seen _ => Prop

variable (G) in
abbrev Tb := Tab (Hash.Ans G)

variable (G) in
structure Tape where
  tab : Tb G
  salts : Set G.Dg
  bad : Prop
  marked : Option (Streams G)
  /-- The names that were hashed before the mark. -/
  early : G.Name → Prop
  (names chains links coins drawn : ℕ)
  /-- The lasting values at the last salt before the name was hashed. -/
  las : G.Name → G.Lass

def Tape.first : Tape G := ⟨fun _ => none, ∅, False, none, fun _ => False, 0, 0, 0, 0, 0, 0⟩

/-- The digests that a call holds. -/
def holds (X : G.Profile) : G.Hash → Set G.Dg
  | .name x => {g | ∃ y, X.parse x = some y ∧ g ∈ y.fields}
  | .chain _ g _ => {g}
  | .coin rid .. => {rid}
  | .link g _ _ h _ => {g, h}

/-- The digest that an answer gives. -/
def gives : (z : G.Hash) → Hash.Ans G z → Option G.Dg
  | .name _, a => some a
  | .chain .., a => some a.1
  | .coin .., _ => none
  | .link .., a => some a.1

/-- The counts after a call. -/
def Tape.tick (s : Tape G) : G.Hash → Tape G
  | .name _ => { s with names := s.names + 1 }
  | .chain .. => { s with chains := s.chains + 1 }
  | .coin .. => { s with coins := s.coins + 1 }
  | .link .. => { s with links := s.links + 1 }

/-- A new answer gives a digest that another call gave, or that this or an earlier call holds. -/
def Clash (X : G.Profile) (T : Tb G) (z : G.Hash) (a : Hash.Ans G z) : Prop :=
  T z = none ∧ ∃ g, gives z a = some g ∧
    ((∃ z' a', T z' = some a' ∧ gives z' a' = some g) ∨ ∃ z', (T z' ≠ none ∨ z' = z) ∧ g ∈ holds X z')

/-- The host. -/
def tape (X : G.Profile) : (c : Low G) → Tape G → PMF (Low.Ans c × Tape G)
  | .hash z, s => (ro (Hash.law G) z s.tab).map fun r => (r.1, { s.tick z with tab := r.2, bad := s.bad ∨ Clash X s.tab z r.1 })
  | .salt l, s => (unif G.Dg).map fun g => (g, { s with
      salts := insert g s.salts, drawn := s.drawn + 1, bad := s.bad ∨ g ∈ s.salts ∨ ∃ z, s.tab z ≠ none ∧ g ∈ holds X z
      las := fun x => if s.tab (.name x) = none then l else s.las x })
  | .mark t, s => .pure ((), if s.marked.isSome then s else { s with marked := some t, early := fun x => s.tab (.name x) ≠ none })
  | .seen z, s => .pure (s.tab z ≠ none, s)

/-- A program over the hash, on the tape. -/
def lift {α : Type} (p : Prog G.Hash (Hash.Ans G) α) : Prog (Low G) Low.Ans α := p.via fun z => call (Low.hash z)

/-- The table holds the calls for the first `n` parts. -/
inductive Grown (T : Tb G) (g : G.Dg) (j : G.H) (part : ℕ → G.K.Λ × G.K.Λ) : ℕ → G.Dg → (ℕ → G.K.Λ) → Prop
  | zero : Grown T g j part 0 g 0
  | succ {i h z} {a : G.Dg × G.K.Λ} : Grown T g j part i h z → T (.link g j (i + 1) h (part i)) = some a →
      Grown T g j part (i + 1) a.1 (update z i a.2)

/-- The table holds all calls that lead from the name `rid` to the view. -/
inductive Leads (X : G.Profile) (T : Tb G) (P : G.Program) (rid : G.Dg) : G.View → Prop
  | base : Leads X T P rid ⟨rid, []⟩
  | step {v : G.View} {e m} {a : G.Dg × G.Coins × G.Tail} {o : G.Expansion} {z} : Leads X T P rid v → v.len < P.last →
      X.read P (v.len + 1) e = some m → T (.chain (v.len + 1) v.now e) = some a →
      (if P.Linked ∧ v.len + 1 = P.tied + 1 then ∃ b, T (.coin rid false (P.keep (v.len + 1) m (.coin false))) = some b ∧
          o = P.expand false b
        else if P.Linked ∧ v.len + 1 = P.tied + 3 then ∃ b, T (.coin rid true (P.keep (v.len + 1) m (.coin true))) = some b ∧
          o = P.expand true b
        else o = 0) →
      (∀ j, if v.len + 1 = P.tied + 4 ∧ j ∈ P.dealers then
        ∃ h, Grown T v.now j ((P.keep (v.len + 1) m).part j) (parts (P.layers j)) h (z j) else z j = 0) →
      Leads X T P rid ⟨v.rid, v.steps ++ [(⟨P.keep (v.len + 1) m, P.coins (v.len + 1) a.2, o, z⟩, a.1)]⟩

/-- The values under a name, for the carried values `car`. -/
def values (t : Streams G) (P : G.Program) (rid : G.Dg) (car : G.Cars) : G.World :=
  ⟨⟨(t P).1 rid, fun s c => (P.reads s c).map fun _ => car s c, car, 0⟩, (t P).2 rid⟩

/-- The values with the lasting values `las`, where these lie in their rings. -/
def lasted (W : G.World) (las : G.Lass) : G.World :=
  ⟨{ W.toHand with las := fun s l => if las s l ∈ (G.kind s).W then las s l else 0 }, W.side⟩

/-- The name `x` has the request `y` and the digest `rid`, and `car` holds the values of its carried wires, as the table and the
streams define them. -/
inductive Carries (X : G.Profile) (T : Tb G) (t : Streams G) : G.Name → G.Request → G.Dg → G.Cars → Prop
  | mk {x y rid car} (x' : ∀ s, G.Car s → G.Name) (y' : ∀ s, G.Car s → G.Request) (car' : ∀ s, G.Car s → G.Cars)
      (v' : ∀ s, G.Car s → G.View) : X.parse x = some y → T (.name x) = some rid →
      (∀ s c, y.prog.reads s c = none → car s c = 0) →
      (∀ s c, (y.prog.reads s c).isSome → Carries X T t (x' s c) (y' s c) (v' s c).rid (car' s c)) →
      (∀ s c, (y.prog.reads s c).isSome → Leads X T (y' s c).prog (v' s c).rid (v' s c) ∧ (v' s c).len = (y' s c).prog.last ∧
        (v' s c).now = (y.source s c).1 ∧ ∃ u, (y' s c).prog.out s (y.source s c).2 = some u ∧
          car s c = (y' s c).prog.wire u.wire none (values t (y' s c).prog (v' s c).rid (car' s c)).toHand
            ((y' s c).prog.replies (v' s c).seen)) →
      Carries X T t x y rid car

/-- In the ring `c` a row, a kept value or an opened value is false, and the tested wires of the check are zero. -/
def Slipped (P : G.Program) (W : G.World) (v : G.Seen) (c : G.Rg) : Prop :=
  ((∃ l, (P.row c none W v l).value ≠ 0) ∨
    (∃ i m, P.when (.level c i m) ≠ 0 ∧ P.reply v (.level c i m) ≠ P.term none W v (.level c i m)) ∨
    ∃ s, P.Folds c ∧ P.reply v (.opened c s) ≠ P.term none W v (.opened c s)) ∧
  ∀ i, ∑ s, P.tested c none W v (some i) s = 0

/-- The list of a dealer proves a false product. -/
def Forged (P : G.Program) (W : G.World) (v : G.Seen) (j : G.H) : Prop :=
  j ∈ P.dealers ∧ ∏ x : List.Vector Bool (P.layers j), P.leaves j none W v x.toList ≠ P.goal j v ∧
    AcceptsAt (P.order j) (P.leaves j none W v) (P.layers j) (P.goal j v) (P.partWire j none W v) ((v.step (P.tied + 4)).z j)

/-- A whole view under a name that was hashed after the mark, with the property `E`. -/
def Tape.Has (X : G.Profile) (s : Tape G) (E : G.Program → G.World → G.Seen → Prop) : Prop :=
  ∃ t x y rid car v, s.marked = some t ∧ ¬ s.early x ∧ Carries X s.tab t x y rid car ∧ Leads X s.tab y.prog rid v ∧
    v.len = y.prog.last ∧ E y.prog (lasted (values t y.prog rid car) (s.las x)) v.seen

/-- The numbers `N_t` and `k_t` of a dealer, from the values of their bits, and `ε_t`. -/
def numN (P : G.Program) (W : G.World) (v : G.Seen) (j : G.H) (t : G.Sums) : ℕ :=
  number (G.modulus t.1).weight fun i => P.leafBit j none W v (.nu t i) ≠ 0
def numK (P : G.Program) (W : G.World) (v : G.Seen) (j : G.H) (t : G.Sums) : ℕ :=
  number (fun i : Fin (G.modulus t.1).kbits => 2 ^ i.val) fun i => P.leafBit j none W v (.quot t i) ≠ 0
def eps (P : G.Program) (W : G.World) (v : G.Seen) (j : G.H) (t : G.Sums) : ℤ :=
  if P.under j t.1 then slack (G.modulus t.1).p (∑ l ∈ P.numbers j, P.hatted v j t l * P.num W.toHand (P.replies v) j l)
    (P.reply v (.note j t) : G.Res t.1).val (numN P W v j t) (numK P W v j t) else 0

/-- The expansion `o` of a coin is lucky on the view `v` on which the coin completed. -/
def Lucky (P : G.Program) (W : G.World) (v : G.Seen) (o : G.Expansion) : Bool → Prop
  | false => P.gap W.toHand (P.replies v) ≠ 0 ∧ ∀ t, ∑ ι, o.1 t ι * P.gap W.toHand (P.replies v) ⟨t.1, ι⟩ +
      ∑ j ∈ P.dealing t.1, (Program.nu j t none W - numN P W v j t) = 0
  | true => ∃ j ∈ P.dealers, eps P W v j ≠ 0 ∧ (∀ l ∈ P.dealers, l < j → eps P W v l = 0) ∧
      ∑ t, o.2 t * (eps P W v j t : ZMod G.star) = 0

/-- The true reply of a place on a view, from all values. -/
def actual (P : G.Program) (W : G.World) (x : G.H → G.Priv) (v : G.Seen) (z : ℕ → G.K.Λ) (y : G.Spot) : Spot.V G y :=
  match P.owner y with
  | some j => P.listed W (x j) v 0 z y
  | none => P.term none W v y

/-- No coin of a level in the view meets a node. -/
def Clear (P : G.Program) (v : G.Seen) : Prop :=
  ∀ c, ∀ i < (P.blocks c).length, P.depth + i + 1 ≤ v.length → ¬ Meets (G.ring c).node ((v.step (P.depth + i + 1)).coins c).2

end SeedEngine.Proof.Game
