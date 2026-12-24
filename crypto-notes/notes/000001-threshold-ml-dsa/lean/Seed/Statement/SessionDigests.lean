import Seed.Statement.Session
/-! # The seed's session with real digests

The game of Seed.Statement.Session, but each digest is an answer of a random oracle with values in Dg: the names of
runs, parts, posts, counted posts, files, echoes, slices and roots. All other oracles are addressed by the run's
digest, and the weights by the digests of the committee's parts. The root hashes the whole table, so the Merkle tree
and its paths are outside. Each kind of input has a label of its own here, and digests are compared within a kind alone.
Signatures, hidden secrets, coins and the chain stay ideal, and adversaries are classical. H refuses a call on a hidden
secret of a known run: one that a call has hashed or named, or in which a process has dealt. The claims are those of
that game, with the term Collide added: two inputs with one digest, or an input for a digest that was named before the
input was hashed. The proof writes a digest with no known input as a point or slice at a free place outside the
committee, so it asks for 2N < |F| and for digests that are shorter than points and slices. Digests of 48 bytes number
2^384, against more than 2^421 points and 2^491 slices. At N = 128, 2^64 calls, 2^40 rounds and 48 bytes, the term is
below 2^-241. -/
noncomputable section
namespace Seed.Session.Real
open Classical Finset Common Seed.Session.Frame
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  (w : Frame p Pr A K G Col k) (Dg : Type)

abbrev τ : Types := { w.τ with
  Run := Dg, PartD := Dg, Id := Dg, Counted := Dg, FileId := Dg, Echoed := Dg, SliceD := Dg, Root := Dg }
abbrev Tab := Table p Dg w.τ.Ct
/-- The inputs of the digest. -/
inductive In
  | run (r : w.τ.Run) | part (x : Option (Part p w.τ)) | id (r : Dg) (i : F) (d : Dealing (F := F) (τ w Dg))
  | counted (r : Dg) (x : F → Option Dg) | fileId (c : Dg) (h : F) (x : File p w.τ)
  | echoed (c : Dg) (x : F → Option Dg) | slice (x : Option (Col → F)) | root (t : Tab w Dg)
structure Draws (Y : Type) where
  hash : In w Dg → Dg
  part : w.τ.Run → F → p.Coin
  blind : w.τ.Run → F → Blind (F := F) w.τ
  key : Dg → V → F → F → w.τ.Key → K
  pad : Dg → (v : V) → F → F → K → p.Pair v
  stream : Dg → F → F → w.τ.Key → Point p w.τ
  weigh : Dg → F → (F → Option Dg) → G
  seed : Dg → U → p.Head → Y
  freshSeed : w.τ.Run → U → Y
  freshTail : w.τ.Run → (v : V) → p.Tail v

inductive Call
  | hash (x : In w Dg) | hashKey (r : Dg) (v : V) (j h : F) (κ : w.τ.Key) | hashPad (r : Dg) (v : V) (j h : F) (κ : K)
  | hashStream (r : Dg) (i j : F) (κ : w.τ.Key) | hashWeigh (r : Dg) (i : F) (d : F → Option Dg)
  | hashSeed (r : Dg) (u : U) (y : p.Head)
  | corrupt (a : P) | erase (π : Pr) (all : Bool) | coins (r : w.τ.Run) (i : F) | memory (π : Pr) | carry (π : Pr)
  | round (π : Pr) (x : Inbox p (τ w Dg)) | fix (t : Tab w Dg) | vote (r : w.τ.Run) (v : V) (j h : F) (c : w.τ.Ct)
  | tail (r : w.τ.Run) (v : V) | testSeed (r : w.τ.Run) (u : U) | testTail (r : w.τ.Run) (v : V)
  | tailPoint (r : w.τ.Run) (j : F) | standing (r : w.τ.Run) (j : F) | bared (π : Pr)
variable {w Dg} (Y) in
abbrev Call.Reply : Call w Dg → Type
  | .hash _ => Dg | .hashKey .. => Option K | .hashPad _ v .. => p.Pair v | .hashStream .. => Option (Point p w.τ)
  | .hashWeigh .. => G | .hashSeed .. => Y | .corrupt _ => Unit | .erase .. => Unit
  | .coins .. => Option (p.Coin × Blind (F := F) w.τ) | .memory _ => Option (Member p (τ w Dg))
  | .carry _ => Option ((v : V) → p.Tail v) | .round .. => Option (Post p (τ w Dg)) | .fix _ => Unit
  | .vote .. => Option K | .tail _ v => Option (p.Tail v) | .testSeed .. => Option Y
  | .testTail _ v => Option (p.Tail v) | .tailPoint .. => Option ((v : V) → p.Tail v)
  | .standing .. => Bool × Bool × Bool × Bool | .bared _ => Bool
abbrev Record := (F → Option (Dealing (F := F) (τ w Dg))) × (F → Option (File p w.τ))
structure State where
  book : w.Book := {}
  asked : Finset (Dg × V × F × F × K) := ∅
  named : Dg → Option w.τ.Run := fun _ => none
  mem : Pr → Member p (τ w Dg) := fun _ => {}
  log : List (Pr × Ctx (S := S) (τ w Dg) × Body p (τ w Dg)) := []
  record : w.τ.Run → Option (Record w Dg) := fun _ => none
  fixed : List (Tab w Dg × Bool) := []

variable {w Dg} [Fintype Pr] (z : Draws w Dg Y) (σ : State w Dg)
/-- The digests of the committee's parts. -/
def cut (s : S) (d : F → Dg) : F → Option Dg := fun j => if j ∈ p.committee s then some (d j) else none
/-- With no listed file the echo is signed under the digest of the counted posts. -/
def plan : Plan p (τ w Dg) := { w.plan with
  run := fun s x => z.hash (.run (s, x)), part := fun x => z.hash (.part x)
  id := fun r i d => z.hash (.id r i d)
  counted := fun r x => z.hash (.counted r x), fileId := fun c h x => z.hash (.fileId c h x)
  echoed := fun c x => if x = fun _ => none then c else z.hash (.echoed c x)
  slice := fun x => z.hash (.slice x), root := fun t => z.hash (.root t) }
/-- Process π with the join list J, which names its coins. -/
def env (π : Pr) (J : Joins (F := F) w.τ) : Env p (τ w Dg) :=
  let r : w.τ.Run := (w.attempt π, J)
  { s := w.attempt π, me := w.point π, own := w.lasting (p.party (w.attempt π) (w.point π)), seed := w.seed (.inl π)
    vk := .inl π, dealCoins := fun _ => (w.coins r (w.point π) · false)
    fileCoins := fun _ => (w.coins r (w.point π) · true)
    part := fun _ => z.part r (w.point π), blind := fun _ => z.blind r (w.point π), key := z.key, pad := z.pad
    stream := z.stream, weigh := fun r i d => z.weigh r i (cut (p := p) (w.attempt π) d) }
def Signed (s : S) (j : F) (b : Body p (τ w Dg)) : Prop := j ∈ p.committee s ∧ (p.party s j ∈ σ.book.corrupt ∨
  ∃ ρ, w.attempt ρ = s ∧ w.point ρ = j ∧ (ρ, .sid s, b) ∈ σ.log)
def Counts (π : Pr) (j : F) (b : Body p (τ w Dg)) : Prop :=
  if (σ.mem π).last = some .join then Signed σ (w.attempt π) j b else ∃ x ∈ (σ.mem π).joins j, ∀ ρ, x.2 = .inl ρ →
    ρ ∈ σ.book.exposed ∨ (w.point ρ = j ∧
      (ρ, context (plan z) (env z π (σ.mem π).joins) (σ.mem π), b) ∈ σ.log)
/-- A post names digests for the committee alone, and a round reads no root. -/
def Parses (s : S) : Body p (τ w Dg) → Prop
  | .deal d => ∀ j ∉ p.committee s, d.1 j = z.hash (.part none)
  | .state x => ∀ j ∉ p.committee s, x j = none
  | .spread (some y) => ∀ j ∉ p.committee s, y.1 j = z.hash (.slice none)
  | .show _ => False
  | _ => True
def out (π : Pr) (x : Inbox p (τ w Dg)) : Out p (τ w Dg) :=
  let x : Inbox p (τ w Dg) := fun j => (x j).filter fun y => Counts z σ π j y.1 ∧ Parses z (w.attempt π) y.1
  let J : Joins (F := F) w.τ := if (σ.mem π).last = some .join then fun j => match x j with
    | some (.join ek vk, _) => if j ∈ p.committee (w.attempt π) then some (ek, vk) else none | _ => none
    else (σ.mem π).joins
  if p.party (w.attempt π) (w.point π) ∉ σ.book.corrupt ∧ (π ∉ σ.book.wiped ∨ (σ.mem π).last = some .gather) then
    round (plan z) (env z π J) (σ.mem π) x else none
/-- The names of runs once r is known: a digest names the first known run that has it. -/
def name (r : w.τ.Run) : Dg → Option w.τ.Run :=
  fun δ => if σ.named δ = none ∧ z.hash (.run r) = δ then some r else σ.named δ
def step (rule : w.Book → w.τ.Run → V → Bool → Prop) : Call w Dg → State w Dg
  | .round π x => match out z σ π x with
    | some (m, y) => { σ with
        mem := Function.update σ.mem π m, log := (π, y.1, y.2.1) :: σ.log
        named := if m.last = some .join then σ.named else name z σ (w.attempt π, m.joins)
        record := fun r => if m.passed ∧ r = (w.attempt π, m.joins) ∧ σ.record r = none then
          some (m.counted, m.files) else σ.record r }
    | none => σ
  | .fix t => if p.T t.s ≤ #{j ∈ p.committee t.s | Signed σ t.s j (.show (z.hash (.root t)))} then { σ with fixed :=
      (t, #{j ∈ p.committee t.s | p.party t.s j ∈ σ.book.corrupt} ≤ p.f t.s) :: σ.fixed } else σ
  | .hash (.run r) => { σ with named := name z σ r }
  | .hashPad r v j h κ => { σ with asked := insert (r, v, j, h, κ) σ.asked }
  | .corrupt a => { σ with book := σ.book.step rule (.corrupt a) }
  | .erase π all => { σ with book := σ.book.step rule (.erase π all) }
  | .vote r v j h c => { σ with book := σ.book.step rule (.vote r v j h c), named := name z σ r }
  | .tail r v => { σ with book := σ.book.step rule (.tail r v) }
  | .testSeed r u => { σ with book := σ.book.step rule (.testSeed r u), named := name z σ r }
  | .testTail r v => { σ with book := σ.book.step rule (.testTail r v) }
  | _ => σ
def HidesStream (δ : Dg) (i j : F) (κ : K) : Prop := ∃ r ∈ σ.named δ, (r.2 i).isSome ∧
  (∃ c, w.dealt r i j = some (c, κ)) ∧ i ∉ w.exposedIn σ.book.exposed r ∧ j ∉ w.exposedIn σ.book.exposed r ∧
  ¬ ∃ π y, w.point π = i ∧ (π, .run δ, .answer y) ∈ σ.log ∧ (y j).isSome
def HidesKey (δ : Dg) (j h : F) (κ : K) : Prop := ∃ r ∈ σ.named δ,
  κ = w.secret r j h ∧ p.party r.1 j ∉ σ.book.corrupt ∧ h ∉ w.exposedIn σ.book.exposed r

/-- Held points and true families, as in Seed.Statement.Session. -/
def heldAt (r : w.τ.Run) (i : F) (d : Dealing (F := F) (τ w Dg)) (j : F) : Option p.Row :=
  ((r.2 j).bind (·.2.getLeft?)).bind fun π => if (w.attempt π, (σ.mem π).joins) = r ∧ w.point π = j then
    ((σ.mem π).held i).bind fun x => if x.1 = d then x.2 else none else none
def family (r : w.τ.Run) (i : F) (d : Dealing (F := F) (τ w Dg)) : ℕ → p.Row := fitted (p := p) r.1 (heldAt σ r i d)
def kept (r : w.τ.Run) (j : F) : Option ((v : V) → p.Tail v) :=
  ((r.2 j).bind (·.2.getLeft?)).bind fun π => if (w.attempt π, (σ.mem π).joins) = r ∧ w.point π = j then
    carry (plan z) (env z π (σ.mem π).joins) (σ.mem π) else none
variable (r : w.τ.Run) (D : Record w Dg)
def truth (i x : F) : p.Row := ((D.1 i).map fun d => at' (p.f r.1) (family σ r i d) x).getD 0
def column (j x : F) : Pairs p :=
  through (w.base.low (p.T r.1) (dom (p := p) r.1 D.1)) (fun i => (truth σ r D i x).1) j
def value (v : V) (j : F) : p.Pad v := (column σ r D j 0 v).1
def trueTable : Tab w Dg :=
  let g := ∑ i ∈ dom (p := p) r.1 D.1, (truth σ r D i 0).2
  { s := r.1, run := z.hash (.run r), dealers := dom (p := p) r.1 D.1, listed := dom (p := p) r.1 D.2, coin := g
    capsule := fun j h => ((D.2 h).bind (· j)).map (·.1)
    entry := fun v j h => if h = 0 then (if j ∈ dom (p := p) r.1 D.1 then
        (value σ r D v j - ((truth σ r D j 0).1 v).1, tag g ((truth σ r D j 0).1 v)) else 0) else
      let o := (((D.2 h).bind (· j)).map (·.2 v)).getD 0
      (o.1, (if j ∈ p.committee r.1 \ dom (p := p) r.1 D.1 then tag g (column σ r D j h v) else 0) - tag g o) }
def derived (r : Dg) (s : S) (v : V) (j h : F) (c : Option w.τ.Ct) : K :=
  z.key r v j h (if h = 0 then w.lasting (p.party s j) else
    (c.map (w.decaps (.inr (p.party s j)))).getD (w.lasting (p.party s j)))
def reply (real : Bool) (σ' : State w Dg) : (x : Call w Dg) → x.Reply Y
  | .hash x => z.hash x
  | .hashKey r v j h κ => if HidesKey σ r j h κ then none else some (z.key r v j h κ)
  | .hashPad r v j h κ => z.pad r v j h κ
  | .hashStream r i j κ => if HidesStream σ r i j κ then none else some (z.stream r i j κ)
  | .hashWeigh r i d => z.weigh r i d
  | .hashSeed r u y => z.seed r u y
  | .corrupt _ => ()
  | .erase .. => ()
  | .coins r i => if i ∈ w.exposedIn σ.book.exposed r then some (z.part r i, z.blind r i) else none
  | .memory π => if π ∈ σ.book.exposed then some (σ.mem π) else none
  | .carry π => if π ∈ σ.book.exposedTail then
      carry (plan z) (env z π (σ.mem π).joins) (σ.mem π) else none
  | .round π x => (out z σ π x).map (·.2)
  | .fix _ => ()
  | .vote r v j h c =>
      if (r, v, j) ∈ σ'.book.votes then some (derived z (z.hash (.run r)) r.1 v j h (some c)) else none
  | .tail r v => (σ.record r).bind fun D => if (r, v) ∈ σ'.book.tails then some (value σ r D v 0).2 else none
  | .testSeed r u => (σ.record r).bind fun D => if (r, u) ∈ σ'.book.seedTests then
      some (if real then z.seed (z.hash (.run r)) u (value σ r D (p.row u) 0).1 else z.freshSeed r u) else none
  | .testTail r v => (σ.record r).bind fun D => if (r, v) ∈ σ'.book.tailTests then
      some (if real then (value σ r D v 0).2 else z.freshTail r v) else none
  | .tailPoint r j => (σ.record r).bind fun D => if j ∈ w.exposedIn σ.book.exposedTail r then
      some fun v => (column σ r D 0 j v).1.2 else none
  | .standing r j => (j ∈ w.exposedIn σ.book.exposedTail r,
      ∃ π ∈ σ.book.cleared, w.attempt π = r.1 ∧ w.point π = j ∧ r.2 j = some (w.keys π), p.party r.1 j ∈ σ.book.corrupt,
      (kept z σ r j).isSome)
  | .bared π => π ∈ σ.book.exposedTail

/-! ## The events of Seed.Statement.Session -/
/-- The table t belongs to the run r, whose record is D. -/
def Of (t : Tab w Dg) : Prop := r.1 = t.s ∧ z.hash (.run r) = t.run ∧ σ.record r = some D
def TwoRecords : Prop := ∃ π π', w.attempt π = w.attempt π' ∧ (σ.mem π).joins = (σ.mem π').joins ∧
  #(w.exposedIn σ.book.exposed (w.attempt π, (σ.mem π).joins)) ≤ p.f (w.attempt π) ∧ (σ.mem π).passed ∧
  (σ.mem π').passed ∧ ((σ.mem π).counted, (σ.mem π).files) ≠ ((σ.mem π').counted, (σ.mem π').files)
def FalseTable : Prop := ∃ t, (t, true) ∈ σ.fixed ∧ ¬ ∃ r D, Of z σ r D t ∧ t = trueTable z σ r D
def FalseCarry : Prop := ∃ π y, carry (plan z) (env z π (σ.mem π).joins) (σ.mem π) = some y ∧
  #(w.exposedIn σ.book.exposed (w.attempt π, (σ.mem π).joins)) ≤ p.f (w.attempt π) ∧
  ¬ ∃ D ∈ σ.record (w.attempt π, (σ.mem π).joins),
    ∀ v, y v = (column σ (w.attempt π, (σ.mem π).joins) D 0 (w.point π) v).1.2
def Bent : Prop := ∃ r i d, ¬ ∃ c, ∀ j y, heldAt σ r i d j = some y → y = at' (p.f r.1) c j
def Few : Prop := 0 < p.c ∧ ∃ t, (t, true) ∈ σ.fixed ∧
  ¬ ∃ r D, Of z σ r D t ∧ p.f t.s < #{j ∈ p.committee t.s | (kept z σ r j).isSome}
def OtherValue : Prop := ∃ t, (t, true) ∈ σ.fixed ∧ ∃ v signers J ks, signers ⊆ p.committee t.s ∧ #signers = p.T t.s ∧
  (∀ j ∈ signers, Table.Passes (τ := τ w Dg) t z.pad v j (J j) (ks j) ∧
    ∀ h ∈ J j, (t.run, v, j, h, ks j h) ∈ σ.asked) ∧
  ¬ ∃ r D, Of z σ r D t ∧ Table.opened (τ := τ w Dg) t z.pad v signers J ks = value σ r D v 0
def NoField : Prop := ∃ t, (t, true) ∈ σ.fixed ∧ ∃ v, ∃ j ∈ p.committee t.s, p.party t.s j ∉ σ.book.corrupt ∧
  let ks h := derived z t.run t.s v j h (t.capsule j h)
  ¬ ∃ r D, Of z σ r D t ∧ ∃ J, Table.Passes (τ := τ w Dg) t z.pad v j J ks ∧
    Table.read (τ := τ w Dg) t z.pad v j J ks = value σ r D v j
/-- The events of the second bound. -/
abbrev Untrue : Prop := FalseTable z σ ∨ FalseCarry z σ ∨ NoField z σ ∨ TwoRecords σ ∨ Bent σ ∨ Few z σ
/-- This event covers corrupt parties too. -/
def FalseField : Prop := ∃ t, (t, true) ∈ σ.fixed ∧ ∃ v, ∃ j ∈ p.committee t.s, ∃ J,
  let ks h := derived z t.run t.s v j h (t.capsule j h)
  Table.Passes (τ := τ w Dg) t z.pad v j J ks ∧
    ¬ ∃ r D, Of z σ r D t ∧ Table.read (τ := τ w Dg) t z.pad v j J ks = value σ r D v j

variable [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G]
  [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg]
instance : Finite (Tab w Dg) := by
  have : Finite ((v : V) → F → F → p.Pair v) := Pi.finite
  exact .of_injective (fun t => (t.s, t.run, t.dealers, t.listed, t.coin, t.capsule, t.entry))
    fun a b h => by cases a; cases b; simp_all
instance : Finite (In w Dg) := by
  have : Finite (Pairs p) := Pi.finite
  have : Finite (File p w.τ) := Pi.finite
  have : Finite (Option (Part p w.τ)) := inferInstance
  have : Finite (Dg × F × Dealing (F := F) (τ w Dg)) := inferInstance
  exact .of_injective (β := w.τ.Run ⊕ Option (Part p w.τ) ⊕ (Dg × F × Dealing (F := F) (τ w Dg)) ⊕
      (Bool × Dg × (F → Option Dg)) ⊕ (Dg × F × File p w.τ) ⊕ Option (Col → F) ⊕ Tab w Dg)
    (fun | .run r => .inl r | .part x => .inr (.inl x) | .id r i d => .inr (.inr (.inl (r, i, d)))
         | .counted r x => .inr (.inr (.inr (.inl (true, r, x))))
         | .echoed c x => .inr (.inr (.inr (.inl (false, c, x))))
         | .fileId c h x => .inr (.inr (.inr (.inr (.inl (c, h, x)))))
         | .slice x => .inr (.inr (.inr (.inr (.inr (.inl x))))) | .root t => .inr (.inr (.inr (.inr (.inr (.inr
               t))))))
    fun a b h => by cases a <;> cases b <;> simp_all
instance : Finite (Draws w Dg Y) := by
  have : Finite (Point p w.τ) := inferInstance
  have : ∀ v, Finite (K → p.Pair v) := fun _ => inferInstance
  have : ∀ v, Finite (F → F → K → p.Pair v) := fun _ => inferInstance
  have : Finite ((v : V) → F → F → K → p.Pair v) := Pi.finite
  have : Finite ((v : V) → p.Tail v) := Pi.finite
  have : Finite (w.τ.Key → K) := Pi.finite
  have : Finite (w.τ.Key → Point p w.τ) := Pi.finite
  have : Finite (In w Dg → Dg) := Pi.finite
  have : Finite (Dg → V → F → F → w.τ.Key → K) := inferInstance
  have : Finite (Dg → F → F → w.τ.Key → Point p w.τ) := inferInstance
  have : Finite (Dg → F → (F → Option Dg) → G) := inferInstance
  have : Finite (Dg → (v : V) → F → F → K → p.Pair v) := Pi.finite
  have : Finite (w.τ.Run → (v : V) → p.Tail v) := Pi.finite
  have : Finite (w.τ.Run → F → Blind (F := F) w.τ) := inferInstance
  have : Finite (w.τ.Run → F → p.Coin) := inferInstance
  have : Finite ((Dg → U → p.Head → Y) × (w.τ.Run → U → Y) × (w.τ.Run → (v : V) → p.Tail v)) := inferInstance
  exact .of_injective (fun z => (z.hash, z.part, z.blind, z.key, z.pad, z.stream, z.weigh, z.seed, z.freshSeed,
    z.freshTail)) fun a b h => by cases a; cases b; simp_all
instance : Fintype (Draws w Dg Y) := .ofFinite _
instance : Nonempty (Draws w Dg Y) := ⟨⟨fun _ => choice ‹_›, 0, 0, fun _ _ _ _ _ => choice ‹_›, fun _ _ _ _ _ => 0, 0,
  fun _ _ _ => choice ‹_›, fun _ _ _ => choice ‹_›, fun _ _ => choice ‹_›, 0⟩⟩
def play (rule : w.Book → w.τ.Run → V → Bool → Prop) (real : Bool) (𝒜 : Prog (Call w Dg) (Call.Reply Y) α)
    (E : α → Draws w Dg Y → State w Dg → Prop) : ℝ :=
  chance (fun z x σ => (reply z σ real (step z σ rule x) x, step z σ rule x)) {} 𝒜 E

variable (Dg) in
/-- The term Collide for q calls in all and c rounds: at the committee's places, which alone are read, a call hashes or
names N + 2 digests at most, and a round fewer than 9 (N + 1)^2. -/
def collide (N q c : ℕ) : ℝ := ((N + 2) * q + 9 * (N + 1) ^ 2 * c + 2) ^ 2 / Fintype.card Dg
variable (w Dg) in
/-- The claims of the session with real digests. q bounds all calls and c the rounds. -/
def Claim (Y : Type) [Fintype Y] [Nonempty Y] : Prop := ∀ N B ε η, w.Ok N B ε η → 2 * N < Fintype.card F →
  Fintype.card Dg ≤ Fintype.card (Point p w.τ) → Fintype.card Dg ≤ Fintype.card (Col → F) →
  (∀ rule real (𝒜 : Prog (Call w Dg) (Call.Reply Y) Unit) (q c n l : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .round ..) c → 𝒜.Calls (· matches .hashPad ..) n → 𝒜.Calls (· matches .hashWeigh ..) l →
      play rule real 𝒜 (fun _ _ σ => TwoRecords σ) ≤ collide Dg N q c ∧
      play rule real 𝒜 (fun _ z σ => Untrue z σ) ≤
        split (Pr := Pr) N B η l + collide Dg N q c ∧
      play rule real 𝒜 (fun _ z σ => OtherValue z σ) ≤
        (n + Fintype.card Pr * Fintype.card V * N ^ 2) * ε + split (Pr := Pr) N B η l + collide Dg N q c ∧
      play rule real 𝒜 (fun _ z σ => FalseField z σ) ≤
        Fintype.card Pr * Fintype.card V * N ^ 2 * ε + split (Pr := Pr) N B η l + collide Dg N q c) ∧
  ∀ (𝒜 : Prog (Call w Dg) (Call.Reply Y) Bool) (q c n l m : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .round ..) c → 𝒜.Calls (· matches .hashPad ..) n → 𝒜.Calls (· matches .hashWeigh ..) l →
    𝒜.Calls (· matches .hashSeed ..) m →
      |play Safe true 𝒜 (fun b _ _ => b = true) - play Safe false 𝒜 (fun b _ _ => b = true)| ≤
        n / Fintype.card K + m / Fintype.card F ^ p.a + split (Pr := Pr) N B η l + 2 * collide Dg N q c
end Seed.Session.Real
