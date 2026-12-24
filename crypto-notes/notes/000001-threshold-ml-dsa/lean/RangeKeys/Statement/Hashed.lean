import RangeKeys.Statement.ListsQuantum
/-! # Range keys: sessions and lists named by digests

In `RangeKeys.Statement.Lists` a name fixes its list as a value, and the reductions read the list off a called name. Here names
are digests of 64 bytes, as in the specification. The name of a session is the hash of the digest of its list, its terms and further
bytes, and the two hashes of lots take that name. A vouch holds the hash of the list, the key and the terms. The adversary calls both
hashes, and wins also if two sessions get one name.

The reduction (`toNamed`) inverts no hash. It needs only the corrupt places of a name's list, which take `N` bits. So it answers
the hashes of lists and of sessions itself, by digests whose first part `r` is uniform and whose other `N` bits are `F r` plus the
corrupt places, for random functions `F` of its own. From any digest it then reads these places back, also in superposition.
The price is that of two inputs of one hash with one first part, which has `512 - N` bits.

The bound under the rules on oracles is a mean over `F` of concave lifts of signed sums. Each sum bounds a chance, so no root
clips it. The bounds with numbers end at solvers that first draw `F` (`drawn`), as two tables of at least `2^384` entries.
`RangeKeys.Statement.HashedLazy` names a forger that reads `F` on demand, shows that its solvers have the same advantages, and gives
the bound under the rules with no mean. All other limits of `RangeKeys.Statement.Lists` stay:
ideal channels, identities honest or not from the start, sound lists at the verifier, one size and one shape. The inputs of
the two hashes are compared as values, and so are the decisions (deal, plan and request) inside a session and the digests of a nonce's lots, which the
specification hashes into one. On bytes, the
reduction finds the corrupt places of a list by looking up its `N` keys among the honest ones, also in superposition. The honest
keys must be distinct, and no term prices two equal ones. Tables over names and lists stand for short lists of the entries set, and
counts over names for a counter. The numbering of names, the cut of a digest, the code, the vouch string and the sampler are free
here, and the claims bear on those that are cheap both ways. `RangeKeys.Statement.HashedPlain` names such encodings and restates
the bounds at them. The count `t` holds the making of all identity keys of the pool
at each move: with `2^20` identities, `w = 2002` and `2^64` moves it passes `2^95.9` before any call of the adversary. The factor `2^N` in
the price comes from the way in which this proof shows places, and no attack that meets it is shown. Shapes are in
`RangeKeys.Statement.HashedShapes`, the claims under a root in `RangeKeys.Statement.HashedRoot`, the step from a hold to `N - 2f` approvals
in `RangeKeys.Statement.HashedMessage`, and runs and controls in `RangeKeys.Witness.HashedStatement`. -/
noncomputable section
namespace RangeKeys.Hashed
open Common ShortLived RangeKeys.Lists Classical Finset Function
open scoped BigOperators

/-- The number of honest identities, the most sessions that are opened, the numbering of names, the string of a vouch for a
digest of a list, a key and terms, and a code for the records that the steps keep, which never leave the game. -/
structure Book (G : Setting) where
  (n most : ℕ) (index : Dig ≃ Fin G.U) (str : Dig → PK → Bytes → Bytes)
  (code : (Party G → Option (Fin G.N)) × Bytes × Bytes → Bytes)
variable {G : Setting} {B : Book G} {X : Full.Dealing G} {α : Type}
/-- A list gives each place an honest identity or none, and holds bytes for all else. -/
abbrev Members (B : Book G) := (Party G → Option (Fin B.n)) × Bytes
def Members.bad (L : Members B) : Finset (Party G) := {i | L.1 i = none}
def Members.Sound (L : Members B) : Prop := #L.bad ≤ G.f ∧ ∀ i j x, L.1 i = some x → L.1 j = some x → i = j
/-- A list, the terms, and further bytes (shape and lives). The hash of sessions takes the digest of the list in its place. -/
abbrev Start (B : Book G) := Members B × Bytes × Bytes
/-- The steps of a session know its name and its corrupt places. -/
def Book.mark (B : Book G) (κ : Fin G.U) (S : Finset (Party G)) : (Party G → Option (Fin G.N)) × Bytes × Bytes :=
  (fun i => if i ∈ S then none else some i, List.ofFn (B.index.symm κ), [])
/-- The pool for these steps, in which the name `κ` has the corrupt places `D κ`. -/
abbrev pool (B : Book G) (D : Fin G.U → Finset (Party G)) : Pool (bare G) :=
  ⟨G.N, B.most, fun κ => B.mark κ (D κ), fun L pk => pk.encode ++ B.code L⟩
abbrev Inner (B : Book G) := Listing (pool B fun _ => ∅)
abbrev Book.inner (B : Book G) (κ : Fin G.U) (S : Finset (Party G)) : Inner B := B.mark κ S
abbrev Steps (B : Book G) (X : Full.Dealing G) (κ : Fin G.U) (S : Finset (Party G)) :=
  Turn (B.inner κ S).on (dealing (bareDealing X) (B.inner κ S))
/-- The two hashes of names. The hash of lists also takes the bytes of lists of other sizes. -/
inductive Name (B : Book G) | session (x : Dig × Bytes × Bytes) | list (x : Members B ⊕ Bytes)
/-- Calls of the five hashes, the opening of a session, a request in a session, the vouch of place `i` in a session, a vouch of
an honest identity for a list that is not sound or has another size, and a signature on a string that is no vouch. -/
inductive Move (B : Book G) (X : Full.Dealing G)
  | hash (x : Bytes) | commit (e : Label (bare G)) (op : Op) | draw (e : Label (bare G)) (σ : Op) | name (x : Name B)
  | «open» (x : Start B) | turn (κ : Fin G.U) (S : Finset (Party G)) (t : Steps B X κ S)
  | vouch (κ : Fin G.U) (i : Party G) (pk : PK) | other (j : Fin B.n) (x : Members B ⊕ Bytes) (pk : PK) (terms : Bytes)
  | sign (j : Fin B.n) (m : Bytes)
abbrev Move.Reply : Move B X → Type
  | hash _ => Out | commit .. => Dig × Cover (bare G) | draw .. => X.Bits × Op | name _ => Dig | «open» _ => Unit
  | turn κ _ t => Option (t.move κ).Reply | vouch .. | other .. | sign .. => Option G.Γ.Sig
def Move.isHash : Move B X → Bool | hash _ | commit .. | draw .. | name _ => true | _ => false
/-- A record of a signed vouch: the identity, the input and the value of the hash of lists, the key, the terms, and the
session and place if a session made it. -/
structure Entry (B : Book G) where
  (j : Fin B.n) (x : Members B ⊕ Bytes) (lid : Dig) (pk : PK) (terms : Bytes) (origin : Option (Fin G.U × Party G))
/-- The opened sessions and the signed vouches, which no step reads. -/
structure Front (B : Book G) where (opened : Fin G.U → Option (Start B)) (signed : List (Entry B))
def Front.begin (u : Front B) (κ : Fin G.U) (x : Start B) : Front B :=
  if u.opened κ = none ∧ x.1.Sound ∧ #{k | u.opened k ≠ none} < B.most then { u with opened := update u.opened κ (some x) } else u
/-- With the states of the steps, the indexes at which a hold was tested and met, and a flag for two sessions with one name. -/
structure State (B : Book G) extends Front B where
  (steps : (L : Inner B) → Full.State L.on) (passed : Set (Fin G.U × ℕ)) (clash : Prop)
def State.empty : State B := ⟨⟨fun _ => none, []⟩, fun _ => (.empty, ∅), ∅, False⟩
abbrev Point (B : Book G) (X : Full.Dealing G) := Full.Point (bare G) (bareDealing X) ⊕ Name B
abbrev Point.Ans : Point B X → Type := Two Full.Point.Ans fun _ => Dig
def Point.law : (z : Point B X) → PMF z.Ans | .inl z => z.law | .inr _ => unif Dig
abbrev Code (B : Book G) (X : Full.Dealing G) := Prog (Point B X) Point.Ans
/-- The challenger's calls: oracles, and signatures under identity keys. -/
abbrev Below (B : Book G) (X : Full.Dealing G) : Point B X ⊕ Fin B.n × Bytes → Type := Two Point.Ans fun _ => Option G.Γ.Sig
abbrev Upper (B : Book G) (X : Full.Dealing G) := Prog _ (Below B X)
def lots (p : Full.Code (bare G) (bareDealing X) α) : Upper B X α := p.via fun z => call (Sum.inl (Sum.inl z))
def named (x : Name B) : Upper B X Dig := call (Sum.inl (Sum.inr x))
/-- A vouch is signed and noted, by a hash of lists `h` and a signer `sg`. -/
def signs {Q : Type} {R : Q → Type} (h : Members B ⊕ Bytes → Prog Q R Dig) (sg : Fin B.n → Bytes → Prog Q R (Option G.Γ.Sig))
    (u : Front B) (j : Fin B.n) (x : Members B ⊕ Bytes) (pk : PK) (terms : Bytes) (origin : Option (Fin G.U × Party G)) :
    Prog Q R (Option G.Γ.Sig × Front B) := do
  let d ← h x; (·, { u with signed := ⟨j, x, d, pk, terms, origin⟩ :: u.signed }) <$> sg j (B.str d pk terms)
def Foreign (x : Members B ⊕ Bytes) : Prop := ∀ L, x = .inl L → ¬ L.Sound
def Free (B : Book G) (m : Bytes) : Prop := ∀ d pk terms, m ≠ B.str d pk terms
def host (a : Rho × Mat) : (x : Move B X) → State B → Upper B X (x.Reply × State B)
  | .hash x, s => (·, s) <$> lots (Full.read (.h x))
  | .commit e op, s => (·, s) <$> lots (Full.read (.g e op))
  | .draw e σ, s => (·, s) <$> lots (Full.read (.draw e σ))
  | .name x, s => (·, s) <$> named x
  | .open x, s => do
    let κ := B.index (← named (.session (← named (.list (.inl x.1)), x.2)))
    pure ((), { s with toFront := s.begin κ x, clash := s.clash ∨ ∃ x' ∈ s.opened κ, x' ≠ x })
  | .turn κ S t, s => let L := B.inner κ S
      if (s.opened κ).map (·.1.bad) = some S then (fun y => (some y.1, { s with
          steps := update s.steps L y.2, passed := s.passed ∪ {x | x.1 = κ ∧ t.Passes (s.steps L).1 κ x.2} })) <$>
        lots ((Full.host a (fun _ => ()) (t.move κ) (s.steps L)).via (common L))
      else pure (none, s)
  | .vouch κ i pk, s => match (s.opened κ).bind fun x => (x.1.1 i).map (x, ·) with
    | some (x, j) => let L := B.inner κ x.1.bad
        if (i, pk.encode ++ B.code L) ∈ (s.steps L).1.vouched then (fun y => (y.1, { s with toFront := y.2 })) <$>
          signs (fun y => named (.list y)) (fun j m => call (Sum.inr (j, m))) s.toFront j (.inl x.1) pk x.2.1 (some (κ, i))
        else pure (none, s)
    | none => pure (none, s)
  | .other j x pk terms, s => if Foreign x then (fun y => (y.1, { s with toFront := y.2 })) <$>
        signs (fun y => named (.list y)) (fun j m => call (Sum.inr (j, m))) s.toFront j x pk terms none
      else pure (none, s)
  | .sign j m, s => if Free B m then (·, s) <$> call (Sum.inr (j, m)) else pure (none, s)
/-- A list, terms, a card against them, a formatted message and signatures. -/
structure Forgery (B : Book G) where
  (L : Members B) (terms : Bytes) (pk : PK) (who : Fin G.D ↪ Party G) (vouches : Fin G.D → G.Γ.Sig) (msg : Bytes) (sigs : List Sig)
abbrev Adversary (B : Book G) (X : Full.Dealing G) := (Rho × Mat) × (Fin B.n → G.Γ.PK) → Prog (Move B X) Move.Reply (Forgery B)
/-- The verifier's tests, with the digest `d` of the list. Vouches of corrupt places pass untested. -/
def passes (a : Rho × Mat) (pub : Fin B.n → G.Γ.PK) (f : Forgery B) (d : Dig) : P Prop := do
  let card ← each G.D fun i => (f.L.1 (f.who i)).elim (pure True) fun j => G.Γ.verify (pub j) (B.str d f.pk f.terms) (f.vouches i)
  let ok ← f.sigs.mapM (accepts call 55 f.pk f.msg)
  pure (f.L.Sound ∧ (∀ i, card i) ∧ (f.pk.rho = a.1 → f.pk.A = a.2) ∧ f.sigs.Nodup ∧ ∀ b ∈ ok, b)
def onH (p : P α) : Code B X α := p.via fun x => call (Sum.inl (Full.Point.h x))
def below (sk : Fin B.n → G.Γ.SK) : (y : Point B X ⊕ Fin B.n × Bytes) → Code B X (Below B X y)
  | .inl z => call z | .inr y => onH (G.Γ.sign (sk y.1) y.2)
/-- The indexes at which a hold was met in a session on this list and these terms, with a request on the message under the key. -/
def State.held (s : State B) (a : Rho × Mat) (f : Forgery B) : Finset (Fin G.U × ℕ) :=
  {y ∈ univ ×ˢ range G.L | y ∈ s.passed ∧ ∃ κ more, s.opened κ = some (f.L, f.terms, more) ∧
    y ∈ (s.steps (B.inner κ f.L.bad)).1.heldOn a f.pk f.msg}
/-- The adversary wins with more valid signatures than held requests, or with two sessions under one name. -/
def game (𝒜 : Adversary B X) : Code B X Prop := do
  let a ← sample (unif (Rho × Mat)); let k ← each B.n fun _ => onH G.Γ.keygen
  let y ← ((𝒜 (a, fun j => (k j).1)).serve (host a) .empty).via (below fun j => (k j).2)
  let d : Dig ← call (Sum.inr (Name.list (.inl y.1.L)))
  let ok ← onH (passes a (fun j => (k j).1) y.1 d)
  pure ((ok ∧ #(y.2.held a y.1) < y.1.sigs.length) ∨ y.2.clash)
def chance (𝒜 : Adversary B X) : ℝ := (lazy Point.law (game 𝒜) (fun _ => none) True).toReal

/-! ## A forged vouch -/
/-- The identity key `j` is the challenge. The output is its vouch in the card. -/
def toEuf (𝒜 : Adversary B X) (j : Fin B.n) : G.Γ.Forger (Bytes × G.Γ.Sig) := fun pk => aside Point.law do
  let route : (z : Point B X) → Prog ((Bytes ⊕ Bytes) ⊕ _) (Two (Two (fun _ => Out) fun _ => Option G.Γ.Sig) Point.Ans) z.Ans
    | .inl (.h x) => call (Sum.inl (Sum.inl x)) | z => call (Sum.inr z)
  let a ← sample (unif (Rho × Mat)); let k ← (each B.n fun _ => onH G.Γ.keygen).via route
  let y ← ((𝒜 (a, update (fun i => (k i).1) j pk)).serve (host a) .empty).via fun
    | .inr (i, m) => if i = j then call (Sum.inl (Sum.inr m)) else (onH (G.Γ.sign (k i).2 m)).via route
    | .inl z => route z
  let d : Dig ← route (.inr (.list (.inl y.1.L)))
  pure (B.str d y.1.pk y.1.terms, y.1.vouches (if e : ∃ i, y.1.L.1 (y.1.who i) = some j then e.choose else 0))
def forged (𝒜 : Adversary B X) : ℝ := ∑ j, G.Γ.euf World.rom.env (toEuf 𝒜 j)

/-! ## The forger for names that fix their corrupt places -/
/-- One bit for each place. -/
abbrev Bits (G : Setting) := Party G → ZMod 2
def bitsOf (S : Finset (Party G)) : Bits G := fun i => if i ∈ S then 1 else 0
/-- A digest as a first part with `M = 2^(512 - N)` values and `N` bits. -/
structure Cut (G : Setting) where (M : ℕ) (parts : Dig ≃ Fin M × Bits G)
instance (c : Cut G) : Nonempty (Fin c.M) := ⟨(c.parts 0).1⟩
/-- The digest with the first part `r` that shows the places `S` to the holder of `f`, and the places that a digest shows. -/
def Cut.hide (c : Cut G) (f : Fin c.M → Bits G) (S : Finset (Party G)) (r : Fin c.M) : Dig := c.parts.symm (r, f r + bitsOf S)
def Cut.show (c : Cut G) (f : Fin c.M → Bits G) (d : Dig) : Finset (Party G) := let y := c.parts d; {i | (y.2 - f y.1) i = 1}
/-- One function for the digests of lists and one for the names of sessions. -/
abbrev Pads (c : Cut G) := (Fin c.M → Bits G) × (Fin c.M → Bits G)
variable (c : Cut G) (F : Pads c)
def places (B : Book G) (κ : Fin G.U) : Finset (Party G) := c.show F.2 (B.index.symm κ)
/-- Its own oracle gives the first part of each digest. -/
abbrev Own (B : Book G) := Name B
abbrev Own.Ans : Own B → Type := fun _ => Fin c.M
def Own.law : (z : Own B) → PMF (Own.Ans c z) := fun _ => unif (Fin c.M)
/-- The digest at the point `x` with the first part `r`. -/
def digestAt : Name B → Fin c.M → Dig
  | .session x => c.hide F.2 (c.show F.1 x.1) | .list x => c.hide F.1 (x.elim Members.bad fun _ => ∅)
abbrev shown (B : Book G) := pool B (places c F B)
abbrev Lower (B : Book G) (X : Full.Dealing G) :=
  Prog (Lists.Move (shown c F B) (bareDealing X) ⊕ Own B) (Two Lists.Move.Reply (Own.Ans c))
def send (x : Lists.Move (shown c F B) (bareDealing X)) : Lower c F B X x.Reply := call (Sum.inl x)
def answer (x : Name B) : Lower c F B X Dig := digestAt c F x <$> call (Sum.inr x)
def lowH (p : P α) : Lower c F B X α := p.via fun x => send c F (.hash x)
/-- It passes requests on, asks the game below whether a place has vouched, and signs with the identity keys `sk`. -/
def plays (sk : Fin B.n → G.Γ.SK) : (x : Move B X) → Front B → Lower c F B X (x.Reply × Front B)
  | .hash x, u => (·, u) <$> send c F (.hash x)
  | .commit e op, u => (·, u) <$> send c F (.commit e op)
  | .draw e σ, u => (·, u) <$> send c F (.draw e σ)
  | .name x, u => (·, u) <$> answer c F x
  | .open x, u => do
    let κ := B.index (← answer c F (.session (← answer c F (.list (.inl x.1)), x.2)))
    if x.1.Sound then (·, u.begin κ x) <$> send c F (.open κ (B.mark κ x.1.bad)) else pure ((), u)
  | .turn κ S t, u => (·, u) <$> send c F (.turn (B.mark κ S) κ t)
  | .vouch κ i pk, u => match (u.opened κ).bind fun x => (x.1.1 i).map (x, ·) with
    | some (x, j) => do
      if (← send c F (.sign i (pk.encode ++ B.code (B.mark κ x.1.bad)))).isSome then
        signs (fun y => answer c F (.list y)) (fun j m => lowH c F (G.Γ.sign (sk j) m)) u j (.inl x.1) pk x.2.1 (some (κ, i))
      else pure (none, u)
    | none => pure (none, u)
  | .other j x pk terms, u => if Foreign x then
        signs (fun y => answer c F (.list y)) (fun j m => lowH c F (G.Γ.sign (sk j) m)) u j x pk terms none
      else pure (none, u)
  | .sign j m, u => if Free B m then (·, u) <$> lowH c F (G.Γ.sign (sk j) m) else pure (none, u)
/-- The record is a vouch for the forged key, in a session on the forged list and terms, at a place that the next forger does
not play itself. -/
def Front.Fits (u : Front B) (f : Forgery B) (e : Entry B) : Prop := ∃ κ i more, e.origin = some (κ, i) ∧
  u.opened κ = some (f.L, f.terms, more) ∧ ¬ (B.inner κ f.L.bad).Filled i ∧ e.pk.encode = f.pk.encode
/-- The session of the first such record. -/
def Front.target (u : Front B) (f : Forgery B) : Fin G.U :=
  ((u.signed.find? (u.Fits f ·)).bind (·.origin)).elim (B.index 0) (·.1)
/-- The forger in the game of `RangeKeys.Statement.Lists`, in which each session has a list of its own. It holds all identity keys. -/
def toNamed (𝒜 : Adversary B X) : Lists.Adversary (shown c F B) (bareDealing X) := fun i => aside (Own.law c) do
  let k ← each B.n fun _ => lowH c F G.Γ.keygen
  let y ← (𝒜 (i.1, fun j => (k j).1)).serve (plays c F fun j => (k j).2) ⟨fun _ => none, []⟩
  pure ⟨B.mark (y.2.target y.1) y.1.L.bad, y.1.pk, y.1.who, fun _ => (), y.1.msg, y.1.sigs⟩

/-! ## The claims -/
/-- `C` is any set of `f` places, listed by `E`, which the forgers alone read. A vouch names its digest, key and terms. -/
structure Book.Fit (B : Book G) (E : Fin G.f ↪ Party G) (w : ℕ) : Prop where
  base : G.Fit E w
  full : #G.C = G.f
  names : ∀ d pk terms d' pk' terms', B.str d pk terms = B.str d' pk' terms' → d = d' ∧ pk.encode = pk'.encode ∧ terms = terms'
  code : Injective B.code
def Asks (𝒜 : Adversary B X) (n m : ℕ) : Prop := Sends Move.isHash 𝒜 n ∧ ∀ i, Leaves (·.sigs.length ≤ m) (𝒜 i)
/-- The calls of `H` that `toNamed` adds, with the making of identity keys counted at each move. -/
def Book.added (B : Book G) (w n : ℕ) : ℕ := (B.n + 1) * w * (n + 2)
/-- The gains from two inputs with one digest, and from two inputs of one hash with one first part. -/
def price (v : Rules) (n : ℕ) : ℝ := v.collide 1 (2 * (n + 2)) (1 / 2 ^ 512) + 2 * v.factor 1 (n + 2) c.M
variable (E : Fin G.f ↪ Party G)
/-- The forgers in the full game with a fixed corrupt set and in the first game. -/
abbrev toFixed (𝒜 : Adversary B X) := toFull (G := bare G) E (toNamed c F 𝒜)
abbrev toStart (𝒜 : Adversary B X) := toFirst (G := bare G) E (toNamed c F 𝒜)
/-- **Digests in place of names do not help**, beyond a forged vouch and the price. -/
def Reduces : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w →
  ∀ (𝒜 : Adversary B X) n m (v : Rules), Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 →
  chance 𝒜 ≤ forged 𝒜 + price c v n + (𝔼 F, Full.chance (toFixed c F E 𝒜) InSession) ∧ ∀ F,
    (shown c F B).Fit E 0 ∧ Lists.Asks (toNamed c F 𝒜) (n + 2) m ∧
    (v.under (max · 1) (B.added w n)).Bounds Lists.Move.isHash (toNamed c F 𝒜)
/-- The bound of `Lists.bound` with no term for identity keys, at `toNamed`. -/
def rest (𝒜 : Adversary B X) (W : Widths) (eS μ : ℝ) (w n m : ℕ) (v : Rules) : ℝ :=
  let v' := (v.under (max · 1) (B.added w n)).under id ((shown c F B).added 0 (n + 2))
  liftFew v' 0 0 (innerFew (G := bare (bare G)) E (toStart c F E 𝒜) B.most W eS μ 0 (sent G (n + 2)) m v')
/-- **Unforgeability with digests**, under the rules on oracles, which classical and quantum adversaries meet. -/
def Unforgeable : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → X.Fit → ∀ W eS μ,
  G.signer.Fit W eS μ → ∀ (𝒜 : Adversary B X) n m (v : Rules), Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 →
  chance 𝒜 ≤ forged 𝒜 + price c v n + 𝔼 F, rest c F E 𝒜 W eS μ w n m v
/-- A bound on the calls of hashes that the reductions add. -/
def Book.more (B : Book G) (w n m : ℕ) : ℕ :=
  2 * (B.added w n + ((G.N + 4) * G.Λ + 3 * G.N + 4) * (n + 4)) + (bare G).extra 0 (sent G (n + 2)) m
omit F in
/-- The solver that draws the two functions and then runs the solver for them. -/
def drawn {β : Type} (S : Pads c → P β) : P β := sample (unif (Pads c)) >>= S
omit F in
/-- MSIS if two signatures may be output. -/
def msisTerm (𝒜 : Adversary B X) (m : ℕ) : ℝ :=
  if m ≤ 1 then 0 else World.rom.msis65 fun a => drawn c fun F => toMsis (toStart c F E 𝒜) a
omit F in
/-- This term, and ML-DSA-65's own MLWE and SelfTargetMSIS (two calls of `H`) for each opened session, with factors. -/
def lattice (𝒜 : Adversary B X) (m : ℕ) (W : Widths) (x y : ℝ) : ℝ := x * msisTerm c E 𝒜 m + y * ∑ j ∈ range B.most,
  (max 0 (World.rom.mlwe65 fun a b => drawn c fun F => toKey W (toRank (G := bare (bare G)) E (toStart c F E 𝒜) j) a b) +
    World.rom.stmsis65 fun a b => drawn c fun F => toSis W (toRank (G := bare (bare G)) E (toStart c F E 𝒜) j) a b)
/-- **With numbers**, for classical adversaries with `k` calls of the five hashes, up to `2^40` opened sessions and `2^130` calls `t` in
all, with the adversary's counted twice. At `t = 2^130` the price of names is `2^-226` for 25 places and `2^-123` for 128. -/
def AtRows : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → X.Fit → ∀ row, G.OnRow row →
  B.most ≤ 2 ^ 40 → ∀ (𝒜 : Adversary B X) (k n m t : ℕ), Asks 𝒜 n m → (∀ i, Law.Calls Move.isHash (𝒜 i) k) →
  2 * k + B.more w n m ≤ t → t ≤ 2 ^ 130 →
  chance 𝒜 ≤ forged 𝒜 + lattice c E 𝒜 m row.widths 1 1.004 + (1 / 2 ^ 249 + t ^ 2 * 2 ^ G.N / 2 ^ 511)
/-- **With numbers, against quantum adversaries**, at the classical shadow. The price of names is cubic in the calls: for 25
places `2^-97` at `t = 2^128`, and for 128 places `2^-90` at `t = 2^96` and over 1 from `t = 2^126`. By estimate, a search among challenges makes the bound void at each size once `most d k` nears `2^225`. -/
def AtRowsQuantum : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (c : Cut G) E w, B.Fit E w → X.Fit → ∀ row,
  G.OnRow row → B.most ≤ 2 ^ 40 →
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move B X) Move.Reply (Forgery B)) (k d h n m t : ℕ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m → k + h + B.more w n m ≤ t → d ≤ k → t ≤ 2 ^ 256 →
  chance 𝒜.shadow ≤ forged 𝒜.shadow + lattice c E 𝒜.shadow m row.widths 1.001 1.007 +
    (t ^ 3 / 2 ^ 503 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 269 + t ^ 3 * 2 ^ G.N / 2 ^ 506 + t ^ 3 / 2 ^ 508)
/-- The premises on names can be met, with `2^512` names and a vouch that is a prefix, the digest, the key and the terms. -/
def Met : Prop := ∀ (G : Setting) E w, G.Fit E w → #G.C = G.f → G.U = 2 ^ 512 → ∀ (n most : ℕ) (pre : Bytes),
  (∃ index code, (⟨n, most, index, fun d pk terms => pre ++ List.ofFn d ++ pk.encode ++ terms, code⟩ : Book G).Fit E w) ∧
    ∃ c : Cut G, c.M = 2 ^ (512 - G.N)
end RangeKeys.Hashed
