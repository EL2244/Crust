import Seed.Statement.PhaseKem
/-! # The keys phase with a real KEM and real digests

The game of Seed.Statement.PhaseKem, but each digest is an answer of a random oracle with values in Hs: the names of
runs, parts, dealings, counted dealings, slices, slices read and squares. Streams and weights are addressed by the
run's digest, and the weights by the digests of the committee's parts. Signatures and the chain stay ideal, adversaries
are classical, and the oracles are the phase's own.

The layout departs from the specification, and Collide is counted for this one. Slices have a label of their own, and
the input slice none stands for bytes that do not unpack. Dealings alone have a digest: an ideal signature binds a
post's context and body, and the digest of the slices read hashes the N lists of N digests. A batch's name is the pair
(b, X) itself, and the oracles on seeds are addressed by names and runs themselves. The root is any function of squares,
digits and opened list, so no claim binds a leaf to it. Both lists have one set of columns, so the labels exist for a
list of 33 columns or more, where step 9 has 29 for one key, and no slice counts as junk.

toObjects turns an adversary into one of Seed.Statement.PhaseKem. It reads a digest back by the inputs hashed so far,
and writes one with no known input as a label at a free place outside the committee. It makes one call a call at most,
and draws its tables whole; Seed.Statement.LazyPhaseDigests shows that its answers read few cells. The games differ by
the term Collide: two inputs with one digest, or an input for a digest that was named before the input was hashed.
Such places and labels exist if 2N < |F| and digests are no longer than points and slices. At N = 128, 2^64 calls,
2^40 rounds and 48 bytes, the term is below 2^-227. -/
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] (kem : Kem Sd Cn EK DK Ct K) (x : Secrets F Bs Sd Cn EK f)
  (w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Hs : Type)

abbrev τ : Types := { w.τ with Run := Hs, PartD := Hs, Id := Hs, Counted := Hs, SliceD := Hs, Read := Hs, Go := Hs }
/-- The inputs of the digest. -/
inductive In
  | run (r : w.τ.Run) | part (y : Option (Part F w.τ)) | slice (y : Option (Col → F))
  | id (a : Hs × F × Dealing F (τ w Hs)) | counted (a : Hs × (F → Option Hs))
  | read (a : Hs × (F → Option (F → Hs))) | go (a : Hs × (Slot w.τ → F))
/-- The digest's table, and the oracles for streams and weights. -/
abbrev Hashes := (In w Hs → Hs) × (Hs → Bool → F → F → K → Point F w.τ) × (Hs → Bool → F → (F → Option Hs) → G)
inductive DCall
  | act (a : Act F (τ w Hs)) | peek (a : Peek w) | hash (a : In w Hs) | hashStream (δ : Hs) (κ : Bool) (i j : F) (c : K)
  | hashWeigh (δ : Hs) (κ : Bool) (i : F) (d : F → Option Hs)
variable {w Hs} (Sd Cn) in
abbrev DCall.Reply : DCall w Hs → Type
  | .act a => a.Reply | .peek a => a.Reply Sd Cn | .hash _ => Hs | .hashStream .. => Point F w.τ | .hashWeigh .. => G

variable {w Hs} (h : In w Hs → Hs)
/-- A post names digests for the committee alone. -/
def Parses : Body F (τ w Hs) → Prop
  | .deal d => ∀ j ∉ w.base.committee, d.1 j = h (.part none)
  | .state y => ∀ j ∉ w.base.committee, y j = none
  | .spread y | .spreadKeys (some y) => ∀ j ∉ w.base.committee, y j = h (.slice none)
  | _ => True
def cut (d : F → Hs) : F → Option Hs := fun j => if j ∈ w.base.committee then some (d j) else none
section
variable {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
def dHost (z : Dealt w.toCore) (e : Hashes w.toCore Hs) : Host F (τ w.toCore Hs) :=
  let u := withKem w x.1 (addressed kem x)
  { plan := { u.plan with
      run := fun n J => e.1 (.run (n, J)), part := fun y => e.1 (.part y), slice := fun y => e.1 (.slice y)
      id := fun r i d => e.1 (.id (r, i, d)), counted := fun r y => e.1 (.counted (r, y))
      read := fun c y => e.1 (.read (c, y)), go := fun c y => e.1 (.go (c, y)), junky := (· = e.1 (.slice none))
      junk := fun r i v => e.1 (.id (r, i, fun _ => e.1 (.part none), mark w.toCore i v)) }
    tables := fun n J => ⟨u.kemSeed, fun _ => u.coins (n, J), fun _ => z.1 (n, J), fun _ => z.2 (n, J), e.2.1,
      fun δ κ i d => e.2.2 δ κ i (cut (w := w.toCore) d)⟩
    env := fun j => ⟨j, (x.1 · j), (envOf w x.1 j).tails⟩
    parses := Parses e.1, first := w.first, limit := w.limit, tail := w.tail 0 }
def serveD (z : Dealt w.toCore) (e : Hashes w.toCore Hs) :
    (c : DCall w.toCore Hs) → Scene F (τ w.toCore Hs) → c.Reply Sd Cn × Scene F (τ w.toCore Hs)
  | .act a, σ => ((dHost kem x z e).reply σ a, (dHost kem x z e).step σ a)
  | .peek a, σ => (a.answer x z ((dHost kem x z e).Read σ) σ.secret.join, σ)
  | .hash a, σ => (e.1 a, σ)
  | .hashStream δ b i j c, σ => (e.2.1 δ b i j c, σ)
  | .hashWeigh δ b i d, σ => (e.2.2 δ b i d, σ)
end

/-! ## From objects to digests -/
variable (w Hs) in
/-- A free place for each party, and labels that carry a digest as a part or as a slice. -/
structure Code where
  free : F → F
  free_out : ∀ j ∈ w.base.committee, free j ∉ w.base.committee ∧ free j ≠ 0
  free_inj : Set.InjOn free w.base.committee
  label : Hs → Part F w.τ
  read : Part F w.τ → Hs
  read_label : ∀ δ, read (label δ) = δ
  label' : Hs → Col → F
  read' : (Col → F) → Hs
  read_label' : ∀ δ, read' (label' δ) = δ
variable (c : Code w Hs)
/-- The digests of a list of parts or slices: a label at the free place of j stands for the digest at j. -/
def dgList {β : Type} (t : Option β → In w Hs) (rd : β → Hs) (y : F → Option β) (j : F) : Hs :=
  if j ∈ w.base.committee then ((y (c.free j)).map rd).getD (h (t (y j))) else h (t none)
def dgD (d : Dealing F w.τ) : Dealing F (τ w Hs) := (dgList h c .part c.read d.1, d.2)
def inId (a : w.τ.Id) : In w Hs := .id (h (.run a.1), a.2.1, dgD h c a.2.2)
/-- A label at the place 0 stands for the digest of the whole. -/
def dgId (a : w.τ.Id) : Hs := ((a.2.2.1 0).map c.read).getD (h (inId h c a))
def inCounted (a : w.τ.Counted) : In w Hs := .counted (h (.run a.1), fun i => (a.2 i).map (dgId h c))
def inRead (a : w.τ.Read) : In w Hs :=
  .read (h (inCounted h c a.1), fun j => (a.2 j).map (dgList h c .slice c.read'))
def dgRead (a : w.τ.Read) : Hs := ((a.1.2 0).map (dgId h c)).getD (h (inRead h c a))
def inGo (a : w.τ.Go) : In w Hs := .go (h (inCounted h c a.1), a.2)
def dgGo (a : w.τ.Go) : Hs := ((a.1.2 0).map (dgId h c)).getD (h (inGo h c a))
/-- A label at the place 0 of counted posts stands for their digest or, with a dealer other than 0, for a run's. -/
def dgCtx : Ctx w.τ → Ctx (τ w Hs)
  | .name n => .name n | .run r => .run (h (.run r)) | .go a => .go (dgGo h c a) | .sid => .sid
  | .counted a => match a.2 0 with
    | none => .counted (h (inCounted h c a))
    | some y => if y.2.1 = 0 then .counted (dgId h c y) else .run (dgId h c y)
def dgB : Body F w.τ → Body F (τ w Hs)
  | .join ek => .join ek | .deal d => .deal (dgD h c d) | .state y => .state fun i => (y i).map (.map id (dgId h c))
  | .spread y => .spread (dgList h c .slice c.read' y) | .gather y => .gather (y.map (.map (dgRead h c) id))
  | .decide y => .decide (y.map (dgGo h c)) | .reveal s => .reveal s | .digits y => .digits y
  | .spreadKeys y => .spreadKeys (y.map (dgList h c .slice c.read')) | .gatherKeys y => .gatherKeys y
  | .show t => .show t | .malformed s u => .malformed s u

/-! ## From digests to objects, by the inputs L hashed so far -/
variable (L : Finset (In w Hs))
/-- An input in L with the digest δ. Outside Collide there is one at most, and pick gives it (pick_eq in
Seed.Proof.PhaseDigestsUp), so any search through L serves. -/
def pick {β : Type} (t : β → In w Hs) (δ : Hs) : Option β :=
  if a : ∃ b, t b ∈ L ∧ h (t b) = δ then some a.choose else none
/-- A free place names one party, since free is one to one on the committee. -/
def upList {β : Type} (t : Option β → In w Hs) (lb : Hs → β) (y : F → Hs) (j : F) : Option β :=
  if j ∈ w.base.committee then (pick h L t (y j)).getD none
  else if a : ∃ i ∈ w.base.committee, c.free i = j then
    (if pick h L t (y a.choose) = none then some (lb (y a.choose)) else none) else none
def junkId (i : F) (δ : Hs) : w.τ.Id :=
  (((0, ∅), fun _ => none), i, fun j => if j = 0 then some (c.label δ) else none, 0)
def junk (i : F) (δ : Hs) : w.τ.Counted :=
  (((0, ∅), fun _ => none), fun j => if j = 0 then some (junkId c i δ) else none)
def upId (δ : Hs) : w.τ.Id := ((pick h L .id δ).bind fun a => (pick h L .run a.1).bind fun r =>
  if Parses h (.deal a.2.2) then some (r, a.2.1, upList h c L .part c.label a.2.2.1, a.2.2.2) else none).getD
    (junkId c 0 δ)
def upCounted (δ : Hs) : Option w.τ.Counted := (pick h L .counted δ).bind fun a => (pick h L .run a.1).bind fun r =>
  if ∀ i ∉ w.base.committee, a.2 i = none then some (r, fun i => (a.2 i).map (upId h c L)) else none
def upRead (δ : Hs) : w.τ.Read := ((pick h L .read δ).bind fun a => (upCounted h c L a.1).bind fun u =>
  if ∀ j, ∀ y ∈ a.2 j, j ∈ w.base.committee ∧ Parses h (.spread y) then
    some (u, fun j => (a.2 j).map (upList h c L .slice c.label')) else none).getD (junk c 0 δ, fun _ => none)
def upGo (δ : Hs) : w.τ.Go :=
  ((pick h L .go δ).bind fun a => (upCounted h c L a.1).map (·, a.2)).getD (junk c 0 δ, 0)
def upCtx : Ctx (τ w Hs) → Ctx w.τ
  | .name n => .name n | .run δ => ((pick h L .run δ).map .run).getD (.counted (junk c 1 δ))
  | .counted δ => .counted ((upCounted h c L δ).getD (junk c 0 δ)) | .go δ => .go (upGo h c L δ) | .sid => .sid
def upB : Body F (τ w Hs) → Body F w.τ
  | .join ek => .join ek | .deal d => .deal (upList h c L .part c.label d.1, d.2)
  | .state y => .state fun i => (y i).map (.map id (upId h c L)) | .spread y => .spread (upList h c L .slice c.label' y)
  | .gather y => .gather (y.map (.map (upRead h c L) id)) | .decide y => .decide (y.map (upGo h c L))
  | .reveal s => .reveal s | .digits y => .digits y
  | .spreadKeys y => .spreadKeys (y.map (upList h c L .slice c.label')) | .gatherKeys y => .gatherKeys y
  | .show t => .show t | .malformed s u => .malformed s u
/-- A post for the reader j. A part, or a slice of the squares, under a digest with no known input gives way to the digest's label. -/
def upGot (j : F) : Got F (τ w Hs) → Got F w.τ
  | (.deal d, y, u) => (upB h c L (.deal d), if pick h L .part (d.1 j) = none then some (c.label (d.1 j)) else y, u)
  | (.spread d, y, u) => (upB h c L (.spread d), y, if pick h L .slice (d j) = none then some (c.label' (d j)) else u)
  | (b, y) => (upB h c L b, y)
def upX (j : F) (y : Inbox F (τ w Hs)) : Inbox F w.τ :=
  (fun s i => ((y.1 s i).filter fun a => Parses h a.2.1).map (.map (upCtx h c L) (upGot h c L j)),
    fun s i => ((y.2 s i).filter fun a => Parses h a.2).map (.map (upCtx h c L) (upB h c L)))

/-! ## The translation -/
/-- The inputs whose digests a post shows. y is the delivery that it answers. -/
def shown (y : Inbox F (τ w Hs)) (o : Post F w.τ) : Finset (In w Hs) :=
  w.base.committee.image (.part <| o.2.2.1 ·) ∪ w.base.committee.image (.slice <| o.2.2.2 ·) ∪
  (match o.1 with | .run r => {.run r} | .counted a => {inCounted h c a} | .go a => {inGo h c a} | _ => ∅) ∪
  match o.1, o.2.1 with
    | .run r, .state _ => w.base.committee.biUnion fun i => match y.1 .deal i with
      | some (_, .deal d, _) => {.id (h (.run r), i, d)} | _ => ∅
    | _, .gather (some a) => {inRead h c a.1} | _, .decide (some a) => {inGo h c a} | _, _ => ∅
/-- The address on objects for a call of H(weigh; ·), if its run is known and it names the committee's parts. -/
def upWeigh (δ : Hs) (d : F → Option Hs) : Option (w.τ.Run × (F → w.τ.PartD)) :=
  if ∀ j, (d j).isSome ↔ j ∈ w.base.committee then
    (pick h L .run δ).map (·, upList h c L .part c.label fun j => (d j).getD δ) else none
variable (Sd Cn) in
def askK (u : KCall w) : Prog (KCall w) (KCall.Reply Sd Cn) (u.Reply Sd Cn) := call u
/-- One call, with the translation's own digest and its own oracles for runs that nobody has hashed. -/
def handle (e : Hashes w Hs) : (u : DCall w Hs) → Finset (In w Hs) →
    Prog (KCall w) (KCall.Reply Sd Cn) (u.Reply Sd Cn × Finset (In w Hs))
  | .act (.corrupt j), L => (·, L) <$> askK Sd Cn (.act (.corrupt j))
  | .act (.erase j), L => (·, L) <$> askK Sd Cn (.act (.erase j))
  | .act (.fix t), L => (·, L) <$> askK Sd Cn (.act (.fix t))
  | .act (.round j y), L => (fun o : Option (Option (Post F w.τ)) =>
      (o.map (·.map fun u => (dgCtx e.1 c u.1, dgB e.1 c u.2.1, u.2.2)), L ∪ (o.join.map (shown e.1 c y)).getD ∅)) <$>
      askK Sd Cn (.act (.round j (upX e.1 c L j y)))
  | .peek a, L => (·, L) <$> askK Sd Cn (.peek a)
  | .hash a, L => pure (e.1 a, insert a L)
  | .hashStream δ b i j u, L => match pick e.1 L .run δ with
    | some r => (·, L) <$> askK Sd Cn (.hashStream r b i j u) | none => pure (e.2.1 δ b i j u, L)
  | .hashWeigh δ b i d, L => match upWeigh e.1 c L δ d with
    | some r => (·, L) <$> askK Sd Cn (.hashWeigh r.1 b i r.2) | none => pure (e.2.2 δ b i d, L)

variable [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Hs] [Nonempty Hs]
instance : Finite (In w Hs) := by
  have : Finite (Part F w.τ) := inferInstance
  have : Finite (Dealing F (τ w Hs)) := inferInstance
  exact .of_injective (β := w.τ.Run ⊕ Option (Part F w.τ) ⊕ Option (Col → F) ⊕ (Hs × F × Dealing F (τ w Hs)) ⊕
      (Hs × (F → Option Hs)) ⊕ (Hs × (F → Option (F → Hs))) ⊕ (Hs × (Slot w.τ → F)))
    (fun | .run a => .inl a | .part a => .inr (.inl a) | .slice a => .inr (.inr (.inl a))
         | .id a => .inr (.inr (.inr (.inl a))) | .counted a => .inr (.inr (.inr (.inr (.inl a))))
         | .read a => .inr (.inr (.inr (.inr (.inr (.inl a))))) | .go a => .inr (.inr (.inr (.inr (.inr (.inr a))))))
    fun a b e => by cases a <;> cases b <;> simp_all
instance : Finite (Hashes w Hs) :=
  have : Finite (Point F w.τ) := inferInstance
  have : Finite (In w Hs → Hs) := Pi.finite
  have : Finite (K → Point F w.τ) := Pi.finite
  have : Finite (Hs → Bool → F → F → K → Point F w.τ) := inferInstance
  have : Finite (F → Option Hs) := Pi.finite
  have : Finite ((F → Option Hs) → G) := Pi.finite
  have : Finite (Hs → Bool → F → (F → Option Hs) → G) := inferInstance
  inferInstance
instance : Fintype (Hashes w Hs) := .ofFinite _
instance : Nonempty (Hashes w Hs) := ⟨(fun _ => choice ‹_›, 0, fun _ _ _ _ => choice ‹_›)⟩
instance : Fintype (Secrets F Bs Sd Cn EK f × Dealt w × Hashes w Hs) := .ofFinite _
instance : Nonempty (Secrets F Bs Sd Cn EK f × Dealt w × Hashes w Hs) :=
  ⟨(choice inferInstance, (0, 0), choice inferInstance)⟩
abbrev DAdversary (w : Core F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Hs Sd Cn α : Type) :=
  Prog (DCall w Hs) (DCall.Reply Sd Cn) α
def dPlay {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f} (𝒜 : DAdversary w.toCore Hs Sd Cn α)
    (E : α → Host F (τ w.toCore Hs) → Scene F (τ w.toCore Hs) → Prop) : ℝ :=
  chance (fun y : Secrets F Bs Sd Cn EK f × Dealt w.toCore × Hashes w.toCore Hs => serveD kem y.1 y.2.1 y.2.2)
    (.start w.first) 𝒜 fun a y σ => E a (dHost kem y.1 y.2.1 y.2.2) σ
def toObjects (𝒜 : DAdversary w Hs Sd Cn α) : KAdversary w Sd Cn α := do
  let e ← sample (unif (Hashes w Hs))
  Prod.fst <$> 𝒜.serve (handle c e) {.part none, .slice none}

variable (Hs) in
/-- The term Collide for q calls with n rounds among them: a call hashes or names (N + 1)^2 digests at most, and a round
26 (N + 1)^2 more. -/
def collide (N q n : ℕ) : ℝ := ((N + 1) ^ 2 * (q + 26 * n) + 2) ^ 2 / Fintype.card Hs
variable (Hs)
/-- The claims of Seed.Statement.PhaseKem, with the term Collide added. -/
def DClaim (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Hs : Type) [Fintype Hs] [Nonempty Hs] : Prop :=
  ∀ N B η γ (c : Code w.toCore Hs), w.Ok N B η → Spread kem γ →
  ∀ (α : Type) (𝒜 : DAdversary w.toCore Hs Sd Cn α) (q n l : ℕ), 𝒜.Calls (fun _ => true) q →
    𝒜.Calls (· matches .act (.round ..)) n → 𝒜.Calls (· matches .hashWeigh ..) l →
      let ℬ := toObjects c 𝒜; let t := collide Hs N q n + added kem N q n γ ℬ
      ℬ.Calls (fun _ => true) q ∧ dPlay kem 𝒜 (fun _ g σ => g.Disorder σ) ≤ t ∧
      dPlay kem 𝒜 (fun _ _ σ => σ.jammed) ≤
        (q + (N + 1) * n) * (q + (N + 1) ^ 2 * n) * kem.fails + collide Hs N q n ∧
      dPlay kem 𝒜 (fun _ g σ => g.FalseSquares σ ∨ g.FalseRoot σ) ≤ Game.split N B η l n + t ∧
      ∀ D : α → Prop, |dPlay kem 𝒜 (fun a _ _ => D a) - ideal kem true ℬ D| ≤ t ∧
        |dPlay kem 𝒜 (fun a _ _ => D a) - ideal kem false ℬ D| ≤ Game.split N B η l n + t
end Seed.Phase.Real
