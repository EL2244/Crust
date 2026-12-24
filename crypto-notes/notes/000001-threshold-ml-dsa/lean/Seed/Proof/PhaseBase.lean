import Seed.Statement.Phase
import Seed.Proof.PhaseMove
import Seed.Proof.SessionTree
import Seed.Proof.UniqueAlg
/-! # The keys phase: paths, honest values in closed form, and the invariant -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase
open Classical Finset Common
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}

def Step.rank : Step → ℕ
  | .join => 1 | .deal => 2 | .state => 3 | .spread => 4 | .gather => 5 | .decide => 6 | .digits => 7
  | .spreadKeys => 8 | .gatherKeys => 9 | .show => 10 | .reveal => 11
/-- How far a member has come in its batch. -/
def Member.rank {τ : Types} (m : Member F τ) : ℕ := (m.last.map Step.rank).getD 0

namespace Game
open Core
variable {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col]

/-! ## Paths. The newest call comes first. -/
def after (real : Bool) (z : w.Draws) (xs : List w.Call) : w.State := xs.foldr (fun x σ => step z σ real x) w.init
def rep (real : Bool) : Tree.Rep w.Draws w.Call Call.Reply := fun z xs x => reply z (after real z xs) real x

/-! ## Honest values in closed form -/
variable (z : w.Draws)
/-- The tables with no shift. -/
def raw : Tables F w.τ where
  kemSeed := w.kemSeed
  coins := w.coins
  values := z.values
  blind := z.blind
  stream := z.stream
  weigh := z.weigh
abbrev tail0 (_ : w.Draws) : F → Tl → F := w.tail
def env0 (j : F) : Env F w.τ := ⟨j, (w.seed · j), if j ∈ w.holds then some (tail0 z j) else none⟩
variable (w) in
def act (n : w.τ.Name) : Finset F := w.base.committee \ n.2
variable (w) in
def frameR (r : w.τ.Run) : Frame F w.τ := ⟨r.1, w.act r.1, r.2⟩
def tdeal (r : w.τ.Run) (i : F) (s : A.Bs) : Dealing F w.τ := dealing w.plan (raw z) (w.frameR r) i s
def tshare (r : w.τ.Run) (i : F) (s : A.Bs) (κ : Bool) (x : F) : I → F :=
  (sharing w.plan (raw z) (w.frameR r) i s κ x).1
/-- The points that member j takes from dealer i's post d. -/
def acc (r : w.τ.Run) (i j : F) (d : Dealing F w.τ) : Option (Shares F w.τ) :=
  if i = j then some fun κ => tshare z r i (w.seed r.1 i) κ i
  else (d.1 j).bind (checked w.plan (raw z) (w.frameR r) i d j (w.seed r.1 j))
def sharesC (c : w.τ.Counted) (j i : F) : Option (Shares F w.τ) := (c.2 i).bind fun id => acc z c.1 i j id.2.2
def valuesC (c : w.τ.Counted) (j : F) : V → F := valuesOf w.plan (w.act c.1.1) (sharesC z c j)
def maskedC (c : w.τ.Counted) (j : F) : Slot w.τ → F := maskedOf w.plan (w.act c.1.1) (sharesC z c j)
/-- The list that member j opens for the keys. -/
def keysC (g : w.τ.Go) (ω : Dg → F) (j : F) : Slot w.τ → F :=
  w.base.lin g.2 ω (valuesC z g.1 j, tail0 z j) + w.base.const g.2 ω
variable (w) in
/-- The batch that a context names. -/
def nameIn : Ctx w.τ → Option w.τ.Name
  | .name n => some n | .run r => some r.1 | .counted c => some c.1.1 | .go g => some g.1.1.1 | .sid => none

/-! ## The invariant -/
variable (σ : w.State)
def Sig (i : F) (c : Ctx w.τ) (b : Body F w.τ) : Prop := i ∈ σ.exposed ∨ (i, c, b) ∈ σ.log
/-- T active parties signed this decision. -/
def Quorum (n : w.τ.Name) (g : Option w.τ.Go) : Prop :=
  ∃ J ⊆ w.act n, w.base.T ≤ #J ∧ ∀ h ∈ J, Sig σ h (.name n) (.decide g)
/-- W has degree at most f, and 2f + 1 active parties lie on it, each exposed or as Q says. -/
def Decoded {M : Type} [AddCommGroup M] [Module F M] (n : w.τ.Name) (W : F → M) (Q : F → Prop) : Prop :=
  Low f W ∧ ∃ J ⊆ w.act n, #J = 2 * f + 1 ∧ ∀ h ∈ J, h ∈ σ.exposed ∨ Q h
/-- The run lists a key for each active party alone, its own for each unexposed one. -/
def RunOk (r : w.τ.Run) : Prop := r.1.1.val ≤ f ∧ #r.1.2 ≤ f ∧ (∀ i ∉ w.act r.1, r.2 i = none) ∧
  ∀ i ∈ w.act r.1, ∃ ek, r.2 i = some ek ∧ Sig σ i (.name r.1) (.join ek)
/-- All active parties said good on the posts that c names. -/
def AllGood (c : w.τ.Counted) : Prop := RunOk σ c.1 ∧ (∀ i ∉ w.act c.1.1, c.2 i = none) ∧ ∀ i ∈ w.act c.1.1, ∃ d,
  c.2 i = some (c.1, i, d) ∧ ∀ j ∈ w.act c.1.1, j ∈ σ.exposed ∨
    ∃ y, (j, .run c.1, .state y) ∈ σ.log ∧ y i = some (true, (c.1, i, d))
def SquaresOk (g : w.τ.Go) : Prop := ∃ W, g.2 = trim w.plan W ∧ Decoded σ g.1.1.1 W fun h =>
  ∃ rd, (h, .counted g.1, .gather (some (rd, some (W h)))) ∈ σ.log
def DigitsOk (g : w.τ.Go) (ω : Dg → F) : Prop := ∃ W, ω = W 0 ∧ Decoded σ g.1.1.1 W fun h =>
  (h, .go g, .digits (W h)) ∈ σ.log

/-- What a signed post says, in terms of its context alone. -/
def Said (j : F) : Ctx w.τ → Body F w.τ → Prop
  | .name n, .join ek => ek = w.keyOf n j
  | .name n, .decide g => ∀ y ∈ g, y.1.1.1 = n ∧ AllGood σ y.1 ∧ SquaresOk σ y
  | .name n, .reveal s => s = w.seed n j ∧ Quorum σ n none
  | .run r, .deal d => RunOk σ r ∧ j ∈ w.act r.1 ∧ d = tdeal z r j (w.seed r.1 j)
  | .run r, .state y => RunOk σ r ∧ j ∈ w.act r.1 ∧ ∀ i b id, y i = some (b, id) → ∃ d, id = (r, i, d) ∧ i ∈ w.act r.1 ∧
      b = (acc z r i j d).isSome ∧ Sig σ i (.run r) (.deal d) ∧ (i = j → d = tdeal z r j (w.seed r.1 j))
  | .counted c, .spread y => AllGood σ c ∧ j ∈ w.act c.1.1 ∧ (∀ i ∈ w.act c.1.1, (sharesC z c j i).isSome) ∧
      y = slices (w.act c.1.1) (maskedC z c j)
  | .counted c, .gather y => ∀ u ∈ y, u.1.1 = c ∧ u.2 = result (w.act c.1.1) (fun i => (u.1.2 i).bind (· j)) ∧
      j ∈ w.act c.1.1 ∧ (∀ i ∉ w.act c.1.1, u.1.2 i = none) ∧
      ∀ i ∈ w.act c.1.1, ∃ h, u.1.2 i = some h ∧ Sig σ i (.counted c) (.spread h)
  | .go g, .digits y => Quorum σ g.1.1.1 (some g) ∧ y = fun l => valuesC z g.1 j (w.base.digit l)
  | .go g, .spreadKeys y => Quorum σ g.1.1.1 (some g) ∧ ∀ u ∈ y, ∃ ω, DigitsOk σ g ω ∧
      u = slices (w.act g.1.1.1) (keysC z g ω j)
  | .go g, .gatherKeys y => Quorum σ g.1.1.1 (some g) ∧ ∀ u ∈ y, ∃ W, u = W 0 ∧ Decoded σ g.1.1.1 W fun h =>
      ∃ s, (h, .go g, .spreadKeys (some s)) ∈ σ.log ∧ s j = some (W h)
  | .sid, .show t => ∃ g ω W, Quorum σ g.1.1.1 (some g) ∧ DigitsOk σ g ω ∧ t = w.base.root g.2 ω (listOf W) ∧
      Decoded σ g.1.1.1 W (fun h => (h, .go g, .gatherKeys (some (W h))) ∈ σ.log) ∧
      (σ.mem j).went ∧ context w.plan (σ.mem j) .digits = .go g
  | _, _ => False

/-- The contexts under which a member notes the posts of a step. -/
def SeenIn (w : Game F A K G Col I V Dg Tl Root k f) (m : Member F w.τ) : Step → Ctx w.τ → Prop
  | .join, c | .decide, c => c = .name (nameOf w.plan m)
  | .deal, c | .state, c => m.joins.isSome ∧ c = .run (runOf w.plan m)
  | .spread, c | .gather, c => m.joins.isSome ∧ ∃ cc, c = .counted cc ∧ cc.1 = runOf w.plan m
  | _, _ => False
/-- What a member's state says. -/
structure Good (j : F) (m : Member F w.τ) : Prop where
  fresh : m.rank ≤ 1 → m.joins = none
  fresh' : m.joins = none ∨ m.rank ≤ 2 → m.held = (fun _ => none) ∧ m.shares = fun _ => none
  dealt : 2 ≤ m.rank → m.rank ≤ 5 → m.joins.isSome
  spread : m.values.isSome → 4 ≤ m.rank ∧ m.joins.isSome
  spread' : 4 ≤ m.rank → m.rank ≤ 5 → m.values.isSome
  went : m.went = true ↔ 7 ≤ m.rank ∧ m.rank ≤ 10
  act : 1 ≤ m.rank → m.batch.val ≤ f ∧ #m.out ≤ f
  joins : m.joins.isSome → RunOk σ (runOf w.plan m) ∧ j ∈ active w.plan m
  held : ∀ i d, m.held i = some d → i ∈ active w.plan m ∧ Sig σ i (.run (runOf w.plan m)) (.deal d) ∧
    (i = j → d = tdeal z (runOf w.plan m) j (w.seed (nameOf w.plan m) j))
  shares : ∀ i y, m.shares i = some y → ∃ d, m.held i = some d ∧ acc z (runOf w.plan m) i j d = some y
  values : ∀ a ∈ m.values, a = valuesC z (countedOf w.plan m) j ∧ AllGood σ (countedOf w.plan m) ∧
    ∀ i ∈ active w.plan m, (m.shares i).isSome
  squares : ∀ y ∈ m.squares, m.values.isSome ∧ SquaresOk σ (countedOf w.plan m, y)
  gone : m.went → ∃ y ∈ m.squares, Quorum σ (nameOf w.plan m) (some (countedOf w.plan m, y))
  digits : ∀ ω ∈ m.digits, 8 ≤ m.rank ∧ DigitsOk σ (countedOf w.plan m, m.squares.getD 0) ω
  seen : ∀ s i c b, m.seen s i = some (c, b) → b.step = s ∧ s.rank ≤ m.rank ∧ i ∈ active w.plan m ∧ Sig σ i c b ∧
    SeenIn w m s c
  revealed : m.last = some .reveal → Quorum σ (nameOf w.plan m) none
  left : ∀ b < m.batch, ∃ X, (j, .name (b, X), .reveal (w.seed (b, X) j)) ∈ σ.log
  logged : m.joins.isSome → 2 ≤ m.rank → m.rank ≤ 10 → (j, Ctx.run (runOf w.plan m),
    Body.deal (tdeal z (runOf w.plan m) j (w.seed (nameOf w.plan m) j))) ∈ σ.log
  posted : m.last = some .reveal → (j, .name (nameOf w.plan m), .reveal (w.seed (nameOf w.plan m) j)) ∈ σ.log
  mine : 1 ≤ m.rank → j ∈ active w.plan m
  dug : m.digits.isSome → m.went

structure Inv : Prop where
  exposed : σ.exposed ⊆ w.base.committee ∧ σ.exposed ⊆ σ.corrupt ∧ #σ.exposed ≤ w.limit
  log : ∀ j c b, (j, c, b) ∈ σ.log → Said z σ j c b
  good : ∀ j, Good z σ j (σ.mem j)
  /-- A post is of an earlier batch, or of the member's batch, under its context, and not ahead of it. -/
  place : ∀ j c b, (j, c, b) ∈ σ.log → ∀ n ∈ w.nameIn c, n.1 < (σ.mem j).batch ∨ (n.1 = (σ.mem j).batch ∧
    c = context w.plan (σ.mem j) b.step ∧ b.step.rank ≤ (σ.mem j).rank ∧
    (b.step = .deal → (σ.mem j).joins.isSome) ∧ (b.step = .spread → (σ.mem j).values.isSome))
  /-- One post of each step in a batch. -/
  once : ∀ j c b c' b', (j, c, b) ∈ σ.log → (j, c', b') ∈ σ.log → b.step = b'.step →
    (w.nameIn c).map (·.1) = (w.nameIn c').map (·.1) → c = c' ∧ b = b'
  shown : ∀ j b, (j, .sid, b) ∈ σ.log → (σ.mem j).last = some .show
  secret : σ.secret = none ↔ ∀ j, ¬ (σ.mem j).went
  shift : σ.shift.poly = 0 ∧ σ.shift.tail = none
  /-- An honest dealer's ciphertexts to honest keys open, but those to parties that were exposed before they read them. -/
  opens : ∀ j r d, (j, Ctx.run r, Body.deal d) ∈ σ.log → ∀ i, r.2 i = some (w.keyOf r.1 i) →
    w.Opens r j i (w.seed r.1 j) (w.seed r.1 i) ∨
      (i ∈ σ.exposed ∧ (runOf w.plan (σ.mem i) = r → (σ.mem i).held j = none))
  /-- A post under a run's contexts comes from a member that has its frame. -/
  framed : ∀ j c b, (j, c, b) ∈ σ.log → ∀ n ∈ w.nameIn c, n.1 = (σ.mem j).batch → b.step ≠ .join → b.step ≠ .decide →
    b.step ≠ .reveal → (σ.mem j).joins.isSome

/-- The points that members hold under one post lie on polynomials of the right degree, at the places in use. -/
def Fit : Prop := ∀ (c : w.τ.Counted) (J : Finset F), (∀ j ∈ J, (σ.mem j).values.isSome ∧ countedOf w.plan (σ.mem j) =
    c) →
  (∃ W : F → V → F, Low f W ∧ ∀ j ∈ J, valuesC z c j = W j) ∧
  ∃ Z : F → Slot w.τ → F, Low (2 * f) Z ∧ Z 0 = 0 ∧ ∀ j ∈ J, ∀ s, (w.base.square s).isSome →
    extract (w.act c.1.1) (sharesC z c j) true (w.base.mask (w.act c.1.1) s) = Z j s

/-- The round x after the path xs is the first to follow T goes, with the new state m. -/
def Trigger (xs : List w.Call) (x : w.Call) (m : Member F w.τ) : Prop := (after true z xs).secret = none ∧ m.went ∧
  ∃ j y o, x = .round j y ∧ out z (after true z xs) j y = some (m, o)
/-- Split has not happened when the first party follows T goes. -/
def Clean (xs : List w.Call) : Prop := ∀ x ys m, x :: ys <:+ xs → Trigger z ys x m → Fit z (after true z ys)
end Game
end Seed.Phase
