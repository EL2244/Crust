import MoulinCores.Proof.Reader.Keeps

/-! # The invariant that ties the book of the honest signers to the record of the vault -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile}

/-- The honest signers of a request. -/
def Request.honest (r : Request p) (C : Finset p.Party) : Finset p.Party := p.signers r.crew \ C
/-- The view on which a signer with the later view `v` opened the stage `s`. -/
def View.cut (p : Profile) (s : ℕ) (v : View) : View :=
  { msg := v.msg, top := v.top, chal := v.chal, low := fun i => if p.stage (p.slot i) < s then v.low i else 0,
    kit := if s = p.last then v.kit else 0 }

namespace Book
variable (B : Book p)
/-- Batch `n` has the request `r`. -/
def At (n : ℕ) (r : Request p) : Prop := B.requests[n]? = some r
/-- The name is an attempt of a batch with the request `r`. -/
def Tries (a : Name) (r : Request p) : Prop := B.At a.1 r ∧ r.program = .attempts ∧ a.2 < r.size
/-- Batch `n` has the crew `c`. -/
def Under (n : ℕ) (c : p.Crew) : Prop := B.requests[n]?.map (·.crew) = some c
/-- The item keeps its signers, and a block its crew. -/
def Stays (y : Item p) (c : p.Crew) : Prop := ∃ r, B.At y.batch r ∧ p.signers r.crew = p.signers c ∧ ∀ b, y = .block b → r.crew = c
/-- The signer will never hold the item as free, locked or bound again. -/
def Final (l : p.Party) (y : Item p) : Prop :=
  B.status l y.batch = .passed ∧ (B.held l y = none ∨ B.held l y = some .spent ∨ B.held l y = some .dropped)
/-- The signer has opened the stages before `s` on the prefixes of `v`, and was told values in the window. -/
def Told (j : p.Party) (a : Name) (s : ℕ) (v : View) : Prop :=
  B.tops a j = some v.msg ∧ Fit v.chal ∧ (∀ s' < s, B.opens a s' j = some (v.cut p s')) ∧ ∀ i, p.stage (p.slot i) < s → p.Inside i (v.low i)
/-- What a phase says of the records. -/
def Stands (j : p.Party) (a : Name) (v : View) : Phase → Prop
  | .ready => B.tops a j = none ∧ ∀ s, B.opens a s j = none
  | .topped => B.tops a j = some v.msg ∧ v.low = 0 ∧ v.kit = 0 ∧ v.mask = 0 ∧ ∀ s, B.opens a s j = none
  | .before s => s ≤ p.last ∧ B.Told j a s v ∧ v.kit = 0 ∧ v.mask = 0 ∧ (∀ i, s ≤ p.stage (p.slot i) → v.low i = 0) ∧
      ∀ s', s ≤ s' → B.opens a s' j = none
  | .after s => B.opens a s j = some v ∧ (∀ i, p.stage (p.slot i) < s → p.Inside i (v.low i)) ∧ ∀ s', s < s' → B.opens a s' j = none
  | .releasing => B.Told j a (p.last + 1) v
end Book

variable (C : Finset p.Party)
/-- The facts on the book alone. -/
structure Book.Sound (B : Book p) : Prop where
  joined : ∀ l n, B.status l n ≠ .idle → ∃ r, B.At n r ∧ l ∈ r.honest C ∧
    ∀ y, r.Carries y → B.status l y.batch = .passed ∧ y ∈ B.made ∧ B.Stays y r.crew
  passed : ∀ l n, B.status l n = .passed → B.splits n ≠ none ∧ ∀ i r, B.Tries (n, i) r → (n, i) ∈ B.rounded
  splits : ∀ n points, B.splits n = some points → ∃ r, B.At n r ∧ (r.program = .nonces → ∀ i < r.size, ∑ l ∈ r.honest C, (points i).unit l = 1)
  spoiled : ∀ n ∈ B.spoiled, ∃ r, B.At n r ∧ r.program = .attempts ∧ (∀ l ∈ r.honest C, B.status l n ≠ .idle) ∧ ∀ l, B.status l n ≠ .passed
  bared : ∀ a ∈ B.bared, a.1 ∈ B.spoiled
  shown : ∀ β ∈ B.shown, ∃ a r, a.1 ∈ B.spoiled ∧ B.Tries a r ∧ r.blockAt a.1 a.2 β.2 = β
  held : ∀ l y, B.held l y ≠ none → B.status l y.batch = .passed ∧ y ∈ B.made
  /-- A block of a batch that the signer has joined and not passed is locked or gone, and the signer has never opened it. -/
  pending : ∀ l a r b, B.Tries a r → (B.status l a.1 = .joined ∨ B.status l a.1 = .failed) →
    (B.held l (.block (r.blockAt a.1 a.2 b)) = some (.locked a.1) ∨ B.held l (.block (r.blockAt a.1 a.2 b)) = some .dropped ∨
      B.held l (.block (r.blockAt a.1 a.2 b)) = none) ∧
    ∀ a' r', B.At a'.1 r' → r'.blockAt a'.1 a'.2 b = r.blockAt a.1 a.2 b → B.opens a' (p.stage b) l = none
  phase : ∀ j a ph v, B.phase j a = some (ph, v) → B.status j a.1 = .passed ∧ (∃ r, B.Tries a r) ∧ B.releases a j = none ∧ B.Stands j a v ph
  tops : ∀ a j, B.tops a j ≠ none → B.status j a.1 = .passed
  opens : ∀ a s j v, B.opens a s j = some v → s ≤ p.last ∧ B.tops a j = some v.msg ∧ Fit v.chal ∧
    (∀ s' ≤ s, B.opens a s' j = some (v.cut p s')) ∧ ∃ r, B.Tries a r ∧ (∀ b, p.stage b = s → B.Final j (.block (r.blockAt a.1 a.2 b))) ∧
    (s = p.last → B.Final j (.kit v.kit) ∧ B.Stays (.kit v.kit) r.crew)
  releases : ∀ a j v, B.releases a j = some v → B.Told j a (p.last + 1) v ∧ ∃ r, B.Tries a r ∧ B.Final j (.nonce (r.nonce a.2))
  once : ∀ a a' j r r', B.releases a j ≠ none → B.releases a' j ≠ none → B.At a.1 r → B.At a'.1 r' → r.nonce a.2 = r'.nonce a'.2 → a = a'
  agreed : ∀ a v, B.agreed a = some v → ∃ r, B.At a.1 r ∧ ∀ l ∈ r.honest C, B.releases a l = some v
  signed : ∀ a r m, B.At a.1 r → (∀ l ∈ r.honest C, B.tops a l = some m) → m ∈ B.signed
  born : ∀ m, .nonce m ∈ B.made → ∃ r, B.At m.1 r ∧ r.program = .nonces ∧ m.2 < r.size

/-- The record follows the book, but for the masks. -/
structure Linked (B : Book p) (s : Seen p) : Prop where
  covers : ∀ n, s.covers n ≠ none ↔ .nonce n ∈ B.made
  pools : ∀ κ, s.pools κ ≠ none ↔ .kit κ ∈ B.made
  births : ∀ b, s.births b ≠ none ↔ .block b ∈ B.made
  plans : ∀ a, s.plans a ≠ none ↔ a ∈ B.started
  plan : ∀ a ∈ B.started, ∃ r, B.Tries a r ∧ (s.plan a).honest = r.honest C ∧ (s.plan a).nonce = r.nonce a.2 ∧
    ∀ b, ((s.plan a).born b, b) = r.blockAt a.1 a.2 b
  entered : s.entered = B.entered
  turn : ∀ a, s.turn a ≠ none ↔ a ∈ B.rounded
  rounded : B.rounded ⊆ B.started
  bared : s.bared = B.bared
  agreed : s.agreed = B.agreed
  tries : s.tries = B.tries
  tests : s.tests = B.tests
  begun : ∀ a ∈ s.begun, ∃ l, B.status l a.1 = .passed
  settled : ∀ a, a ∈ s.settled ↔ ∃ r m, B.At a.1 r ∧ ∀ l ∈ r.honest C, B.tops a l = some m
  tops : ∀ a, ∀ b ∈ s.tops a, ∃ r, B.At a.1 r ∧ ∀ l ∈ p.openers r.crew b \ C, B.tops a l ≠ none
  bySpoil : ∀ β, s.reader β = some none → β ∈ B.shown
  byAttempt : ∀ β a c, s.reader β = some (some (a, c)) → ∃ r, B.At a.1 r ∧ r.blockAt a.1 a.2 β.2 = β ∧
    ∀ l ∈ p.openers r.crew β.2 \ C, B.opens a (p.stage β.2) l ≠ none
  complete : ∀ a r b w, B.At a.1 r → (∀ l ∈ p.openers r.crew b \ C, B.opens a (p.stage b) l = some w) →
    s.reader (r.blockAt a.1 a.2 b) = some (some (a, w.chal))
  tested : ∀ m ∈ s.tested, ∃ a r, a ∈ B.asked ∧ B.At a.1 r ∧ r.nonce a.2 = m ∧ B.agreed a ≠ none

/-- The masks follow the book. -/
structure Masked (B : Book p) (s : Seen p) : Prop where
  masks : ∀ a, s.masks a ≠ none → ∃ r, B.At a.1 r ∧ ∀ l ∈ r.honest C, B.opens a p.last l ≠ none
  complete : ∀ a r w, B.At a.1 r → (∀ l ∈ r.honest C, B.opens a p.last l = some w) → ∃ D, s.masks a = some (w.kit, w.chal, D)
  spent : ∀ κ ∈ s.spentKits, ∃ c, B.Under κ.1 c ∧ ∀ l ∈ p.signers c \ C, B.Final l (.kit κ)

/-- The invariant. -/
structure Inv (B : Book p) (s : Seen p) : Prop where
  sound : B.Sound C
  linked : Linked C B s
  masked : Masked C B s

end MoulinCores
