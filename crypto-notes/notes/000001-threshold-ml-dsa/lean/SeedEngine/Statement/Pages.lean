import SeedEngine.Statement.OwnLists
import SeedEngine.Statement.Figures

/-! # The engine on seeds: the first coin through pages

In `Statement.Real` one call of the hash expands an opened coin. In `specs/seed-engine.md` the first coin gives a digest, and the weights
are read from pages under this digest (remark (f) in section 6 of `proofs/seed-engine.md`). Here the honest parties, the simulator and the
functionality all expand the first coin in this way, and the environment may also call digests and pages itself.

**Model.** A public map makes the answer for the coin from a fixed number of pages. It may put pages into the stream of the answer
as they are and take the tuple from spare pages. Each program then reads its weights at its own positions (`Program.expand`).

**The step.** A world with pages lies near the world with no pages behind a written layer, which makes digests and pages. So a claim
on `real`, `ideal`, `realFilled` or `idealFilled` can be carried to pages, at the price of pages for each world that it names. This
file does so for `Realizes` and `RealizesFilled` only. The layer draws pages behind an answer, so it inverts the free map `read`. Its
work is not counted, and a reduction that takes this step must run it.

**Terms beside those of `proofs/seed-engine.md`.** That file counts the clashes of these digests once. Here they are paid for each world, and so is
the number `δ`.

**Not covered.** A party that reads on when `count` pages hold too few strings that fit, which costs the chance of this event for each
coin. Pages for the second coin. Pages that are also the streams of seeds, as in the form of the specification with Keccak. The second
key from the same answer, under which section 10 of the specification reads the weights of ties modulo 1021: here all pages of a coin lie
under one digest, also in the claim for two moduli. The engine on keys has its own claim, in `Keyed.Statement.Layouts`. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting

/-- Pages, the number of them that a party reads, and the map from these pages to the answer for the coin. -/
structure Paging (G : Setting) where
  Page : Type
  [fin : Fintype Page] [some : Nonempty Page]
  count : ℕ
  read : (Fin count → Page) → G.Expansion × G.Tail

attribute [instance] Paging.fin Paging.some

variable {G : Setting} [G.Chosen]
namespace Paging
variable (Y : G.Paging)

/-- The new calls: the digest of a first coin under a name, and a page under a key. -/
abbrev Raw := G.Dg × G.K.Λ ⊕ G.Dg × Fin Y.count
/-- The answers. -/
abbrev Ans : Y.Raw → Type := Two (fun _ => G.Dg) fun _ => Y.Page

instance fin' : (r : Y.Raw) → Fintype (Y.Ans r)
  | .inl _ | .inr _ => inferInstance
instance some' : (r : Y.Raw) → Nonempty (Y.Ans r)
  | .inl _ | .inr _ => inferInstance

/-- Uniform pages give an answer within `δ` of uniform. -/
def Near (δ : ℝ) : Prop := statDist ((unif (Fin Y.count → Y.Page)).map Y.read) (unif (G.Expansion × G.Tail)) ≤ δ

/-- The random oracle with the new calls. -/
def oracle : Env (G.Hash ⊕ Y.Raw) (Two (Hash.Ans G) Y.Ans) := Env.random fun
  | .inl z => Hash.law G z
  | .inr r => unif (Y.Ans r)

/-- The first coin takes one digest and the pages under it. All other calls go on. -/
def expand : (z : G.Hash) → Prog (G.Hash ⊕ Y.Raw) (Two (Hash.Ans G) Y.Ans) (Hash.Ans G z)
  | .coin rid false o => do
    let κ : G.Dg ← call (R := Two (Hash.Ans G) Y.Ans) (.inr (.inl (rid, o)))
    Y.read <$> each Y.count fun p => call (R := Two (Hash.Ans G) Y.Ans) (.inr (.inr (κ, p)))
  | z => call (R := Two (Hash.Ans G) Y.Ans) (.inl z)

variable {σ : Type} (start : PMF σ) (k : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ))

/-- The code `k` with the first coin through pages. The new calls go to the oracle. -/
def host : (c : G.Call ⊕ Y.Raw) → σ → Prog (G.Hash ⊕ Y.Raw) (Two (Hash.Ans G) Y.Ans) (Two (Call.Ans G) Y.Ans c × σ)
  | .inl c, s => (k c s).via Y.expand
  | .inr r, s => (·, s) <$> call (R := Two (Hash.Ans G) Y.Ans) (.inr r)

/-- The world of this code, from the first state `start`. -/
def world : Env (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) :=
  ⟨σ × Y.oracle.σ, start.bind fun s => Y.oracle.start.map (s, ·), under Y.oracle.answer (Y.host k)⟩

/-- A choice of pages behind each answer that some pages give. -/
abbrev Behind := {u : G.Expansion × G.Tail → Fin Y.count → Y.Page // ∀ w, Y.read (u (Y.read w)) = Y.read w}

instance : Nonempty Y.Behind :=
  ⟨⟨fun e => if h : ∃ w, Y.read w = e then h.choose else Classical.arbitrary _, fun w => by
    have h : ∃ w', Y.read w' = Y.read w := ⟨w, rfl⟩
    simp only [dif_pos h, h.choose_spec]⟩⟩
instance : Fintype Y.Behind := by
  have : Finite G.Expansion := inferInstance
  exact Fintype.ofFinite _

/-- What the layer draws: a digest for each coin, pages under each key, and pages behind the answers for each coin. -/
abbrev Draws := (G.Dg × G.K.Λ → G.Dg) × (G.Dg → Fin Y.count → Y.Page) × (G.Dg × G.K.Λ → Y.Behind)

variable {Y} in
/-- The layer, with the digests that were asked. A page under such a digest lies behind the answer for its coin. -/
def layer (τ : Y.Draws) : (c : G.Call ⊕ Y.Raw) → (G.Dg × G.K.Λ → Option G.Dg) →
    Prog G.Call (Call.Ans G) (Two (Call.Ans G) Y.Ans c × (G.Dg × G.K.Λ → Option G.Dg))
  | .inl c, s => (·, s) <$> call c
  | .inr (.inl i), s => pure (τ.1 i, update s i (Option.some (τ.1 i)))
  | .inr (.inr (κ, p)), s => if h : ∃ i, s i = Option.some κ then
      (fun e : G.Expansion × G.Tail => ((τ.2.2 h.choose).1 e p, s)) <$> call (Call.hash (.coin h.choose.1 false h.choose.2))
    else pure (τ.2.1 κ p, s)

variable {Y} in
/-- The environment behind the layer. -/
def layered (τ : Y.Draws) {α : Type} (A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α) : Prog G.Call (Call.Ans G) α :=
  Prod.fst <$> A.serve (layer τ) fun _ => none
end Paging

/-- The call expands a first coin. -/
def Hash.expands : G.Hash → Bool
  | .coin _ false _ => true
  | _ => false

/-- Calls of the hash and steps of honest parties. -/
def Call.active : G.Call → Bool
  | .hash _ | .start .. | .join .. | .reply .. => true
  | _ => false

/-- The code hands calls of the hash on, and it expands at most one first coin in a step of an honest party. -/
def Sparing {σ : Type} (k : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ)) : Prop :=
  (∀ z s, k (.hash z) s = (·, s) <$> call z) ∧ ∀ c s, (k c s).Calls Hash.expands c.active.toNat

/-- The same code over the oracle of `Statement.Real`. -/
def direct {σ : Type} (start : PMF σ) (k : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ)) :
    Env G.Call (Call.Ans G) := ⟨σ × G.oracle.σ, start.bind fun s => G.oracle.start.map (s, ·), under G.oracle.answer k⟩

variable (X : G.Profile) (M : G.Program → G.Matching)

/-- The simulator and the functionality as one piece of code. -/
def joint (c : G.Call) (s : G.Sim × G.Func) : Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Sim × G.Func) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (front X M c s.1).serve (fun | .inl c => user X c | .inr c => adversary M c) s.2

/-- The same behind the layer for own lists that are not sent back. -/
def jointFilled (fill : G.Fill) (c : G.Call) (s : G.Desk × G.Sim × G.Func) :
    Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Desk × G.Sim × G.Func) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (desk X fill c s.1).serve (joint X M) s.2

/-- The first states of the honest parties, of simulator and functionality, and of these behind the layer for own lists. -/
def realStart : PMF G.Real := (real X).start.map (·.1)
@[inherit_doc realStart] def idealStart : PMF (G.Sim × G.Func) := (ideal X M).start.map fun s => (s.1, s.2.1)
@[inherit_doc realStart] def filledStart : PMF (G.Desk × G.Sim × G.Func) := (idealStart X M).map (⟨0, fun _ _ => none⟩, ·)

/-- The input of a start that the party takes. -/
def Paging.taken (Y : G.Paging) : (c : G.Call ⊕ Y.Raw) → Two (Call.Ans G) Y.Ans c → Option G.Name
  | .inl c, a => Call.taken c a
  | .inr _, _ => none

/-- The environment keeps to the counts of `Counts.Bound`, and it makes at most `m` calls for digests and pages. -/
def Counts.Paged (N : Counts) (m : ℕ) {Y : G.Paging} {α : Type} (A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α) : Prop :=
  A.Calls (fun | .inl (.hash _) => true | _ => false) N.hashes ∧
  A.Calls (fun | .inl (.start ..) | .inl (.join ..) | .inl (.reply ..) => true | _ => false) N.steps ∧
  A.Calls (fun | .inl (.draw _) => true | _ => false) N.salts ∧
  A.Calls (fun | .inl (.join ..) | .inl (.verdict ..) => true | _ => false) N.tests ∧
  Few Y.taken N.names A ∅ ∧ A.Calls Sum.isRight m

variable (G) in
/-- The price of pages in one world. At most `n` calls touch a first coin, a digest or a page: each call of the hash, each step of an
honest party and each new call counts once. -/
def pageCost (N : Counts) (m : ℕ) (δ : ℝ) : ℝ :=
  let n : ℝ := N.hashes + N.steps + m
  n ^ 2 / Fintype.card G.Dg + n * δ

end Setting
open Setting

/-- **The same worlds.** Over the oracle of `Statement.Real` the four pieces of code give the real and the ideal world, with own lists
that are sent back and with own lists that are not. -/
def SameCode : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (α : Type)
  (A : Prog G.Call (Call.Ans G) α),
  (direct (realStart X) (engine X)).law A = (real X).law A ∧ (direct (idealStart X M) (joint X M)).law A = (ideal X M).law A ∧
  ∀ fill, (direct (realStart X) (filling X fill)).law A = (realFilled X fill).law A ∧
    (direct (filledStart X M) (jointFilled X M fill)).law A = (idealFilled X fill M).law A

/-- **The four pieces of code are sparing.** -/
def SparingCode : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching),
  Sparing (engine X) ∧ Sparing (joint X M) ∧ ∀ fill, Sparing (filling X fill) ∧ Sparing (jointFilled X M fill)

/-- **The step from pages.** For sparing code the world with pages lies within the price of pages of the world with none behind the
layer. The environment behind the layer keeps to the counts, with the new calls among the calls of the hash. -/
def PagedStep : Prop := ∀ (G : Setting) (σ : Type) (start : PMF σ)
  (k : (c : G.Call) → σ → Prog G.Hash (Hash.Ans G) (Call.Ans G c × σ)), Sparing k →
  ∀ (Y : G.Paging) (δ : ℝ), Y.Near δ → ∀ (α : Type) (A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α) (N : Counts) (m : ℕ),
  N.Paged m A →
    statDist ((Y.world start k).law A) ((unif Y.Draws).bind fun τ => (direct start k).law (Paging.layered τ A)) ≤
      G.pageCost N m δ ∧
    ∀ τ, Counts.Bound { N with hashes := N.hashes + m } (Paging.layered τ A)

/-- **Theorem 1 with the first coin through pages.** The bound of `Realizes` holds with the new calls among the calls of the hash, and
with the price of pages for each world. -/
def RealizesPaged : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (Y : G.Paging) (δ : ℝ), Y.Near δ → ∀ (α : Type) (A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α) (N : Counts) (m : ℕ),
  N.Paged m A →
    statDist ((Y.world (realStart X) (engine X)).law A) ((Y.world (idealStart X M) (joint X M)).law A) ≤
      bound X { N with hashes := N.hashes + m } k link + 2 * G.pageCost N m δ

/-- **The same with own lists that are not sent back,** for each rule `fill`. -/
def RealizesPagedFilled : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) → ∀ (fill : G.Fill)
  (Y : G.Paging) (δ : ℝ), Y.Near δ → ∀ (α : Type) (A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α) (N : Counts) (m : ℕ),
  N.Paged m A →
    statDist ((Y.world (realStart X) (filling X fill)).law A) ((Y.world (filledStart X M) (jointFilled X M fill)).law A) ≤
      bound X { N with hashes := N.hashes + m } k link + 2 * G.pageCost N m δ

/-- **At the sizes of `AtSize` or `AtSizePaired`,** with `δ = 2⁻²⁶⁰` and the new calls among the capped calls of the hash, both
bounds are under `2⁻¹²⁰ + 2⁻¹²⁹`. -/
def PagedAtSize : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ l, (G.Sized l ∨ G.Paired l) → G.Rings l X.used → ∀ Y : G.Paging, Y.Near (1 / 2 ^ 260) →
  ∀ (α : Type) (A : Prog (G.Call ⊕ Y.Raw) (Two (Call.Ans G) Y.Ans) α) (N : Counts) (m : ℕ), N.Paged m A →
  Counts.Capped { N with hashes := N.hashes + m } X →
    statDist ((Y.world (realStart X) (engine X)).law A) ((Y.world (idealStart X M) (joint X M)).law A) < 1 / 2 ^ 120 + 1 / 2 ^ 129 ∧
    ∀ fill, statDist ((Y.world (realStart X) (filling X fill)).law A) ((Y.world (filledStart X M) (jointFilled X M fill)).law A) <
      1 / 2 ^ 120 + 1 / 2 ^ 129

end SeedEngine
