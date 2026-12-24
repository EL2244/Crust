import Refine.Yedoma.Statement.Give
import ExactSeeds.SlotRuns.Statement.Forms
/-! # The points that a party gives are the parts of the model on slots

The model on slots gives a party one hand for each slot of the engine, and a form has one part in each slot. Here a view of this model
reads an attempt in the slots in which the crate keeps it, and the vectors that a party gives in a slot are the part of the form there, or
its factors. That the program wants them in this slot is the text of Statement/Script.lean, from which givenIn is read. The masks of Fetch,
bundles, covers, checks and senders are not tied. -/
noncomputable section
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.ExactSeeds SlotRuns
open Common (Fq q)
open Script (plain)

variable {p : Profile} {G : SlotRuns.Engine p.model} (num : G.Sl ≃ Fin p.slots) (x : G.Seen)
/-- The view reads the attempt t in the slots of the crate, which num counts. No place modulo q is packed, and Low reads A y. -/
structure Lies (t : Try) : Prop where
  plain : (num G.base).val = 0 ∧ G.direct = false ∧ ∀ y, ¬ G.packs .long y
  top : ∀ k b, (num (x.lay.1.top k b)).val = k.val / upTo 1536 p.slots
  short : ∀ P j, (num (x.lay.1.short P j)).val = p.shortSlot t.facts.index[Script.number P]! j ∧ x.lay.1.zeta P j = x.lay.1.short P j
  bits : ∀ P j, (num (x.lay.1.table P j)).val = t.facts.bits[Script.number P]! ∧ x.lay.1.lam P j = x.lay.1.table P j
  nonce : ∀ i, (num (x.lay.1.nonce i)).val = if i.val < 768 then t.facts.long.1 else t.facts.long.2
  low : ∀ k, x.lay.1.low k = G.base ∧ x.gateAt k = G.base
  chal : x.c = chal t.c
/-- The lane of bit b of place k among the bits of w₁ in slot r. -/
def topLane (p : Profile) (r k b : ℕ) : ℕ := (p.top r).2 * b + (k - (p.top r).1)
/-- The hands u hold the points of the share k and of the items h, each in the slot in which the view reads it. -/
structure Holds (u : G.Hands) (z : ℕ → G.E) (k : Share) (h : Held) : Prop where
  long : (∀ i, (u G.base).wire .long (.key₁ i) = vector q 5 k.long i) ∧
    ∀ i, (u G.base).wire .long (.key₂ i) = vector q 6 (k.long.drop 1280) i
  short : ∀ t, (∀ i, (u t).wire .short (.key₁ i) = vector 1021 5 k.short[(num t).val]! i) ∧
    ∀ i, (u t).wire .short (.key₂ i) = vector 1021 6 (k.short[(num t).val]!.drop 1280) i
  nonce : ∀ i, (u (x.lay.1.nonce i)).wire .long (x.nonceWire i) = vector q 5 (h.kept.y ++ h.fresh.y) i
  top : ∀ k b, let t := x.lay.1.top k b
    (u t).wire .two (.top x.name k b) = point z p.degree h.low.w1[(num t).val]! (topLane p (num t).val k b)
  seats : ∀ P, ∀ j < p.model.σ.count P,
    let (y, v, w) := (h.near (Script.number P), (u (x.lay.1.short P j)).wire .short, (u (x.lay.1.table P j)).wire .two)
    (∀ c < P.width, v (.b (x.owner P) P j c) = (y.b[P.width * j + c]! : ℕ)) ∧
    (∀ c < P.height, v (.a (x.owner P) P j c) = (y.a[P.height * j + c]! : ℕ)) ∧ v (.zeta (x.owner P) P j) = (y.zeta[j]! : ℕ) ∧
    HoldsTables z p.degree y (p.model.σ.count P) j (fun a => w (.rows (x.owner P) P j a)) (fun b => w (.columns (x.owner P) P j b))
      (w (.lam (x.owner P) P j))
/-- The slots, by number, in which the script wants points for a place. -/
def givenIn (p : Profile) (t : Try) : (c : Rg) → Shares.Place p.model.σ c → ℕ → Prop
  | .two, .top k _, r => r = k.val / upTo 1536 p.slots
  | .two, .mark e, r => r = t.facts.bits[Script.number e.1]!
  | .short, .fetch e _, r | .short, .shift e, r => e.2.val ∈ t.facts.heldIn p (Script.number e.1) r
  | .long, .band _, r => r = 0
  | .long, _, r => r ∈ t.facts.slots

/-- **In each slot these points are the parts of the forms of the model on slots, or their factors**, for hands u that hold the party's
points and a view x that holds the replies, and the parts of a place in other slots are zero. In the clause on dots, slot j of the test is entry i among those in slot r of the engine,
and v holds the points of the vectors e, b and l that the party gives and of the kept vector w. -/
def GivesOnSlots : Prop := ∀ [Engine] (k : Share) (s : Script) (held : List Held) (gate : List ℕ) (a : ℕ)
    (G : SlotRuns.Engine s.p.model) (num : G.Sl ≃ Fin s.p.slots) (x : G.Seen) (u : G.Hands) (z : ℕ → G.E) (σ : G.Sl),
  let (t, h, m, r, A) := (s.tries[a]!, held[a]!, s.p.degree, (num σ).val, Fips204.toMat k.group.A)
  let given := points k m s held gate
  h.Fits s.p → Lies num x t → Holds num x u z k h →
  (∀ c y, ¬ givenIn s.p t c y r → x.part A u c y σ = 0) ∧
  (∀ first n T, given (.top a r first n) = .inl T → ∀ i < n, ∀ (κ : Fin (6 * 256)) (b : Fin 4), givenIn s.p t .two (.top κ b) r → first + i = topLane s.p r κ b →
    point z m T i = x.part A u .two (.top κ b) σ) ∧
  (∀ P E, given (.shifts a (Script.number P) r) = .inr E → ∀ c d, P.width * c + d < (partShape (Script.number P)).places →
    (E[P.width * c + d]! : ℕ) = x.shifts (u σ) P c d) ∧
  (∀ (e : Seat s.p.model.σ) I O Z i, let (P, j) := (e.1, e.2.val)
    let cols := (t.facts.heldIn s.p (Script.number P) r).length
    (t.facts.heldIn s.p (Script.number P) r)[i]? = some j → given (.inner a (Script.number P) r) = .inr I → given (.outer a (Script.number P) r) = .inr O →
    given (.masks a (Script.number P) r) = .inr Z → (Z[i]! : ℕ) = x.less A u .short (.shift e) 0 σ ∧
    ∀ (v : Usize → ℕ → Fp) E b l w, (∀ c, v b c = (I[c]! : ℕ)) → (∀ c, v l c = (O[c]! : ℕ)) →
      let fetch (g : ℕ) := dotAt v (plain E P.width) (plain b P.width) ⟨1, P.height, cols, P.width⟩ (P.height * P.width) (cols * P.width) (g * cols + i)
      ((∀ g < P.height, ∀ c < P.width, v E (P.width * g + c) = x.shifts (u σ) e.1 g c) →
        (∀ g : Fin e.1.height, fetch g = x.crossAt u false .short (.fetch e g) σ) ∧
        ∑ g ∈ Finset.range P.height, (plain l 0).at v (P.height * cols) cols 0 g i * fetch g = x.crossAt u true .short (.shift e) σ) ∧
      ((∀ g : Fin e.1.height, v w (g * cols + i) = x.fetched (u σ) e g) →
        dotAt v (plain l 0) (plain w 0) ⟨cols, 1, 1, P.height⟩ (P.height * cols) (P.height * cols) i = x.crossAt u false .short (.shift e) σ)) ∧
  (∀ (e : Seat s.p.model.σ) L R M, let (part, n, j) := (Script.number e.1, s.p.model.σ.count e.1, e.2.val)
    givenIn s.p t .two (.mark e) r → t.parts[part]!.v.length = n → x.got (.plain .short (.shift e)) = (t.parts[part]!.v[j]! : ℕ) →
    given (.mark a part 0) = .inl L → given (.mark a part 1) = .inl R → given (.mark a part 2) = .inl M →
    (∀ i : Fin 3, x.markPair (u σ) e i = (point z m L (n * i + j), point z m R (n * i + j))) ∧
      ∑ i : Fin 3, point z m L (n * i + j) * point z m R (n * i + j) + point z m M j = x.part A u .two (.mark e) σ) ∧
  (∀ first n V, given (.release a r first n) = .inr V → ∀ i < n, ∀ κ : Fin (5 * 256), κ.val = first + i →
    (V[i]! : Fq) = x.part A u .long (.release κ) σ) ∧
  ((∀ i, (u G.base).wire .long (.gate x.gate i) = vector q 6 gate i) →
    ((∀ i, ((x.tops i).val : Fq) = vector q 6 t.w1 i) → ∀ first n V, given (.low a r first n) = .inr V →
      ∀ i < n, ∀ κ : Fin (6 * 256), κ.val = first + i → (V[i]! : Fq) = x.part A u .long (.low κ) σ) ∧
    ∀ first n M, given (.band first n) = .inr M → first + n ≤ s.doubts.length → r = 0 → ∀ i < n, ∀ κ ∈ x.doubt,
      κ.val = s.doubts[first + i]! → (M[i]! : Fq) = x.part A u .long (.band κ) σ)

/-- Each element is a sum of the first m images z. -/
def Spans {R : Type} [CommRing R] (z : ℕ → R) (m : ℕ) : Prop := ∀ e : R, ∃ f : ℕ → Bool, e = ∑ c ∈ Finset.range m, ((f c).toNat : R) * z c
/-- What all know of the attempt with these items, as Pool.facts reads it. -/
def Held.facts (h : Held) : Facts := ⟨h.low.origin.rid, [h.low.origin.index, h.kept.origin.index, h.fresh.origin.index],
  [h.low.near.slot, h.kept.near.slot, h.fresh.near.slot], h.kept.new.slot, h.fresh.new.slot⟩
/-- The vectors of the share and the items have their shapes. -/
structure Shaped (p : Profile) (k : Share) (h : Held) : Prop where
  share : Residues q 2816 k.long ∧ k.short.length = p.slots ∧ ∀ l ∈ k.short, Residues 1021 2816 l
  items : h.Fits p

/-- **All tables are held by some items** of the crate's shape, in all slots of the test at once and whatever stands past the 34 and 32
entries, if the images span the ring of points, as they can in the field of the profile's degree. -/
def TablesMet : Prop := ∀ p : Profile, p.Valid → (∃ z : ℕ → GaloisField 2 p.degree, Spans z p.degree) ∧
  ∀ (R : Type) [CommRing R] (z : ℕ → R), Spans z p.degree → ∀ (P : ExactSeeds.Part) (rows columns : ℕ → ℕ → R) (mark : ℕ → R),
    ∃ y : Near, y.Fits p (partKind (Script.number P)) ∧
      ∀ j < p.model.σ.count P, HoldsTables z p.degree y (p.model.σ.count P) j (rows j) (columns j) (mark j)

/-- **The premises on slots hold together.** The profile of 25 holders on nine slots is valid. For each valid profile on slots with a
round of approval, a valid engine of the model packs Top and Fetch, some view lies as each attempt does and holds its replies, and for
all hands of this engine the points that this view reads are those of some share, gate and items of this attempt. -/
def SlotsMet : Prop := (⟨25, 8, 25, 25, 9, 9, true, true, true, .None⟩ : Profile).Valid ∧
  ∀ p : Profile, p.Valid → 1 < p.slots → p.approval → ∃ (G : SlotRuns.Engine p.model) (num : G.Sl ≃ Fin p.slots) (z : ℕ → G.E),
    G.Valid ∧ Nat.card G.E = 2 ^ p.degree ∧ Spans z p.degree ∧ (∀ k b, G.packs .two (.top k b)) ∧ (∀ e g, G.packs .short (.fetch e g)) ∧
    ∀ (t : Try) D, t.facts.Fits p → (∀ w ∈ t.w1, w < 16) → ∃ x : G.Seen, Lies num x t ∧ x.doubt = D ∧
      (∀ i, ((x.tops i).val : Fq) = vector q 6 t.w1 i) ∧
      (∀ e, x.got (.plain .short (.shift e)) = (t.parts[Script.number e.1]!.v[e.2.val]! : ℕ)) ∧
      ∀ (u : G.Hands) g me, ∃ k h gate, k.group = g ∧ k.me = me ∧ h.facts = t.facts ∧ Shaped p k h ∧ Residues q 1536 gate ∧ Holds num x u z k h ∧
        ∀ i, (u G.base).wire .long (.gate x.gate i) = vector q 6 gate i

end Refine.Yedoma.Sign
