import ExactSeeds.Robust.Proof.SchedTruth
import ExactSeeds.Robust.Proof.SumsTruth
import ExactSeeds.Robust.Proof.SumsReadsView
import ExactSeeds.Robust.Proof.SumsTotal
/-! Sums of honest terms, what terms read, and true replies as the ideal engine gives them. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Setup
open Classical Finset Function Common Engine Relation
open Shares (Rg Seat Place Product Wire)
open SeedEngine (Meets)
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}
  {x x' : X.G.Test} {r : Request X.Γ}
variable {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {V V' : X.Vals} {j : X.G.H}

/-- A corrupt party's message and entry read known streams and named points only. -/
theorem own_corrupt (h : X.C ⊆ X.G.plus.1) (q : j ∈ X.C) : X.points μ m st j = m.store j := Total.own_corrupt q
/-- The terms of all senders of an unpacked element add up to its true value. -/
theorem sum_terms (h : X.Grown u) (f : Fit u) {e : X.G.Elem c} (q : u.Sends X.t e) (n : ¬ IsBare e) (n' : ∀ i, e ≠ .packed i) :
    ∑ j ∈ u.O, X.own μ m st u j c e = carried u ((X.vals μ m st).truth u) e 0 := Total.sum_terms f q n n'
/-- The terms of all senders of a bundle decode to its true values on its slots. -/
theorem packed_terms (h : X.Grown u) (f : Fit u) {n} (q : u.Sends X.t (.packed n : X.G.Elem c)) :
    ∀ s ∈ u.zone X.t (.packed n : X.G.Elem c), (X.G.slots c).decode u.O (fun j => X.own μ m st u j c (.packed n)) s =
      carried u ((X.vals μ m st).truth u) (.packed n) s := Total.packed_terms f q
/-- A bare point lies on the polynomial through the true value and the points of `C⁺`. -/
theorem bare_point (h : X.Grown u) {w} (q : u.Sends X.t (.bare w : X.G.Elem c)) :
    X.own μ m st u j c (.bare w) = ∑ p ∈ u.places X.t (.bare w), (X.G.pts c).fill ((X.G.slots c).a (u.home c p)) X.G.plus.1
      (u.factor X.t p (.bare w) * X.G.up c ((X.vals μ m st).truth u p.1 (.plain c p.2)))
      (fun l => u.message X.A X.t l (m.store l) c (.bare w)) j := Total.bare_point q
theorem sum_factors (h : X.Grown u) (f : Fit u) (q : u.check X.t = some x) (i) :
    ∑ j ∈ u.O \ X.C, (X.ownEntry μ m st u x j).e c i = (X.vals μ m st).tested x u.last c i := Total.sum_factors f q i
theorem sum_entries (h : X.Grown u) (f : Fit u) (q : u.check X.t = some x) (n : ∀ i, (X.vals μ m st).tested x u.last c i = 0) :
    ∑ j ∈ u.O \ X.C, (X.ownEntry μ m st u x j).t c = -∑ l ∈ X.C ∩ u.O, u.entry X.A x l (m.store l) c := Total.sum_entries f q n
/-- The attempt of a wire whose value reads the whole nonce. -/
def topName : (c : Rg) → Wire c → Option Name | .two, .top x .. => some x | _, _ => none
/-- The gates that a view may read for the attempt at position `a`. -/
def gates (u : X.G.Sight) (a : ℕ) : List Name := u.key.elim (·.gates) fun l => (l[a]?.map (·.req.gates)).getD []
/-- The wires that a view reads for the attempt at position `a`. -/
def Reads (u : X.G.Sight) (a : ℕ) (c : Rg) (w : Wire c) : Prop := (Shares.Wire.batch c w = none ∨
  ∃ x ∈ (u.seen a).name :: (u.seen a).kept :: (u.seen a).fresh :: gates u a, Shares.Wire.batch c w = some x.1) ∧
  ∀ x, topName c w = some x → x = (u.seen a).name
/-- Two lists of values agree on all that a view reads. -/
def Alike (u : X.G.Sight) (V V' : X.Vals) : Prop := ∀ a < u.count,
  (∀ c w, Reads u a c w → V.val c w = V'.val c w) ∧ V.t.mask (u.seen a).tag = V'.t.mask (u.seen a).tag
theorem truth_congr (h : X.Grown u) (s : Alike u V V') (q : u.Holds X.t a z) : V.truth u a z = V'.truth u a z :=
  Congr.truth_congr h s q
theorem true_congr (h : X.Grown u) (s : Alike u V V') (q : u.check X.t = some x) : V.True x c ↔ V'.True x c :=
  Congr.true_congr h s q
theorem hidden_congr (h : X.Grown u) (s : Alike u V V') : V.Hidden u ↔ V'.Hidden u := Congr.hidden_congr h s
theorem luck_congr (h : X.Grown u) (t : X.Takes u e y) (s : Alike u V V') : V.Luck u e y ↔ V'.Luck u e y :=
  Congr.luck_congr h t s
/-- Two stores agree on all that a view reads. -/
def Agree (u : X.G.Sight) (h h' : X.G.Store) : Prop := (∀ a < u.count, (∀ c w, Reads u a c w → h.wire c w = h'.wire c w) ∧
  h.mask (u.seen a).tag = h'.mask (u.seen a).tag ∧ ∀ i, h.blind ((u.seen a).tag, i) = h'.blind ((u.seen a).tag, i)) ∧
    h.word = h'.word ∧ h.tally = h'.tally
theorem message_congr (h : X.Grown u) {s s' : X.G.Store} (q : Agree u s s') : u.message X.A X.t j s = u.message X.A X.t j s' :=
  Congr.message_congr h q
theorem entry_congr (h : X.Grown u) {s s' : X.G.Store} (q : Agree u s s') (p : u.check X.t = some x) :
    u.entry X.A x j s = u.entry X.A x j s' ∧ ∀ c i, x.tested X.A s u.last c i = x.tested X.A s' u.last c i :=
  Congr.entry_congr h q p
theorem points_congr (s : Alike u (X.vals μ m st) (X.vals μ m' st'))
    (n : ∀ a < u.count, (∀ c w, Reads u a c w → ∀ l, m.named l c w = m'.named l c w) ∧
      ∀ i, m.streams.blind ((u.seen a).tag, i) = m'.streams.blind ((u.seen a).tag, i))
    (p : m.streams.word = m'.streams.word ∧ m.streams.tally = m'.streams.tally) : Agree u (X.points μ m st j) (X.points μ m' st' j) :=
  Congr.points_congr s n p
/-- A row is zero exactly if the reply is true. At a Shift of degree three this needs the rows of its Fetch. -/
theorem rows_iff (h : X.Grown u) (l : a < u.count) : V.Rows (u.test k a) c ↔
    ∀ i w, (u.test k a).covers i c w → V.plain ((u.test k a).seen i) u.full c w = ((u.test k a).seen i).got (.plain c w) :=
  Truth.rows_iff u.full
section Ideal
variable (s : X.G.Seen) (cubic : Bool) (p : st.values.parts s.name = (s.kept, s.fresh))
include p
theorem truth_top (i b) : (X.vals μ m st).plain s cubic .two (.top i b) = Shares.bitOf (X.topOf s.name st.values i) b :=
  Truth.truth_top s cubic i b
theorem truth_shift (x : Seat X.Γ.σ) (δ : ℕ → Fp) (d : ∀ h : Fin x.1.height, δ h = if cubic then 0 else
      s.got (.plain .short (.fetch x h)) - (X.vals μ m st).plain s cubic .short (.fetch x h)) :
    (X.vals μ m st).plain s cubic .short (.shift x) = (st.values.slots s.name x.1 x.2).shift x.1 (shiftsOf X.s s.c x.1) δ :=
  Truth.truth_shift s cubic p x δ d
theorem truth_mark (x : Seat X.Γ.σ) (hot : ∃ l < 32, (st.values.slots s.name x.1 x.2).B = unit (some l)) :
    (X.vals μ m st).plain s cubic .two (.mark x) = (st.values.slots s.name x.1 x.2).mark (s.got (.plain .short (.shift x))) :=
  Truth.truth_mark s cubic p x hot
theorem truth_low (i) : (X.vals μ m st).plain s cubic .long (.low i) =
    ((both (X.A.app (modq (st.values.nonce s.name)) i) : Fq) - (s.tops i).val) * (16 : Fq)⁻¹ + (scale s.c X.s.2 i : ℤ) +
      (st.values.gate s.gate i : ℤ) :=
  Truth.truth_low s cubic p i
theorem truth_release (i) : (X.vals μ m st).plain s cubic .long (.release i) =
    (modq (st.values.nonce s.name) + scale s.c (modq X.s.1)) i :=
  Truth.truth_release s cubic p i
end Ideal
theorem truth_band (s : X.G.Seen) (cubic : Bool) (i) : (X.vals μ m st).plain s cubic .long (.band i) =
    if i ∈ s.doubt then ((st.values.gate s.gate i : ℤ) : Fq) else 0 :=
  Truth.truth_band s cubic i
/-- Open in a slot with no product has the true reply zero. -/
theorem truth_idle {n} (h : ¬ x.Busy c n) : V.opened x c n = 0 :=
  Truth.truth_idle h
/-- Four bits give a value of the high bits back. -/
theorem tops_iff (s : X.G.Seen) (w : Tops) : s.tops = w ↔ ∀ i b, s.got (.plain .two (.top i b)) = Shares.bitOf (w i) b :=
  Truth.tops_iff s w
end ExactSeeds.Robust.Proof.Setup
