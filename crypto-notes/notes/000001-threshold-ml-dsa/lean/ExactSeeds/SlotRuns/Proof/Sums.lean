import ExactSeeds.SlotRuns.Proof.Sched
import ExactSeeds.SlotRuns.Proof.Parts
import ExactSeeds.SlotRuns.Proof.SumsTotal
import ExactSeeds.SlotRuns.Proof.SumsTruth
import ExactSeeds.SlotRuns.Proof.SumsReadsView
import SeedEngine.Proof.SharingTools
import ExactSeeds.Proof.RulesStep
import ExactSeeds.Proof.LinesSlot
/-! Sums of honest terms, what terms read, and true replies as the ideal engine gives them. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Setup
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof (chalOf hintOf stepAt HasSent Has)
open SeedEngine (Meets)
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {X : Setup} {u u' u₀ v : X.G.Sight} {e : X.G.Msg} {y : X.G.Dg × X.G.Coins} {a a' g : ℕ} {z : X.G.Spot} {k k' : Check} {c : Rg}

variable {μ : X.G.Streams} {m m' : X.Mem} {st st' : X.St} {V V' : X.Vals} {j : X.G.H}
theorem sum_terms (h : X.Grown u) (f : Fit u.req) {a : Fin X.G.most} (q : u.Holds X.t a z) (n : ¬ z.Packed) :
    ∑ j ∈ u.senders X.t a z \ X.C, (X.own μ m st u j).t a z =
      (X.vals μ m st).truth (u.seen a) u.one z + offset X.C X.A X.t m u a z :=
  Total.sum_terms h f q n
/-- The points of a bundle lie on one polynomial of degree under the number of online parties, whose values on the slots join the true
replies. -/
theorem packet_poly (h : X.Grown u) (f : Fit u.req) {n} (b : (u.bundle X.t c n).Nonempty) : ∃ g : Polynomial (X.G.P c),
    g.degree < #u.req.O ∧
    (∀ s, g.eval ((X.G.slots c).a s) =
      u.joined X.t c n (fun a x => X.G.up c ((X.vals μ m st).truth (u.seen a) u.one (.plain c x))) s) ∧
    ∀ j ∈ u.req.O, g.eval ((X.G.pts c).x j) =
      if j ∈ X.C then packet X.A X.t (m.named j) m.streams u j c n else (X.own μ m st u j).p c n :=
  have _ := h; Total.packet_poly f b
theorem sum_factors (h : X.Grown u) (f : Fit u.req) (q : u.check X.t = some (k, a)) (i) :
    ∑ j ∈ u.req.O \ X.C, (X.own μ m st u j).κ c i = (X.vals μ m st).tested u k a c i :=
  have _ := h; Total.sum_factors f q i
theorem sum_toward (h : X.Grown u) (f : Fit u.req) (q : u.check X.t = some (k, a)) (w : u.Tests X.t c)
    (n : ∀ i, (X.vals μ m st).tested u k a c i = 0) (l : X.G.H) :
    ∑ j ∈ u.req.O \ X.C, (X.own μ m st u j).b l c = offsetTo X.C X.A X.t m u l c :=
  have _ := h; Total.sum_toward f q w n l
/-- The wires that a run reads for the attempt at position `a`. -/
def Reads (u : X.G.Sight) (a : ℕ) (c : Rg) (w : Wire c) : Prop := (Wire.batch c w = none ∨
  ∃ x ∈ (u.seen a).name :: (u.seen a).kept :: (u.seen a).fresh :: u.req.gates, Wire.batch c w = some x.1) ∧
  ∀ x, topName c w = some x → x = (u.seen a).name
/-- Two lists of values agree on all that a run reads. -/
def Alike (u : X.G.Sight) (V V' : X.Vals) : Prop := ∀ a < u.req.attempts.length,
  (∀ c w, Reads u a c w → V.val c w = V'.val c w) ∧ V.t.mask (u.seen a).tag = V'.t.mask (u.seen a).tag
theorem truth_congr (h : X.Grown u) (s : Alike u V V') (q : u.Holds X.t a z) :
    V.truth (u.seen a) u.one z = V'.truth (u.seen a) u.one z :=
  Congr.truth_congr h s q
theorem luck_congr (h : X.Grown u) (t : X.Takes u e y) (s : Alike u V V') : V.Luck u e y ↔ V'.Luck u e y :=
  Congr.luck_congr h t s
theorem own_congr (h : X.Grown u) (s : Alike u (X.vals μ m st) (X.vals μ m' st'))
    (n : ∀ a < u.req.attempts.length, (∀ c w, Reads u a c w → ∀ l, m.named l c w = m'.named l c w) ∧
      m.streams.blind (u.seen a).tag = m'.streams.blind (u.seen a).tag)
    (p : m.streams.pad = m'.streams.pad ∧ m.streams.verdict = m'.streams.verdict ∧ m.streams.cover = m'.streams.cover) :
    X.own μ m st u j = X.own μ m' st' u j :=
  Congr.own_congr h s n p
/-- Rows are zero exactly if the replies under the check are true. -/
theorem rows_iff (s : X.G.Seen) (one short : Bool) : V.Rows s short k c ↔
    ∀ x, Covers short k c x → V.truth s one (.plain c x) = s.got (.plain c x) :=
  Truth.rows_iff s one short
section Ideal
variable (s : X.G.Seen) (one : Bool) (p : st.values.parts s.name = (s.kept, s.fresh))
include p
theorem truth_top (i b) : (X.vals μ m st).truth s one (.plain .two (.top i b)) = bitOf (X.topOf s.name st.values i) b :=
  Truth.truth_top s one i b
theorem truth_shift (x : Seat X.Γ.σ) (δ : ℕ → Fp) (d : ∀ h : Fin x.1.height, δ h = if X.Γ.fast then 0 else
      s.got (.plain .short (.fetch x h)) - (X.vals μ m st).truth s one (.plain .short (.fetch x h))) :
    (X.vals μ m st).truth s one (.plain .short (.shift x)) = (st.values.slots s.name x.1 x.2).shift x.1 (shiftsOf X.s s.c x.1) δ :=
  Truth.truth_shift s one p x δ d
theorem truth_mark (x : Seat X.Γ.σ) (hot : ∃ l < 32, (st.values.slots s.name x.1 x.2).B = unit (some l)) :
    (X.vals μ m st).truth s one (.plain .two (.mark x)) = (st.values.slots s.name x.1 x.2).mark (s.got (.plain .short (.shift x))) :=
  Truth.truth_mark s one p x hot
theorem truth_low (i) : (X.vals μ m st).truth s one (.plain .long (.low i)) =
    ((both (X.A.app (modq (st.values.nonce s.name)) i) : Fq) - (s.tops i).val) * (16 : Fq)⁻¹ + (scale s.c X.s.2 i : ℤ) +
      (st.values.gate s.gate i : ℤ) :=
  Truth.truth_low s one p i
theorem truth_release (i) : (X.vals μ m st).truth s one (.plain .long (.release i)) =
    (modq (st.values.nonce s.name) + scale s.c (modq X.s.1)) i :=
  Truth.truth_release s one p i
end Ideal
theorem truth_band (s : X.G.Seen) (one : Bool) (i) : (X.vals μ m st).truth s one (.plain .long (.band i)) =
    if i ∈ s.doubt then ((st.values.gate s.gate i : ℤ) : Fq) else 0 :=
  Truth.truth_band s one i
/-- Open in a slot with no product has the true reply zero. -/
theorem truth_idle (s : X.G.Seen) (one : Bool) {n} (h : ¬ s.lay.1.Busy X.Γ.σ c n) : V.truth s one (.opened c n) = 0 :=
  Truth.truth_idle s one h
/-- Four bits give a value of the high bits back. -/
theorem tops_iff (s : X.G.Seen) (w : Tops) : s.tops = w ↔ ∀ i b, s.got (.plain .two (.top i b)) = bitOf (w i) b :=
  Truth.tops_iff s w
end ExactSeeds.SlotRuns.Proof.Setup
