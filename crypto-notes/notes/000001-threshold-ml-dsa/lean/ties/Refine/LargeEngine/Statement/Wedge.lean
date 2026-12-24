import Refine.LargeEngine.Statement.Supply
import Refine.LargeEngine.Statement.Keys
/-! # The wedge dealing

Section 6 of specs/large-engine.md, on keys of three: values that three holders share, the drafts that follow from them, and the two lists
of a dealer. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Common (Bytes)

/-- The degree e of a wire, and the words s of a deal. -/
def degreeIn (t : Terms) (κ : Kind) : ℕ := t.f.val + slotsOf t κ - 1
def perDeal (t : Terms) (κ : Kind) : ℕ := t.n.val - degreeIn t κ - 2
/-- The wedge serves gates and all wires but packed plain and level ones. -/
def Wedges (κ : Kind) : Prop := (∃ s, κ = .Wire s ∧ s ≠ .Plain ∧ s ≠ .Level) ∨ κ = .Gate
def Serves (t : Terms) (κ : Kind) (words : ℕ) : Prop := Wedges κ ∧ 2 ≤ perDeal t κ ∧ perDeal t κ ≤ 2 * words
/-- The s receivers with a correction from dealer j. -/
def tied (t : Terms) (κ : Kind) (j : ℕ) : List ℕ :=
  (List.range t.n.val).filter fun l => degreeIn t κ < l ∧ l ≠ max j (degreeIn t κ + 1)
/-- The values that a dealer lists on one column of receiver number i. -/
def listedAt (words s i : ℕ) : ℕ := words / s * i + min i (words % s)
/-- One stream for each key of three. -/
def trioTaps (t : Terms) (me : ℕ) (keys : List Bytes) (rid : Bytes) : List Source :=
  (keys.zip (groupsOf t.n.val me)).map fun x => (prf x.1 "large-engine/wedge" (rid ++ x.2.flatMap fun j => le 1 (numberAt t j)), 0)
/-- x with the planes of y added from plane r and lane a on. -/
def Grid.addRows (x : Grid) (r a : ℕ) (y : Grid) : Grid := ⟨x.planes, x.count, fun c i =>
  x.val c i + if r ≤ c ∧ c < r + y.planes ∧ a ≤ i ∧ i < a + y.count then y.val (c - r) (i - a) else 0⟩
/-- The values at further points of the polynomials through the first nodes holders. In a span of lanes whose dealer is one of these, the
next holder takes its place, and x gets the dealer's point. It gives the values and x. -/
def extend (ρ : Ring) (x : Grid) (weights : List (Pt ρ)) (nodes : ℕ) (spans : List (ℕ × ℕ × ℕ)) : Grid × Grid :=
  let w := coords ρ
  let gap := (x.rows (nodes * w) w).addScaled ((expand ρ (weights.take nodes) nodes).times (x.rows 0 (nodes * w))) (-1)
  let x := spans.foldl (init := x) fun x y => if y.2.2 < nodes then
    x.addRows (y.2.2 * w) y.1 ((expand ρ [Ring.inverse (weights.getD y.2.2 0)] 1).times (gap.part y.1 y.2.1)) else x
  ((expand ρ weights nodes).times (x.rows 0 (nodes * w)), x)

namespace Pool
variable (p : Pool) (me : ℕ)
/-- The rows that a party forms: its own row of each other dealer, and all rows of its own deals. -/
def blocks : List (ℕ × ℕ) := ((List.range p.t.n.val).filter fun k => k ≠ me ∧ p.Deals k).map (·, me) ++
  ((List.range p.t.n.val).filter fun a => a ≠ me ∧ p.Deals me).map (me, ·)
/-- The stream of a group gives one plane to each member that deals, in turn. -/
def drawTrio (count : ℕ) (g : List ℕ) (s : Source) : Option (List (List ℕ) × Source) :=
  g.foldlM (init := ([], s)) fun x j =>
    if p.Deals j then (fun y => (x.1 ++ [y.1], y.2)) <$> drawPlane p.ρ (bitsOf p.ρ) count x.2 else some (x.1 ++ [[]], x.2)
end Pool
/-- Value i of the plane that the group of j, a and b gives to dealer j, for a under b, and else zero. -/
def shared (groups : List (List ℕ × List (List ℕ))) (j a b i : ℕ) : ℤ :=
  (groups.map fun g => ((g.1.zip g.2).map fun y => if y.1 = j ∧ g.1.erase j = [a, b] then ((y.2.getD i 0 : ℕ) : ℤ) else 0).sum).sum
/-- The rows, block by block, with the values W_ab = - W_ba, and the streams after them. -/
def Pool.wedgeRows (p : Pool) (me deals : ℕ) (s : List Source) : Option (Grid × List Source) := do
  let (w, groups) := (coords p.ρ, groupsOf p.t.n.val me)
  let got ← (groups.zip s).mapM fun x => p.drawTrio (w * deals) x.1 x.2
  let W := shared (groups.zip (got.map (·.1)))
  pure (⟨p.t.n.val * w, (p.blocks me).length * deals, fun k l =>
    let (y, i) := ((p.blocks me).getD (l / deals) (0, 0), k % w * deals + l % deals)
    W y.1 y.2 (k / w) i - W y.1 (k / w) y.2 i⟩, got.map (·.2))
/-- **Drafts on the words of all dealers.** A dealer also lists, and gets the slots of its words. It gives the pile, the slots, the list and
the streams. -/
def Pool.wedge (p : Pool) (κ : Kind) (me : ℕ) (pile : Grid) (s : List Source) : Option (Grid × Option Grid × Bits × List Source) := do
  let (t, w, words) := (p.t, coords p.ρ, p.words)
  let (nodes, each) := (degreeIn t κ + 1, perDeal t κ)
  let (deals, blocks) := (upTo words each, (p.blocks me).zipIdx)
  let weights := weightTable ((pointsOf t p.ρ).take nodes) ((pointsOf t p.ρ).drop nodes ++ slotsAt p.ρ (slotsOf t κ))
  let x ← p.wedgeRows me deals s
  let y := extend p.ρ x.1 (weights.take ((each + 1) * nodes)) nodes (blocks.map fun b => (b.2 * deals, deals, b.1.1))
  let drafts := (y.2.rows (nodes * w) ((each + 1) * w)).addScaled y.1 (-1)
  let block (b : (ℕ × ℕ) × ℕ) : Grid :=
    ⟨w, words, fun c i => drafts.val (((tied t κ b.1.1).getD (i % each) 0 - nodes) * w + c) (b.2 * deals + i / each)⟩
  let pile := blocks.foldl (init := pile) fun g b => if b.1.1 ≠ me then p.add g b.1.1 (block b) else g
  let all := blocks.foldl (init := Grid.zero (t.n.val * w) words) fun g b => if b.1.1 = me then g.addRows (b.1.2 * w) 0 (block b) else g
  let z := extend p.ρ all weights nodes [(0, words, me)]
  let own := if me < nodes then z.2.rows (me * w) w else z.1.rows ((me - nodes) * w) w
  let list := ((List.range (each * w)).drop w).flatMap fun k => let (i, j) := (k / w, (tied t κ me).getD (k / w) 0)
    planeText p.ρ (listedAt words each i) fun l =>
      z.2.val (j * w + k % w) (l / i * each + l % i) - z.1.val ((j - nodes) * w + k % w) (l / i * each + l % i)
  pure <| if p.Deals me then (p.add pile me own, some (z.1.rows ((each + 1) * w) (slotsOf t κ * w)), list, x.2) else (pile, none, [], x.2)

/-! ## The list that aims the slots -/
section
variable (t : Terms) (ρ : Ring) (κ : Kind) (j : ℕ)
/-- The unknowns on the coordinates of the slots. -/
def aimMap : Mat := let l := unknowns t ρ κ (if κ = .Gate then weightsOf t ρ j else [])
  ⟨slotsOf t κ * coords ρ, l.length, fun r u => ((l.getD u []).map fun x => if x.1 = r / coords ρ then coord ρ x.2 (r % coords ρ) else 0).sum⟩
/-- Rows past the slots name the cover of a gate. -/
def aimRow (r u : ℕ) : ℤ := let m := aimMap t ρ κ j
  if r < m.rows then m.val r u else if r - m.rows = u then 1 else 0
/-- The first rows that fix the unknowns. -/
def aimedAt : List ℕ := let m := aimMap t ρ κ j
  if ρ = .Q then List.range m.cols else independentOf 2 m.cols (aimRow t ρ κ j) (List.range (m.rows + m.cols))
def aimSquare : Mat := let m := aimMap t ρ κ j
  ⟨m.cols, m.cols, fun i u => let r := (aimedAt t ρ κ j).getD i 0; if r < m.rows ∨ κ = .Gate then aimRow t ρ κ j r u else 0⟩
/-- The rows that are listed. -/
def aimRest : List ℕ := (List.range (slotsOf t κ * coords ρ)).filter (· ∉ aimedAt t ρ κ j)
/-- **These rows fix the unknowns.** -/
def Aims : Prop := (aimedAt t ρ κ j).length = (aimMap t ρ κ j).cols ∧ IsUnit ((aimSquare t ρ κ j).modulo (pub ρ))
/-- **A dealer lists its slots less those that the word should have,** and gets the unknowns. At a gate, cover holds the values that the
points of the others give, and the stream for the own point. -/
def aimed (slots : Grid) (cover : Option (Grid × Grid)) : Grid × Bits :=
  let m := aimMap t ρ κ j
  let slots := (cover.map fun x => slots.addScaled ((aimMap t ρ (.Wire .Lanes) j).times x.1) (-1)).getD slots
  let known : Grid := ⟨m.cols, slots.count, fun i l => let r := (aimedAt t ρ κ j).getD i 0
    if r < m.rows then slots.val r l else (cover.map fun x => x.2.val (r - m.rows) l).getD 0⟩
  let solved := ((aimSquare t ρ κ j).inverse (pub ρ)).times known
  (solved, (aimRest t ρ κ j).flatMap fun r => planeText ρ slots.count ((slots.addScaled (m.times solved) (-1)).val r))
/-- **The coordinator reads both lists of dealer j:** the corrections at all holders, with their mirror images, and those of the slots. -/
def takeWedge (words : ℕ) (l : Bits) : Except Abort (Grid × Bits) := do
  let (w, each, planes) := (coords ρ, perDeal t κ, (t.n.val + slotsOf t κ) * coords ρ)
  let first ← ((List.range (each * w)).drop w).foldlM (init := (([] : List (List ℕ)), l)) fun x k =>
    (fun y => (x.1 ++ [y.1], y.2)) <$> takeValues ρ (bitsOf ρ) (listedAt words each (k / w)) x.2
  let second ← takeGrid ρ (bitsOf ρ) (aimRest t ρ κ j).length words first.2
  let got (i c a : ℕ) : ℤ := ((first.1.getD (i * w + c - w) []).getD a 0 : ℕ)
  let both : Grid := ⟨each * w, words, fun k a => let (i, c, d, b) := (k / w, k % w, a / each, a % each)
    if b < i then got i c (d * i + b) else if i < b then - got b c (d * b + i) else 0⟩
  pure ((scatter planes ((List.range (each * w)).map fun k => (tied t κ j).getD (k / w) 0 * w + k % w) both).addScaled
    (scatter planes ((aimRest t ρ κ j).map (t.n.val * w + ·)) second.1) 1, second.2)
end
/-- All wires and gates in use have such rows. Packed plain and level wires and the ring modulo 2^128, which take no wedge, are left out. -/
def Aiming (t : Terms) : Prop := ∀ ρ κ j, ρ ≠ .Huge → InUse t ρ κ → Wedges κ → j < t.n.val → Aims t ρ κ j
/-- What the two calls of expect on an information set rest on. -/
def Sound (t : Terms) : Prop := Framing t ∧ Aiming t
/-- **All valid terms have information sets.** -/
def Informs : Prop := ∀ t, Valid t → Sound t

/-! ## Claims -/
/-- **Streams, and whether the wedge serves.** -/
def Trios : Prop := Words64 → ∀ t, Valid t → (∀ κ (words : Usize), words.val < 2 ^ 62 → wedge.serves t κ words ⦃ r => (r = true ↔ Serves t κ words.val) ⦄) ∧
  ∀ (keys : Slice (Array U8 32#usize)) (me : Usize) rid, me.val < t.n.val → keys.val.length ≤ (groupsOf t.n.val me.val).length →
    wedge.streams keys t me rid ⦃ r => List.Forall₂ From r.val (trioTaps t me.val (keys.val.map fun k => bytes k.val) (bytes rid.val)) ⦄
/-- **The wedge at a party.** -/
def Wedged : Prop := Each fun B ρ => ρ ≠ .Huge → ∀ t κ (me : Usize) out l, Valid t → InUse t ρ κ → me.val < t.n.val → Wrote out l → l.length < 2 ^ 59 + 2 ^ 57 →
  (∀ p (st : Slice _) s d pile y, p.t = t → p.ρ = ρ → p.Ok → Serves t κ p.words → List.Forall₂ From st.val s →
    s.length = (groupsOf t.n.val me.val).length → IsDealt d p (coords ρ) pile → p.wedge κ me.val pile s = some y →
    wedge.deal B (t, me) st (κ, d) out ⦃ r st' d' out' =>
      IsDealt d' p (coords ρ) y.1 ∧ MayHold ρ r y.2.1 ∧ Wrote out' (l ++ y.2.2.1) ∧ List.Forall₂ From st'.val y.2.2.2 ⦄) ∧
  ∀ x slots, Wedges κ → Aims t ρ κ me.val → Holds ρ x slots → slots.planes = slotsOf t κ * coords ρ → slots.count < 2 ^ 37 →
    (κ ≠ .Gate → wedge.list B (t, me) (κ, x) none out ⦃ r out' =>
      Holds ρ r (aimed t ρ κ me.val slots none).1 ∧ Wrote out' (l ++ (aimed t ρ κ me.val slots none).2) ⦄) ∧
    ∀ a b g h, κ = .Gate → Holds ρ a g → Holds ρ b h → g.planes = t.slots.val * lanes ρ → h.planes = coords ρ → g.count = slots.count →
      h.count = slots.count → wedge.list B (t, me) (κ, x) (some (a, b)) out ⦃ r out' =>
        Holds ρ r (aimed t ρ κ me.val slots (some (g, h))).1 ∧ Wrote out' (l ++ (aimed t ρ κ me.val slots (some (g, h))).2) ⦄
/-- **The wedge at the coordinator** returns on all texts. -/
def Unwedged : Prop := Each fun B ρ => ρ ≠ .Huge → ∀ t κ (j words : Usize) src l, Valid t → InUse t ρ κ → j.val < t.n.val →
  Serves t κ words.val → words.val < 2 ^ 40 → Reads src l → wedge.take B t (κ, j, words) src ⦃ r src' =>
    Matches (fun x y => Holds ρ x y.1 ∧ Reads src' y.2) r (takeWedge t ρ κ j.val words.val l) ⦄

end Refine.LargeEngine
