import RobustTables.Proof.Joined.Whole.Holdings
import RobustTables.Proof.Joined.Whole.Faithful
import RobustTables.Proof.Both.Wires

/-! # Each wire has degree f -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open MoulinTables.Run.Frame (Sort')
open RobustTools (lies_point)
open RobustTables.Sworn.Fitting (lies_fill lies_hom lies_map lies_sum lies_hand)
open Holding'
namespace Wiring'

/-- The points that a holder names for itself. -/
def readAt (J : Y.firm.Knit) (m : Mine F) (l : p.Party) : (c : Ring) → Y.firm.WireOf c → J.Y.carrier c
  | .key, .toss n b => if b then ((m (some (.coin n))).toss l).2 else ((m (some (.coin n))).toss l).1
  | .key, .gate n g => (((m (some (.coin n))).gate g).2 l).1
  | .key, .blind n g b => if b then (((m (some (.coin n))).gate g).2 l).2.2 else (((m (some (.coin n))).gate g).2 l).2.1
  | .key, .seed κ g b => if b then (((m (some (.kit κ))).seed g).2 l).2 else (((m (some (.kit κ))).seed g).2 l).1
  | .key, .bit κ c => (m (some (.kit κ))).bit c l
  | .wide, .second n i => (m (some (.attempt n))).second i l
  | .wide, .sum κ => (m (some (.kit κ))).mask l
  | .wide, .guard κ g => (((m (some (.kit κ))).guard g).2 l).1
  | .wide, .shade κ g => (((m (some (.kit κ))).guard g).2 l).2
  | .lane, .zero n i => Y.emb ((m (some (.attempt n))).μ₀ l i)
  | .lane, .lane n i => Y.emb (∑ s : Fin (p.T - p.f) with s.val = i.val % (p.T - p.f), (m (some (.attempt n))).μ l i)
  | .word, .first n i => J.Y.in₁ ((m (some (.attempt n))).x₁ i l)
  | .word, .second n i => J.Y.in₂ ((m (some (.attempt n))).x₂ i l)
  | _, _ => 0
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
/-- At the one named holder, the hand reads the named points of items. -/
theorem hand_own {ε : ℝ} (ok : F.R.Ok ε) (W : Y.firm.World) (l : p.Party) (c : Ring) (y : Y.firm.WireOf c) (h : OfItem c y) :
    W.hand {l} J.Y.away J.Y.toWords l c y = readAt J W.named l c y := by
  have m := mem_singleton_self l
  cases c <;> cases y <;> first | exact h.elim | simp only [Firm.World.hand, readAt, Named.atZero, Points.fill_mem ok.zero.1 _ _ m, Points.fill_mem ok.zero.2.1 _ _ m,
    Points.fill_mem ok.zero.2.2 _ _ m, Points.fill_mem (ok.slots _).1 _ _ m, Points.fill_mem (ok.slots _).2.1 _ _ m, Points.fill_mem (ok.slots _).2.2 _ _ m,
    Points.fill_mem (ok.lanes _) _ _ m]
/-- The own points of all holders on an item have degree f. -/
structure Shared (u : p.Party → Named F.R) : Prop where
  x₁ : ∀ i, Lies F.R.pts₁ Set.univ p.f fun l => (u l).x₁ i l
  x₂ : ∀ i, Lies F.R.pts₂ Set.univ p.f fun l => (u l).x₂ i l
  μ₀ : ∀ i, Lies F.R.ptsQ Set.univ p.f fun l => (u l).μ₀ l i
  μ : ∀ i, Lies F.R.ptsQ Set.univ p.f fun l => (u l).μ l i
  second : ∀ i, Lies F.R.ptsL Set.univ p.f fun l => (u l).second i l
  mask : Lies F.R.ptsL Set.univ p.f fun l => (u l).mask l
  bit : ∀ i, Lies F.R.ptsK Set.univ p.f fun l => (u l).bit i l
  seed : ∀ g, (Lies F.R.ptsK Set.univ p.f fun l => (((u l).seed g).2 l).1) ∧ Lies F.R.ptsK Set.univ p.f fun l => (((u l).seed g).2 l).2
  guard : ∀ g, (Lies F.R.ptsL Set.univ p.f fun l => (((u l).guard g).2 l).1) ∧ Lies F.R.ptsL Set.univ p.f fun l => (((u l).guard g).2 l).2
  toss : (Lies F.R.ptsK Set.univ p.f fun l => ((u l).toss l).1) ∧ Lies F.R.ptsK Set.univ p.f fun l => ((u l).toss l).2
  gate : ∀ g, (Lies F.R.ptsK Set.univ p.f fun l => (((u l).gate g).2 l).1) ∧ (Lies F.R.ptsK Set.univ p.f fun l => (((u l).gate g).2 l).2.1) ∧
    Lies F.R.ptsK Set.univ p.f fun l => (((u l).gate g).2 l).2.2
section
omit [Fintype F.R.Slot] [Fintype F.R.R₁]
theorem zero {R : Type} [CommRing R] {π : Points p.Party R} : Lies π Set.univ p.f fun _ => 0 := Lies.const _ _ _ 0
theorem shared_empty : Shared fun _ => ({} : Named F.R) :=
  ⟨fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero, zero, fun _ => zero, fun _ => ⟨zero, zero⟩, fun _ => ⟨zero, zero⟩, ⟨zero, zero⟩,
    fun _ => ⟨zero, zero, zero⟩⟩
end
variable {X : Rules F C C'}
/-- The points of an output have degree f, on any replies. -/
theorem lies_out (d : Told F) (t : F.Streams) (k : Sort' p) (o : F.Made k) :
    Lies (F.kind k).pts Set.univ p.f fun l => (((d.result X t l).held k o).map (·.point)).getD 0 := by
  simp only [Told.result]
  cases z : (d.order.program (X.layout d.order)).out k o with
  | none => exact zero
  | some u =>
    simp only [Option.map_some, Option.getD_some, Describing.wire_plain (Wiring.placed_out k o u z).1]
    exact (lies_point _ _ _ _).add (Lies.const _ _ _ _)
theorem shared_owned (ok : F.Ok) (d : Told F) (t : F.Streams) (i y) : Shared fun l => owned (d.result X t l) i y := by
  have o := lies_out (X := X) d t
  cases y with
  | attempt n =>
    exact ⟨fun c => lies_hom (π := F.words.pts) F.down₁ ok.down₁.1 (o (.ring 16) (i, .inl c)), fun c => lies_hom (π := F.words.pts) F.down₂ ok.down₂.1 (o (.ring 15) (i, .inr c)),
      fun c => o .zero (i, c), fun c => lies_sum (π := F.R.ptsQ) univ fun s _ => o (.lane s) (i, c), fun _ => zero, zero, fun _ => zero, fun _ => ⟨zero, zero⟩, fun _ => ⟨zero, zero⟩,
      ⟨zero, zero⟩, fun _ => ⟨zero, zero, zero⟩⟩
  | kit n =>
    exact ⟨fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero, o .wide (i, none), fun c => lies_hom (π := F.ptsE) F.embE F.pointsE.1 (o .bit (i, c)),
      fun g => ⟨o .key (i, g, false), o .key (i, g, true)⟩, fun g => ⟨o .guard (i, g, false), o .guard (i, g, true)⟩, ⟨zero, zero⟩, fun _ => ⟨zero, zero, zero⟩⟩
  | coin n =>
    exact ⟨fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero, zero, fun _ => zero, fun _ => ⟨zero, zero⟩, fun _ => ⟨zero, zero⟩,
      ⟨o .toss (i, .inl false), o .toss (i, .inl true)⟩, fun g => ⟨o .toss (i, .inr (g, 0)), o .toss (i, .inr (g, 1)), o .toss (i, .inr (g, 2))⟩⟩
theorem shared_holdings (ok : F.Ok) (src : Sources Y) (W : World J.toJoint C) (y : Item) : Shared fun l => holdings X src W l (some y) := by
  have a : Shared fun l => learned X src W l (some y) := by
    rcases learned_cases (J := J) X src y with ⟨-, h⟩ | ⟨d, n, -, _, h⟩ <;> simp only [h]
    exacts [shared_empty, shared_owned ok d _ _ y]
  rcases holdings_cases (J := J) X src y with ⟨-, h⟩ | ⟨x, -, -, h⟩ <;> simp only [h]
  · exact a
  · exact { a with second := fun c => (lies_point _ _ _ _).add (Lies.const _ _ _ _) }
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem lies_read (ok : J.Y.Ok C) {m : p.Party → Mine F} (h : ∀ y, Shared fun l => m l (some y)) (c : Ring) (y : Y.firm.WireOf c) :
    Lies (J.Y.points c) Set.univ p.f fun l => readAt J (m l) l c y := by
  cases c with
  | key =>
    cases y with
    | toss n b => cases b; exacts [(h _).toss.1, (h _).toss.2]
    | gate n g => exact ((h _).gate g).1
    | blind n g b => cases b; exacts [((h _).gate g).2.1, ((h _).gate g).2.2]
    | seed n g b => cases b; exacts [((h _).seed g).1, ((h _).seed g).2]
    | bit n i => exact (h _).bit i
    | _ => exact zero
  | wide =>
    cases y with
    | second n i => exact (h _).second i
    | sum n => exact (h _).mask
    | guard n g => exact ((h _).guard g).1
    | shade n g => exact ((h _).guard g).2
    | _ => exact zero
  | lane =>
    cases y with
    | zero n i => exact lies_hom (π := F.R.ptsQ) Y.emb (fun _ => rfl) ((h _).μ₀ i)
    | lane n i => exact lies_hom (π := F.R.ptsQ) Y.emb (fun _ => rfl) (lies_sum _ fun _ _ => (h _).μ i)
    | key => exact zero
  | word =>
    cases y with
    | first n i => exact lies_hom (π := F.R.pts₁) J.Y.in₁ ok.words.1 ((h _).x₁ i)
    | second n i => exact lies_map (π := F.R.pts₂) J.Y.in₂ ok.words.2.1 ((h _).x₂ i)
variable (X) in
/-- The wires of the first four statements, in the larger hand. -/
def oldHand (src : Sources Y) (W : World J.toJoint C) (l : p.Party) (c : Ring) (y : Y.firm.WireOf c) : J.Y.carrier c := if OfItem c y then
  Firm.World.hand {l} J.Y.away J.Y.toWords { named := holdings X src W l, points := 0, side := {} } l c y else Joint.hand C' W.rest l c (J.old c y)
theorem hand_old (src : Sources Y) (W : World J.toJoint C) (l : p.Party) (c : Ring) (y : Y.firm.WireOf c) : hand X src W l c (.inl (J.old c y)) = oldHand X src W l c y := by
  cases c <;> rfl
theorem hand_seeded (src : Sources Y) (W : World J.toJoint C) (l : p.Party) (c : Ring) (y : Seeded J.toJoint c) :
    hand X src W l c (.inr y) = (J.Y.points c).point y.slot (fun U => y.rule U (W.streams y.n U)) l := by
  cases c <;> rfl
theorem hand_run (src : Sources Y) (W : World J.toJoint C) (l : p.Party) {y : J.RunWire} (h : ∀ n i, y ≠ .cover n i) :
    hand X src W l .word (.inl (.inr y)) = Joint.hand C' W.rest l .word (.inr y) := by
  cases y <;> first | rfl | exact (h _ _ rfl).elim
variable {Z : Setup E J} {ε : ℝ}
theorem lies_all (G : Good Z ε) (src : Sources Y) (W : World J.toJoint C) (c : Ring) (y : WireOf J.toJoint c) : Lies (J.Y.points c) Set.univ p.f fun l => hand Z.X src W l c y := by
  have fine := G.tied.joined.fine
  have rest := (Both.wires p Y.firm J.toJoint C C' ε fine G.ok.toOk).1 W.rest
  have old (c : Ring) (y : Y.firm.WireOf c) : Lies (J.Y.points c) Set.univ p.f fun l => hand Z.X src W l c (.inl (J.old c y)) := by
    simp only [hand_old, oldHand]
    split_ifs with h
    · simp only [hand_own fine.ok.rings _ _ c y h]
      exact lies_read G.ok.ledger (shared_holdings G.tied.joined.frame src W) c y
    · exact rest c _
  rcases y with y | y
  swap
  · simp only [hand_seeded]; exact lies_point _ _ _ _
  cases c with
  | word =>
    rcases y with y | y
    · exact old .word y
    by_cases h : ∀ n i, y ≠ .cover n i
    · simp only [hand_run src W _ h]; exact rest .word _
    · push Not at h
      obtain ⟨n, i, rfl⟩ := h
      exact lies_hom (π := J.R.pts) J.ι (fun j => (G.ok.rings.1 _).trans (G.ok.ledger.words.1 j))
        (lies_hom (π := F.R.pts₁) J.R.emb (fun _ => rfl) (lies_point _ _ _ _))
  | key => exact old .key y
  | wide => exact old .wide y
  | lane => exact old .lane y
end Wiring'

end RobustTables.Whole.Knit.Hop
