import Refine.SeedEngine.Proof.Keys.Keyed
import Refine.SeedEngine.Statement.Draw
import Refine.SeedEngine.Proof.Plan.Planes
import Refine.SeedEngine.Proof.Plan.Returns
import Refine.SeedEngine.Proof.Long
import Refine.SeedEngine.Proof.Fq
/-! # Terms for the proof on draws -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

deriving instance Inhabited for draw.Held, draw.Part

/-! ## Streams and sums -/
/-- The bits of a number, as elements of K. -/
def bitsK (n : ℕ) : ℕ → K := fun b => bitK (n.testBit b)
/-- Word W of a stream. -/
def wordAt (t : Tape) (W : ℕ) : ℕ := number (read t (8 * W) 8)
/-- The key of the stream of the held set number i. -/
def keyAt (streams : List (Array U8 64#usize)) (i : ℕ) : Bytes := bytes (streams[i]!).val
/-- The held set number i, and its weights at a slot: the byte in E and the residue. -/
def setAt (k : keys.Keys) (i : ℕ) : ℕ := (nats k.sets.val)[i]!
def weightE (k : keys.Keys) (slot i : ℕ) : ℕ :=
  coords (degreeOf k.terms) (phi (pointE (degreeOf k.terms)) (slotE k.terms slot) (setAt k i) k.me.val)
def weightQ (k : keys.Keys) (slot i : ℕ) : Fq := phi pointQ (-slot) (setAt k i) k.me.val
def weightS (k : keys.Keys) (slot i : ℕ) : Fs := phi pointS (-slot) (setAt k i) k.me.val
/-- The numbers of the held sets of the family of a region. -/
def inFamily (k : keys.Keys) (G : Region) : Finset ℕ := (Finset.range k.sets.val.length).filter fun i => InFamily G.family (setAt k i)
/-- v is word p of plane c of the sums over S. Plane c under m takes the streams whose weight e has bit c, and plane m takes all. -/
def WordSum (m : ℕ) (S : Finset ℕ) (e : ℕ → ℕ) (t : ℕ → Tape) (base c p : ℕ) (v : U64) : Prop :=
  bitsK v.val = ∑ i ∈ S, bitK ((e i + 2 ^ m).testBit c) • bitsK (wordAt (t i) (base + p))
/-- v is string p of the sums over S, with the weights y in plane 0 and with none in plane 1. -/
def StringSum (S : Finset ℕ) (y : ℕ → Fq) (x : ℕ → ℕ → ℕ) (base c p : ℕ) (v : U32) : Prop :=
  IsQ v (∑ i ∈ S, (if c = 0 then y i else 1) * x i (base + p))
/-- The same modulo p. -/
def ShortSum (S : Finset ℕ) (y : ℕ → Fs) (x : ℕ → ℕ → ℕ) (base c p : ℕ) (v : U32) : Prop :=
  IsS v (∑ i ∈ S, (if c = 0 then y i else 1) * x i (base + p))
/-- The list holds the sets with the numbers in S, once each, with their weights. -/
structure Lists (S : Finset ℕ) (U e : ℕ → ℕ) (y : ℕ → Fq) (held : List draw.Held) : Prop where
  once : (held.map (·.at.val)).Nodup
  all : (held.map (·.at.val)).toFinset = S
  each : ∀ h ∈ held, h.set.val = U h.at.val ∧ h.small.val = e h.at.val ∧ IsQ h.residue (y h.at.val)
/-- The tables give the weights of all held sets. -/
def Weighs (k : keys.Keys) (w : draw.short.Weights) : Prop := ∀ i (h : i < k.sets.val.length),
  (∀ s : Usize, s.val < k.terms.slots.val → draw.short.Weights.small w k.sets.val[i] s ⦃ a => a.val = weightE k s.val i ⦄) ∧
  draw.short.Weights.residue w k.sets.val[i] ⦃ r => IsQ r (weightQ k 0 i) ⦄
/-- The plan, the keys, and the keys of the streams for the use u. -/
structure Ready (P : Plan) (k : keys.Keys) (u : Use) (rid : Bytes) (streams : List (Array U8 64#usize)) : Prop where
  ok : Drawable P
  fit : Keyed k
  terms : k.terms = P.terms
  length : streams.length = k.sets.val.length
  streams : ∀ i < k.sets.val.length, keyAt streams i = kappa (keyList k.seeds)[i]! u (bytes k.«name».val) (setAt k i) rid

/-! ## Parts -/
/-- The wire, the place and the length of each part. -/
def marks {T : Type} (parts : List (draw.Part T)) : List (Usize × Usize × Usize) := parts.map fun p => (p.wire, p.at, p.len)
/-- The parts have the marks l and lie in order within len units. Below the unit upto they hold items that meet G, in each plane and,
if own is set, in the values. next is the first part that is not full. -/
structure Spread {T : Type} [Inhabited T] (planes : ℕ) (own : Bool) (len : ℕ) (G : ℕ → ℕ → T → Prop) (l : List (Usize × Usize × Usize))
    (upto next : ℕ) (parts : List (draw.Part T)) : Prop where
  marks : marks parts = l
  order : l.Pairwise fun x y => x.2.1.val + x.2.2.val ≤ y.2.1.val
  room : ∀ p ∈ parts, 0 < p.len.val ∧ p.at.val + p.len.val ≤ len ∧ p.points.val.length = planes * p.len.val ∧
    p.values.val.length = if own then p.len.val else 0
  filled : ∀ p ∈ parts, ∀ t < p.len.val, p.at.val + t < upto →
    (∀ c < planes, G c (p.at.val + t) p.points.val[c * p.len.val + t]!) ∧ (own = true → G planes (p.at.val + t) p.values.val[t]!)
  next : next ≤ parts.length ∧ ∀ i (h : i < parts.length), (i < next ↔ parts[i].at.val + parts[i].len.val ≤ upto)
/-- Wire w takes pieces of region r, or their second forms. -/
def From (P : Plan) (r w : ℕ) : Prop := ∃ r' a, ((node P w).op = .Drawn r' a ∨ (node P w).op = .Second r' a) ∧ r'.val = r
/-- These wires, rising. -/
def wiresOf (P : Plan) (r : ℕ) : List ℕ := (List.range P.nodes.val.length).filter (From P r)
/-- The units of words, of strings of four bytes and of strings of ten bits. -/
def PlainUnit (u : program.Unit) : Prop := u = .Word ∨ u = .String ∨ u = .Short
/-- The marks are those of the wires of region r, which has no second forms. -/
def MarksOf (P : Plan) (r : ℕ) (l : List (Usize × Usize × Usize)) : Prop := l.map (·.1.val) = wiresOf P r ∧
  ∀ x ∈ l, (∃ r', (node P x.1.val).op = .Drawn r' x.2.1 ∧ r'.val = r) ∧ x.2.2.val = pieces (node P x.1.val)
/-- The regions in all are marked and not empty, they lie in at most 256 blocks from a to b, and their strings lie in slot 0. -/
structure Spans (P : Plan) (these : List Bool) (all : List ℕ) (a b : ℕ) : Prop where
  each : ∀ r ∈ all, r < P.regions.val.length ∧ these[r]! = true ∧ 0 < (region P r).len.val ∧ a ≤ (region P r).start.val ∧
    (region P r).start.val + blocksOf (region P r).unit (region P r).len.val ≤ b ∧ ((region P r).unit = .String → (region P r).slot.val = 0)
  units : ∀ r ∈ all, (region P r).unit = .Word ∨ (region P r).unit = .String ∨ (region P r).unit = .Prime
  once : all.Nodup
  short : a ≤ b ∧ b - a ≤ 256 ∧ b ≤ 2 ^ 51
/-- A room for len words, and its word w. -/
def RoomOk (r : draw.Room) (len : ℕ) : Prop := r.first.val < 8 ∧ r.words.val.length = len + 8
def roomAt (r : draw.Room) (w : ℕ) : U64 := r.words.val[r.first.val + w]!

/-! ## Small facts -/
theorem bitsK_xor (a b : ℕ) : bitsK (a ^^^ b) = bitsK a + bitsK b := funext fun i => by simp [bitsK, bitK_xor]
@[simp] theorem bitsK_zero : bitsK 0 = 0 := funext fun i => by simp [bitsK, bitK]
theorem sum_map_range {α R : Type} [Inhabited α] [AddCommMonoid R] (l : List α) (g : α → R) :
    (l.map g).sum = ∑ j ∈ Finset.range l.length, g l[j]! := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.map_append, List.sum_append, ih, List.length_append, List.length_singleton, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (Finset.mem_range.1 hj)]
    · simp
theorem Lists.sum {S U e y held} (h : Lists S U e y held) {R : Type} [AddCommMonoid R] (g : ℕ → R) :
    ∑ i ∈ S, g i = ∑ j ∈ Finset.range held.length, g held[j]!.at.val := by
  rw [← h.all, List.sum_toFinset _ h.once, List.map_map, sum_map_range]; rfl
theorem Lists.mem {S U e y held} (h : Lists S U e y held) {x} (hx : x ∈ held) : x.at.val ∈ S := by
  rw [← h.all, List.mem_toFinset]; exact List.mem_map_of_mem hx
theorem region_mem {P : Plan} {r : ℕ} (h : r < P.regions.val.length) : region P r ∈ P.regions.val := by
  rw [← region_eq h]; exact List.getElem_mem h
theorem unit_eq (a b : program.Unit) : program.Unit.Insts.CoreCmpPartialEqUnit.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [program.Unit.Insts.CoreCmpPartialEqUnit.eq, read_discriminant, program.Unit.read_discriminant, lift, core.cmp.impls.PartialEqUsize.eq]
/-- The units of short regions. -/
theorem unit_bytes (W : Words64) (u : program.Unit) (len : Usize) (h : u = .Word ∨ u = .String ∨ u = .Prime) (hl : len.val < 2 ^ 60) :
    program.Unit.bytes u len ⦃ r => r.val = (if u = .String then 4 else 8) * len.val ⦄ := by
  have := umax W
  rcases h with rfl | rfl | rfl <;> simp only [program.Unit.bytes] <;> step <;> simp [*]
theorem blocksOf_eq {u : program.Unit} (h : u = .Word ∨ u = .String ∨ u = .Prime) (len : ℕ) :
    blocksOf u len = ((if u = .String then 4 else 8) * len + 15) / 16 := by
  rcases h with rfl | rfl | rfl <;> simp [blocksOf, unitBytes]
theorem unit_blocks (W : Words64) (u : program.Unit) (len : Usize) (h : u = .Word ∨ u = .String ∨ u = .Prime) (hl : len.val < 2 ^ 60) :
    program.Unit.blocks u len ⦃ r => r.val = blocksOf u len.val ⦄ := by
  unfold program.Unit.blocks
  step with unit_bytes W u len h hl as ⟨a, ha⟩
  step as ⟨b, hb⟩
  rw [hb, ha, blocksOf_eq h]; rfl
theorem stands_point {P s y} (h : Stands P s y) {w : ℕ} (hw : w < P.nodes.val.length) :
    IsVec (deg P) (deg P) (node P w).ring (node P w).count.val s.points.val[w]! (y.points w) := by
  rw [getElem!_pos s.points.val w (h.points.1 ▸ hw)]; exact h.points.2 w _
theorem stands_value {P s y} (h : Stands P s y) {w : ℕ} (hw : w < P.nodes.val.length) :
    IsVec (deg P) 1 (node P w).ring (node P w).count.val s.values.val[w]! (y.values w) := by
  rw [getElem!_pos s.values.val w (h.values.1 ▸ hw)]; exact h.values.2 w _
theorem mem_wiresOf {P : Plan} {r w : ℕ} : w ∈ wiresOf P r ↔ w < P.nodes.val.length ∧ From P r w := by
  simp only [wiresOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
theorem drawnOn_none (aes P k rid) (x : Mem) : drawnOn aes P k rid (fun _ => False) x = x := by
  unfold drawnOn
  congr 1 <;> funext w <;> split <;> simp
theorem drawnOn_twice (aes P k rid) (D D' : ℕ → Prop) (x : Mem) :
    drawnOn aes P k rid D (drawnOn aes P k rid D' x) = drawnOn aes P k rid (fun r => D' r ∨ D r) x := by
  unfold drawnOn
  congr 1 <;> funext w <;> split <;> simp only [*] <;> split_ifs <;> tauto
/-- A wire reads D at its own region alone. -/
theorem drawnOn_at {aes P k rid} {D D' : ℕ → Prop} (x : Mem) {w} (e : ∀ r, From P r w → (D r ↔ D' r)) :
    (drawnOn aes P k rid D x).points w = (drawnOn aes P k rid D' x).points w ∧
      (drawnOn aes P k rid D x).values w = (drawnOn aes P k rid D' x).values w := by
  simp only [drawnOn]
  cases ho : (node P w).op <;> simp only [and_self]
  · simp only [e _ ⟨_, _, .inl ho, rfl⟩, and_self]
  · simp only [e _ ⟨_, _, .inr ho, rfl⟩, and_self]
/-- Only regions with wires count. -/
theorem drawnOn_congr {aes P k rid s} {D D' : ℕ → Prop} {x : Mem} (h : Stands P s (drawnOn aes P k rid D x))
    (e : ∀ r, wiresOf P r ≠ [] → (D r ↔ D' r)) : Stands P s (drawnOn aes P k rid D' x) := by
  have e' := fun w (hw : w < P.nodes.val.length) => drawnOn_at (aes := aes) (k := k) (rid := rid) x (D := D) (D' := D') (w := w)
    fun r c => e r (List.ne_nil_of_mem (mem_wiresOf.2 ⟨hw, c⟩))
  exact ⟨⟨h.points.1, fun w hw => (e' w (h.points.1 ▸ hw)).1 ▸ h.points.2 w hw⟩,
    ⟨h.values.1, fun w hw => (e' w (h.values.1 ▸ hw)).2 ▸ h.values.2 w hw⟩, h.publics, h.handed, h.stars,
    fun w hw => (e' w hw).1 ▸ h.held w hw⟩
/-- Drawn points are held in the bits of their wire. -/
theorem drawnOn_held {aes P k rid D} {x : Mem} {w} (hx : ∀ h l, x.points w = .two h l → h = heldBits P w) :
    ∀ h l, (drawnOn aes P k rid D x).points w = .two h l → h = heldBits P w := by
  have t : ∀ G a f y h l, total aes k rid G (node P w) a (heldBits P w) f y = .two h l → h = heldBits P w := fun G a f y h l e => by
    unfold total at e
    split at e <;> first | exact (congrArg Sigma.fst (Vec.sized.inj e)).symm | cases e
  intro h l e
  simp only [drawnOn] at e
  split at e
  · split at e
    exacts [t _ _ _ _ _ _ e, hx _ _ e]
  · split at e
    exacts [t _ _ _ _ _ _ e, hx _ _ e]
  · exact hx _ _ e
theorem wide_not_plain {P r} (h : WideRegion P r) : ¬ PlainUnit (region P r).unit := by
  rintro (c | c | c) <;> simpa [c, Numbered] using h.1

end Refine.SeedEngine.Batch.Proof.Draw
namespace Refine.SeedEngine.Batch.Drawable
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Draw
open seed_engine.program hiding Ring Unit
variable {P : Plan} (h : Drawable P) {r w : ℕ}
include h
theorem degree : Degree (deg P) := (degree_of h.terms).1
theorem deg_bounds : 2 ≤ deg P ∧ deg P ≤ 8 := ⟨h.degree.bounds.1, h.degree.bounds.2.1⟩
theorem piece (hw : w ∈ wiresOf P r) : w < P.nodes.val.length ∧ 0 < (node P w).count.val ∧ (node P w).count.val < cap ∧
    r < P.regions.val.length := by
  obtain ⟨lt, r', a, e, rfl⟩ := mem_wiresOf.1 hw
  have := h.nodes w lt
  rcases e with e | e <;> simp only [PieceOk, e] at this <;> exact ⟨lt, this.1.1, this.1.2.1, this.1.2.2.1⟩
/-- A region whose unit has no second form has drawn wires alone. -/
theorem drawn (hu : PlainUnit (region P r).unit ∨ (region P r).unit = .Prime ∨ (region P r).unit = .Large) (hw : w ∈ wiresOf P r) :
    ∃ r' a, (node P w).op = .Drawn r' a ∧ r'.val = r ∧ a.val + pieces (node P w) ≤ (region P r).len.val ∧
      RingOk (node P w).ring ∧ FitsUnit (node P w).ring (region P r).unit := by
  obtain ⟨lt, r', a, e, rfl⟩ := mem_wiresOf.1 hw
  have := h.nodes w lt
  rcases e with e | e <;> simp only [PieceOk, e] at this
  · exact ⟨r', a, e, rfl, this.1.2.2.2, this.2⟩
  · rcases hu with (c | c | c) | c | c <;> simpa [c, SecondUnit] using this.2.2
end Refine.SeedEngine.Batch.Drawable
