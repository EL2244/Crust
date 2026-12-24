import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Plan
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.RelayLaw
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.BackStub
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.ByteStub
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Code.SafeBase
import MoulinMajority.Counted.Proof.Programs.RelayDraw
import MoulinMajority.Counted.Proof.Programs.RelayPlain
/-! # How the relay holds its state

The store holds the relay's lists as tables, with lists by host for the fall. The facts hold what is stated at points, with the streams. A call
first reads both and changes the store, and gives the groups of points that it states. Then the groups are added to the facts. -/
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
export MoulinMajority.Counted.Programs (strings Named label_made named_made side marks)
export MoulinMajority.Counted.Programs.Relay (hid secret hid_of ev_next front flow flows flow_of evenCode Big ev_parts ev_entry ev_hid ev_open ev_both exKeep
  ev_first ev_half exSum exOpt ev_tail ev_encode ev_block reads_made mix_made streams_made ex_flat ev_spot)
end MoulinMajority.Adaptive.OnBytes.Code.Relay
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.OnBytes.Code.Relay
attribute [local instance] Bad.none
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Circuits (UniformCell OnCells)
variable {G : Setup} {α γ : Type} {E : Library} {v w : Val} {c c' : Code} {b i j m m' p : ℕ} (β : ℕ)

/-! ## Facts -/
abbrev Fact := Place × Stated × ℕ
structure Facts where (l : List Fact) (m : Memo)
def Facts.known (f : Facts) (x : Place) : Option (Stream ⊕ Bytes) := match f.l.lookup x, f.m.raw x with
  | some (.draws n v, _), u => u.map fun u => .inl (u.fill n v)
  | some (.dither y r d, j), _ => some (.inl (Moulin.Engine.nth ((f.m.drawn.dlookup (.dither y r d)).getD 0) j))
  | some (.wide c v, j), _ => some (.inl (Moulin.Engine.nth ((f.m.drawn.dlookup (.wide c v)).getD 0) j))
  | some (.head b, _), u => some (u.elim (.inr b) fun u => .inl (headed u b))
  | none, u => u.map .inl
/-- Something is stated at x, with the draws if draws are stated. -/
def told (l : List Fact) (x : Place) : Option (Option Drawn) := (l.lookup x).map fun y => match y.1 with | .draws _ v => some v | _ => none
def ditherAt (c : ℕ) (y : Bytes) (j : ℕ) : Place := (2, c, label "dither", y ++ encode [le 2 j])
def wideAt (c j : ℕ) : Place := (2, c, label "draw", encode [text "wide", le 2 j])
def Drawish (x : Place) : Prop := x.1 = 2 ∧ x.2.2.1 ≠ label "dither" ∧ x.2.2.1 ≠ label "draw" ∨ x.1 = 1 ∧ x.2.2.1 = label "pad"
def Headish (x : Place) : Prop := x.1 = 0 ∨ x.1 = 3 ∨ x.1 = 1 ∧ x.2.2.1 = label "run"
/-- The points that one statement fixes together. -/
inductive Group | draws (x : Place) (h : Bool) (v : Drawn) | dither (c : ℕ) (y : Bytes) (r : Row) (d : Pair) | wide (c : ℕ) (v : Vals) | head (x : Place) (y : Bytes)
def Group.points : Group → List Fact
  | draws x h v => [(x, .draws (modulus h) v, 0)] | dither c y r d => (List.range 8).map fun j => (ditherAt c y j, .dither (c, y) r d, j)
  | wide c v => (List.range 4).map fun j => (wideAt c j, .wide c v, j) | head x y => [(x, .head y, 0)]
abbrev Group.isHead (g : Group) : Bool := g matches .head ..
def group : Rep Group := fun g w => match g with
  | .draws x h v => ∃ a d, w = tuple [num 0, a, code h, d] ∧ sized 25600 x a ∧ under h v d ∧ Drawish x
  | .dither c y r d => ∃ a e u z, w = tuple [num 1, a, e, u, z] ∧ hid c a ∧ sized 24576 y e ∧ thin r u ∧ pairs 70 d z
  | .wide c v => ∃ a d, w = tuple [num 2, a, d] ∧ hid c a ∧ vals v d
  | .head x y => ∃ a d, w = tuple [num 3, a, d] ∧ sized (big β + 2 ^ 13) x a ∧ headAt y d ∧ Headish x
structure Neat (f : Facts) : Prop where
  filled : ∀ e ∈ f.l, Twin.Got f.m e
  raw : ∀ x, f.m.raw x ≠ none → Drawish x
  head : ∀ x y j, (x, .head y, j) ∈ f.l → Headish x
  dither : ∀ c y r d, f.m.drawn.dlookup (.dither (c, y) r d) ≠ none → f.l.lookup (ditherAt c y 0) ≠ none
  dithers : ∀ c y, f.l.lookup (ditherAt c y 0) ≠ none → ∀ j < 8, f.l.lookup (ditherAt c y j) ≠ none
  wide : ∀ c v, f.m.drawn.dlookup (.wide c v) ≠ none → f.l.lookup (wideAt c 0) ≠ none
  wides : ∀ c, f.l.lookup (wideAt c 0) ≠ none → ∀ j < 4, f.l.lookup (wideAt c j) ≠ none
def facts : Rep Facts := fun f w => table (maybe (either stream headAt)) f.known (place 0 w) ∧
  table (maybe (maybe drawn)) (told f.l) (place 1 w) ∧ table (maybe stream) f.m.raw (place 2 w) ∧ backTabs .mk (place 3 w) ∧ Neat f
structure Seen (G : Setup) where (s : HiddenStore G) (m : Memo)
/-- What a call reads of the view and the facts. -/
def sees : Rep (Seen G) := fun z w => Viewed z.s z.m w.fst ∧ facts ⟨z.s.fixed, z.m⟩ w.snd
def rawAt (m : Memo) (x : Place) : OnCells Stream := (m.raw x).elim (call (UniformCell.own x)) pure
/-- The first relay's oracles, read with no draw. -/
def read (m : Memo) : (c : Cell) → OnCells c.Ans
  | .pub f => call (UniformCell.pub f) | .own x => rawAt m x
  | .dither y r d => pure ((m.drawn.dlookup (.dither y r d)).getD 0) | .wide c v => pure ((m.drawn.dlookup (.wide c v)).getD 0)
/-- The private oracles on whole streams (i set) or on their first blocks, for inputs of at most D bits at the price f. -/
def near (i : Bool) (D f : ℕ) : Port UniformCell UniformCell.Ans :=
  ⟨fun z u => u = .inl (pair (num 1) (code (i, z))) ∧ (code z).size ≤ D, fun | .pub x => flows i x | .own _ => flow i, fun _ => f⟩

/-! ## The store -/
def listOf (r : Rep α) : Rep (List α) := fun l => many r l.length l
abbrev block : Rep Bytes := fun y w => sized 514 y w ∧ y.length = 64
variable (s : HiddenStore G) (h : Party G)
def Ends (c : ℕ) : Prop := (∃ x ∈ s.caps[c]?, x.1 = h) ∨ ∃ x ∈ s.cts[c]?, x.1 = h
def encsOf : List ℕ := (List.range s.cts.length).filter (Ends s h ·)
def edgesOf : List (ℕ × Bytes) := (s.edges.map (·.1)).filter (Ends s h ·.1)
def madeOf : List ((ℕ × Bytes) × ℕ) := s.made.filter (Ends s h ·.1.1)
def width : ℕ ⊕ Bytes → ℕ := Sum.elim (fun _ => 64) List.length
def span (x : Source G) : ℕ := (x.items.map width).sum
/-- The entries that a fall of h walks. -/
def mass : ℕ := (encsOf s h).length + (edgesOf s h).length + (madeOf s h).length + (ownedBy s.pairs s.pairsOf h).length +
  (ownedBy s.names s.namesOf h).length + ((s.unopened h).map fun x => 1 + x.1.items.length).sum
def weight : ℕ := ∑ h ∈ Finset.univ.filter (· ∉ s.down), mass s h
abbrev entry : Rep (ℕ × Bytes) := Cost.both hid (sized (big β + 2 ^ 12))
def calling : Rep (Source G × ℕ) := fun x w => sized β x.1.hedge.1 (place 0 w) ∧ sized (β + 1) x.1.hedge.2 (place 1 w) ∧
  listOf secret x.1.items.reverse (place 2 w) ∧ hid x.2 (place 3 w)
variable {s h}
def slot (j : ℕ) : ℕ → Rep (HiddenStore G)
  | 0 => fun s => table (maybe cnt) fun y => s.opened.lookup y
  | 1 => fun s => table (maybe cnt) fun y => (s.disclosed.find? (·.2 = y)).map (·.1)
  | 2 => fun s => table (maybe (Cost.both cnt cnt)) fun p : Bytes × Bytes =>
      s.shownKems.zipIdx.find? fun c => ∃ x ∈ s.cts[c.1]?, s.secret c.1 = p.1 ∧ x.2 = p.2
  | 3 => fun s => table (maybe cnt) fun y => (s.shownPairs.find? (·.2 = y)).map (·.1)
  | 4 => fun s => table (sized 514) s.seeds
  | 5 => fun s => upto j s.cts.length | 6 => fun s => table (maybe hid) fun p => s.cts.idxOf? p
  | 7 => fun s => table (maybe (Cost.both (Cost.both seat (sized 520)) (Cost.both seat (sized (2 ^ 14))))) fun c : ℕ => (s.caps.zip s.cts)[c]?
  | 8 => fun s => table cnt fun p : Party G × Party G => (s.caps.zip s.cts).countP fun c => c.1.1 = p.1 ∧ c.2.1 = p.2
  | 9 => fun s => upto j s.kems.length | 10 => fun s => table (maybe secret) fun n : ℕ => s.kems[n]?
  | 11 => fun s => upto j s.pairs.length | 12 => fun s => table (maybe secret) fun n : ℕ => s.pairs[n]?
  | 13 => fun s => table (maybe seat) fun n => s.pairsOf.getD n none
  | 14 => fun s => upto j s.names.length | 15 => fun s => table (maybe secret) fun n : ℕ => s.names[n]?
  | 16 => fun s => asSet s.edges | 17 => fun s => table (maybe block) fun c => s.halves.lookup c
  | 18 => fun s => table (maybe hid) fun x => s.made.lookup x | 19 => fun s => asSet s.tagged
  | 20 => fun s => table (maybe block) fun c => s.disclosed.lookup c
  | 21 => fun s => asSet s.down | 22 => fun s => asSet s.shownKems | 23 => fun s => upto j s.shownKems.length
  | 24 => fun s => table (maybe block) fun c => s.shownPairs.lookup c
  | 25 => fun s => Cost.both (sized β) (sized (β + 1)) s.hedge | 26 => fun s => maybe seat s.owner
  | 27 => fun s => upto (2 ^ 25) s.pos | 28 => fun s => upto j s.sources.length
  | 29 => fun s => table (listOf hid) fun h => (encsOf s h).reverse
  | 30 => fun s => table (listOf (entry β)) fun h => (edgesOf s h).reverse
  | 31 => fun s => table (listOf (Cost.both (entry β) hid)) fun h => (madeOf s h).reverse
  | 32 => fun s => table (listOf secret) fun h => (ownedBy s.pairs s.pairsOf h).reverse
  | 33 => fun s => table (listOf secret) fun h => (ownedBy s.names s.namesOf h).reverse
  | 34 => fun s => table (listOf (calling β)) fun h => (s.unopened h).reverse
  | _ => any
structure Good (j : ℕ) (s : HiddenStore G) : Prop where
  cap : j ≤ 2 ^ 290
  lens : s.caps.length = s.cts.length ∧ s.pairsOf.length = s.pairs.length ∧ s.namesOf.length = s.names.length
  few : s.edges.length ≤ j ∧ s.made.length ≤ j
  kems : ∀ c, .inl c ∈ s.kems → c < s.cts.length
  pairs : ∀ c, .inl c ∈ s.pairs → c < s.cts.length
  edges : ∀ e ∈ s.edges, e.1.1 < s.cts.length
  made : ∀ e ∈ s.made, e.1.1 < s.cts.length
  shown : s.shownKems.Nodup ∧ ∀ c ∈ s.shownKems, c < s.cts.length
  blocks : (∀ x ∈ s.opened, x.1.length = 64) ∧ ∀ x ∈ s.disclosed, x.2.length = 64
  hedge : s.hedge.2 < 2 ^ (β - 1) + s.sources.length
  items : ∀ x ∈ s.sources, span x ≤ 2 ^ 25 ∧ ∀ y ∈ x.items, 32 ≤ width y ∧ width y ≤ 64
  last : s.pos < 2 ^ 25 → ∃ x ∈ s.sources.getLast?, x.owner = s.owner ∧ x.coin = none ∧ span x ≤ s.pos
  coins : ∀ x ∈ s.sources, x.coin ≠ none → ∃ h ∈ s.down, x.owner = some h
/-- The lists have at most j entries, and the falls to come walk at most p entries. -/
def store (j p : ℕ) : Rep (HiddenStore G) := fun s w => Good β j s ∧ weight s ≤ p ∧ ∀ i, slot β j i s (w.get (num i).path)
/-- Each list has room for one more entry. -/
def Room (j : ℕ) (s : HiddenStore G) : Prop := s.cts.length < j ∧ s.kems.length < j ∧ s.pairs.length < j ∧ s.names.length < j ∧
  s.sources.length < j ∧ s.edges.length < j ∧ s.made.length < j
/-- The reply, the store and the groups that the call states after l, with at most n heads and n' others. -/
def stating (r : Rep α) (j p : ℕ) (l : List Fact) (n n' : ℕ) : Rep (α × HiddenStore G) := fun y w => r y.1 (place 0 w) ∧ store β j p y.2 (place 1 w) ∧
  ∃ L : List Group, y.2.fixed = l ++ L.flatMap Group.points ∧ listOf (group β) L (place 2 w) ∧ L.countP Group.isHead ≤ n ∧
    L.countP (!·.isHead) ≤ n'
/-- The first part of a step. -/
abbrev direct (k : Kit G) (x : SecretCall G) (z : Seen G) : OnCells (x.Reply × HiddenStore G) := (z.s.answer k x).via (read z.m)
/-- The code g plays the first part of the light calls that P names. -/
def Light (k : Kit G) (P : SecretCall G → Prop) (g : Code) : Prop := ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ f b j p x (z : Seen G) v u w,
  P x → secCall β x v → sees z u → store β j p z.s w → Room j z.s → Cost.Ex E δ (near false (big β + 2 ^ 13) f) (pair v (pair u w)) (direct k x z)
    (Cost.both (secReply b x) (store β j (p + 4))) g (256 * big β + 8 * π + 2 * f)
/-- The same for calls on whole streams, which state at most n groups and take A steps and F calls. -/
def Heavy (k : Kit G) (P : SecretCall G → Prop) (n A F : ℕ) (g : Code) : Prop := ∀ (E : Library) (β π : ℕ) [Lends E G k β π] δ f b j p x
  (z : Seen G) v u w, P x → secCall β x v → sees z u → store β j p z.s w → Cost.Ex E δ (near true (2 ^ 15) f) (pair v (pair u w)) (direct k x z)
    (stating β (secReply b x) j p z.s.fixed 0 n) g (A + F * f)

variable {β} {s' : HiddenStore G}
theorem slot_mono {j' u} (h : slot β j i s u) (e : j ≤ j') : slot β j' i s u := by
  unfold slot at *; split at h <;> first | exact ⟨h.1, h.2.trans e⟩ | exact h
theorem store.mono {j' p'} (h : store β j p s w) (e : j ≤ j') (e' : p ≤ p') (l : j' ≤ 2 ^ 290) : store β j' p' s w :=
  ⟨{ h.1 with cap := l, few := ⟨h.1.few.1.trans e, h.1.few.2.trans e⟩ }, h.2.1.trans e', fun i => slot_mono (h.2.2 i) e⟩
theorem store.room (h : store β j p s w) : Room (j + 1) s :=
  ⟨Nat.lt_succ_of_le (h.2.2 5).2, Nat.lt_succ_of_le (h.2.2 9).2, Nat.lt_succ_of_le (h.2.2 11).2, Nat.lt_succ_of_le (h.2.2 14).2,
    Nat.lt_succ_of_le (h.2.2 28).2, Nat.lt_succ_of_le h.1.few.1, Nat.lt_succ_of_le h.1.few.2⟩
/-- The store does not read the statements. -/
theorem store.fixed (h : store β j p s w) (l : List Fact) : store β j p { s with fixed := l } w :=
  ⟨{ h.1 with }, h.2.1, fun i => by have := h.2.2 i; unfold slot at *; split at this <;> exact this⟩
theorem Ev.store (h : Ev E v s (store β j p) c m) : Good β j s ∧ weight s ≤ p := let ⟨_, _, _, g, _⟩ := h.out; ⟨g.1, g.2.1⟩

/-! ## Reads and writes of fields -/
abbrev getCode (i : ℕ) (c : Code) : Code := ap .get c (.num i)
theorem ev_slot (i : ℕ) (h : Ev E v s (store β j p) c m) (l : i < 2 ^ 6 := by decide) : Ev E v s (slot β j i) (getCode i c) (m + 23) :=
  have := Nat.size_le.2 l
  (h.op (k := 14) .get (ev_num i 7 (by omega)) fun _ _ g g' => by
    rw [g'.1]; exact ⟨g.2.2 i, by change 2 * (i.size + 1) ≤ 14; omega⟩).le (by omega)
/-- The fields in I hold s', and the others hold s. -/
def partly (β j : ℕ) (s s' : HiddenStore G) : Rep (List ℕ) := fun I w => ∀ i, slot β j i (if i ∈ I then s' else s) (w.get (num i).path)
theorem ev_begin (s' : HiddenStore G) (h : Ev E v s (store β j p) c m) : Ev E v [] (partly β j s s') c m := h.as fun _ g i => by simpa using g.2.2 i
abbrev putCode (i : ℕ) (c c' : Code) : Code := ap .put c (.pair (.num i) c')
theorem ev_put (i : ℕ) {I : List ℕ} (h : Ev E v I (partly β j s s') c m) (h' : Ev E v s' (slot β j i) c' m') (l : i < 2 ^ 6 := by decide) :
    Ev E v (i :: I) (partly β j s s') (putCode i c c') (m + m' + 24) :=
  have := Nat.size_le.2 l
  (h.op (k := 14) .put ((ev_num i 7 (by omega)).two h') fun u _ g ⟨_, y, e, g₁, g₂⟩ => by
    subst e; obtain ⟨rfl, -⟩ := g₁
    refine ⟨fun i' => ?_, by change 2 * (i.size + 1) ≤ 14; omega⟩
    change slot β j i' _ ((u.put (num i).path y).get _)
    rw [get_put]
    by_cases q : i' = i
    · subst q; simpa using g₂
    · simpa [q] using g i').le (by omega)
theorem ev_done {I : List ℕ} (h : Ev E v I (partly β j s s') c m) (g : Good β j s') (l : weight s' ≤ p)
    (e : ∀ i ∉ I, ∀ u, slot β j i s u → slot β j i s' u := by
      intro _ n _; unfold slot; split <;> first | exact id | exact absurd (by decide) n) : Ev E v s' (store β j p) c m :=
  h.as fun _ u => ⟨g, l, fun i => by have := u i; split_ifs at this with q; exacts [this, e i q _ this]⟩
end MoulinMajority.Adaptive.OnBytes.Code.Relay
