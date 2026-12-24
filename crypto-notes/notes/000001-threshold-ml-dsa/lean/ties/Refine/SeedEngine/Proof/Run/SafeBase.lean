import Refine.SeedEngine.Statement.Safe
import Refine.SeedEngine.Proof.Plan.Facts
/-! # What stands in memory at each point of a run -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Safe
open Aeneas Aeneas.Std Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {P : Plan} {me σ : ℕ} {m m' : Mem}

/-- The vector has the form of its ring. -/
def Shape (ring : Ring) (v : Vec) : Prop := match ring with
  | .Residue => ∃ l, v = .q l
  | .F => ∃ l, v = .f l
  | .Z _ | .L _ => ∃ l, v = .sized l
  | .P => ∃ l, v = .big l
  | .Six => ∃ l, v = .six l
  | .Short => ∃ l, v = .ten l
  | .P26 => ∃ l, v = .p26 l
  | .Large => ∃ l, v = .large l
  | .Large6 => ∃ l, v = .large6 l
  | _ => ∃ l, v = .k l
def IsK (v : Vec) : Prop := ∃ l, v = .k l
theorem IsK.there {v : Vec} (h : IsK v) : v.There := by obtain ⟨l, rfl⟩ := h; simp [Vec.There]
theorem isK_k (l : List K) : IsK (.k l) := ⟨l, rfl⟩
theorem k_there (l : List K) : (Vec.k l).There := by simp [Vec.There]
theorem IsK.add {a b : Vec} (h : IsK a) (h' : IsK b) : IsK (a.add b) := by
  obtain ⟨l, rfl⟩ := h; obtain ⟨l', rfl⟩ := h'; exact ⟨_, rfl⟩
theorem IsK.mul {a b : Vec} (h : IsK a) (h' : IsK b) : IsK (a.mul b) := by
  obtain ⟨l, rfl⟩ := h; obtain ⟨l', rfl⟩ := h'; exact ⟨_, rfl⟩
theorem Shape.there {ring v} (h : Shape ring v) : v.There := by
  cases ring <;> obtain ⟨l, rfl⟩ := h <;> simp [Vec.There]
theorem Shape.add {ring a b} (h : Shape ring a) (h' : Shape ring b) : Shape ring (a.add b) := by
  cases ring <;> obtain ⟨l, rfl⟩ := h <;> obtain ⟨l', rfl⟩ := h' <;> exact ⟨_, rfl⟩
theorem Shape.bit {v} (h : Shape .Bit v) : IsK v := h
theorem shape_decode {ring c b v} (hr : RingOk ring) (h : decode ring c b = some v) : Shape ring v := by
  rcases hr with (rfl | rfl | rfl | rfl) | (⟨n, rfl | rfl, -⟩ | rfl | rfl | rfl | rfl) | rfl | rfl <;> simp only [decode] at h
  rotate_left 2
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h
  all_goals obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, rfl⟩
theorem isK_of_isVec {a b c d v} (h : IsVec a b .Bit c d v) (t : v.There) : IsK v := by
  cases v with
  | k l => exact ⟨l, rfl⟩
  | none => exact absurd rfl t
  | _ => cases d <;> simp [IsVec] at h

/-- Vectors of bits that are there are lists over K. -/
structure Bits (P : Plan) (m : Mem) : Prop where
  points : ∀ w, (node P w).ring = .Bit → (m.points w).There → IsK (m.points w)
  values : ∀ w, (node P w).ring = .Bit → (m.values w).There → IsK (m.values w)
  publics : ∀ p, (shown P p).ring = .Bit → (m.publics p).There → IsK (m.publics p)
def IsDrawn (P : Plan) (w : ℕ) : Prop := ∃ G a, (node P w).op = .Drawn G a ∨ (node P w).op = .Second G a
def IsZ (P : Plan) (w : ℕ) : Prop := ∃ n, (node P w).ring = .Z n
/-- The party holds values only of wires that it knows. -/
def Known (P : Plan) (me : ℕ) (m : Mem) : Prop := ∀ w < P.nodes.val.length, (m.values w).There → Knows P w me
/-- Nothing is lost. -/
structure More (m m' : Mem) : Prop where
  points : ∀ w, (m.points w).There → (m'.points w).There
  values : ∀ w, (m.values w).There → (m'.values w).There
  publics : ∀ p, (m.publics p).There → (m'.publics p).There
/-- Nothing is lost, drawn points stay, bits keep their form, and so do the stars and the points modulo 2^n that stand before round σ. -/
structure Grows (P : Plan) (me σ : ℕ) (m m' : Mem) : Prop extends More m m' where
  drawn : ∀ w < P.nodes.val.length, IsDrawn P w → m'.points w = m.points w
  bits : Bits P m → Bits P m'
  known : Known P me m → Known P me m'
  stars : m'.stars = m.stars
  still : ∀ w, IsZ P w → (node P w).ready.val < σ → m'.points w = m.points w
theorem More.refl (m : Mem) : More m m := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
theorem More.trans {a b c : Mem} (h : More a b) (h' : More b c) : More a c :=
  ⟨fun w t => h'.points w (h.points w t), fun w t => h'.values w (h.values w t), fun w t => h'.publics w (h.publics w t)⟩
theorem Grows.refl (P : Plan) (m : Mem) : Grows P me σ m m := ⟨.refl m, fun _ _ _ => rfl, id, id, rfl, fun _ _ _ => rfl⟩
theorem Grows.trans {a b c : Mem} (h : Grows P me σ a b) (h' : Grows P me σ b c) : Grows P me σ a c :=
  ⟨h.toMore.trans h'.toMore, fun w hw t => (h'.drawn w hw t).trans (h.drawn w hw t), fun t => h'.bits (h.bits t),
    fun t => h'.known (h.known t), h'.stars.trans h.stars, fun w a b => (h'.still w a b).trans (h.still w a b)⟩
theorem grows_foldl {α : Type} (f : Mem → α → Mem) (l : List α) (h : ∀ m, ∀ a ∈ l, Grows P me σ m (f m a)) (m : Mem) :
    Grows P me σ m (l.foldl f m) := by
  induction l generalizing m with
  | nil => exact .refl P m
  | cons a l ih => exact (h m a (by simp)).trans (ih (fun m b hb => h m b (by simp [hb])) _)
theorem there_update {x : ℕ → Vec} {w u : ℕ} {v : Vec} (hv : v.There) (h : (x u).There) : (update x w v u).There := by
  by_cases e : u = w
  · subst e; simpa using hv
  · simpa [update_of_ne e] using h
theorem isK_update {x : ℕ → Vec} {w u : ℕ} {v : Vec} {p : ℕ → Prop} (hv : p w → IsK v) (h : p u → (x u).There → IsK (x u)) :
    p u → (update x w v u).There → IsK (update x w v u) := by
  by_cases e : u = w
  · subst e; intro a _; simpa using hv a
  · simpa [update_of_ne e] using h
theorem grows_handed (h : ℕ → Vec) : Grows P me σ m { m with handed := h } := ⟨⟨fun _ h => h, fun _ h => h, fun _ h => h⟩, fun _ _ _ => rfl,
  fun b => ⟨b.points, b.values, b.publics⟩, id, rfl, fun _ _ _ => rfl⟩
theorem grows_points {w : ℕ} {v : Vec} (hw : ¬ IsDrawn P w) (hv : v.There) (hk : (node P w).ring = .Bit → IsK v)
    (hz : IsZ P w → σ ≤ (node P w).ready.val) :
    Grows P me σ m { m with points := update m.points w v } :=
  ⟨⟨fun _ => there_update hv, fun _ h => h, fun _ h => h⟩, fun u _ t => update_of_ne (fun e : u = w => hw (e ▸ t)) _ _,
    fun b => ⟨fun u => isK_update (p := fun u => (node P u).ring = .Bit) hk (b.points u), b.values, b.publics⟩, id, rfl,
    fun u a b => update_of_ne (fun e : u = w => by subst e; have := hz a; omega) _ _⟩
theorem grows_values {w : ℕ} {v : Vec} (hv : v.There) (hk : (node P w).ring = .Bit → IsK v) (kn : Knows P w me) :
    Grows P me σ m { m with values := update m.values w v } :=
  ⟨⟨fun _ h => h, fun _ => there_update hv, fun _ h => h⟩, fun _ _ _ => rfl,
    fun b => ⟨b.points, fun u => isK_update (p := fun u => (node P u).ring = .Bit) hk (b.values u), b.publics⟩, fun b u hu t => by
      by_cases e : u = w
      · exact e ▸ kn
      · exact b u hu (by simpa [update_of_ne e] using t), rfl, fun _ _ _ => rfl⟩
theorem grows_publics {p : ℕ} {v : Vec} (hv : v.There) (hk : (shown P p).ring = .Bit → IsK v) :
    Grows P me σ m { m with publics := update m.publics p v } :=
  ⟨⟨fun _ h => h, fun _ h => h, fun _ => there_update hv⟩, fun _ _ _ => rfl,
    fun b => ⟨b.points, b.values, fun u => isK_update (p := fun u => (shown P u).ring = .Bit) hk (b.publics u)⟩, id, rfl,
    fun _ _ _ => rfl⟩

/-- A wire that stays: no blind, and no mask that a reply uses up. -/
def Free (P : Plan) (w : ℕ) : Prop := w < P.nodes.val.length ∧
  (∀ s ∈ P.steps.val, (s.out.isSome → s.mask.map (·.val) ≠ some w) ∧ ∀ a ∈ s.also.val, a.1.val ≠ w) ∧
  ∀ G a, (node P w).op = .Drawn G a ∨ (node P w).op = .Second G a → DrawnFrom P w .Source ∨ DrawnFrom P w .Mask
theorem free_of {w r : ℕ} (h : StandsBy P w r) : Free P w := ⟨h.1, h.2.2⟩
/-- The wire was tested before a message up to round c, or a reply up to round d gave it, or it is drawn. -/
def Due (P : Plan) (c d w : ℕ) : Prop :=
  (node P w).ready.val < c ∨ ((node P w).op = .Shown ∧ (node P w).ready.val ≤ d) ∨ IsDrawn P w
/-- The reply of the place is stored. -/
def Stored (s : Step) : Prop := ¬ (s.ring = .Bit ∧ s.mask.isSome ∧ s.read = false)
/-- A star that was kept in the first s messages, on wires that stay. -/
def StarAt (P : Plan) (s : ℕ) (x : ℕ → Vec) (e : (ℕ × ℕ) × Vec) : Prop := ∃ n count, StarOk P (.Z n) count e.1.1 e.1.2 ∧
  (∀ w ∈ [e.1.1, e.1.2], Free P w ∧ IsZ P w ∧ (node P w).ready.val < s) ∧ e.2 = starred (.Z n) count (x e.1.1) (x e.1.2)
theorem StarAt.keep {s s' x x' e} (h : StarAt P s x e) (le : s ≤ s') (same : ∀ w, Free P w → IsZ P w → (node P w).ready.val < s → x' w = x w) :
    StarAt P s' x' e := by
  obtain ⟨n, c, a, b, e⟩ := h
  refine ⟨n, c, a, fun w hw => ⟨(b w hw).1, (b w hw).2.1, (b w hw).2.2.trans_le le⟩, ?_⟩
  have s (w) (hw) := same w (b w hw).1 (b w hw).2.1 (b w hw).2.2
  rw [s _ (by simp), s _ (by simp), e]
/-- The places of the first s rounds. -/
def sentSteps (P : Plan) (s : ℕ) : ℕ := ((List.range P.steps.val.length).filter fun p => (step P p).round.val ≤ s).length
/-- What is there after d replies, c tests, e drops and s messages. -/
structure Mems (P : Plan) (me : ℕ) (m : Mem) (d c e s : ℕ) : Prop where
  points : (preparers P).testBit me → ∀ w, Free P w → Due P c d w → e ≤ lastRead P w → (m.points w).There
  values : ∀ w, Free P w → Due P c s w → Knows P w me → (m.values w).There
  masks : ∀ p < P.steps.val.length, ∀ a ∈ (step P p).mask, d < (step P p).round.val → IsDrawn P a.val ∨ (node P a.val).ready.val < c →
    Shape (step P p).ring (m.points a.val) ∧ (Knows P a.val me → (m.values a.val).There)
  publics : ∀ p < P.steps.val.length, (step P p).round.val ≤ d → Stored (step P p) → ∀ u ∈ (step P p).public, (m.publics u.val).There
  bits : Bits P m
  stars : ∀ a ∈ m.stars, StarAt P s m.points a
  few : m.stars.length ≤ 673 * sentSteps P s
  also : ∀ p < P.steps.val.length, ∀ a ∈ (step P p).also.val, d < (step P p).round.val → Shape (step P p).ring (m.points a.1.val)
/-- The wire was formed. -/
def Formed (P : Plan) (me : ℕ) (m : Mem) (w : ℕ) : Prop := (m.points w).There ∧ (Knows P w me → (m.values w).There)
/-- The sums of bits from round c on wait or are formed. -/
def Waits (P : Plan) (me : ℕ) (m : Mem) (wait : List (List ℕ)) (c : ℕ) : Prop :=
  wait.length = rounds P + 1 ∧ (∀ l ∈ wait, ∀ w ∈ l, w < P.nodes.val.length ∧ Local (node P w).op) ∧
  ∀ w < P.nodes.val.length, Local (node P w).op → c ≤ (node P w).ready.val → (node P w).ready.val ≤ rounds P →
    w ∈ wait[(node P w).ready.val]! ∨ Formed P me m w

theorem low_bit {w : ℕ} (h : NodeOk P w) {b} (e : (node P w).op = .Low b) : (node P w).ring = .Bit ∧ ∀ j, ¬ Knows P w j := by
  obtain ⟨-, -, -, -, h⟩ := h
  rw [e] at h
  exact ⟨h.1, fun j => by simp [Knows, h.2.2.2.2.2]⟩
/-- A mask is drawn, or it is the low bit of a wire. -/
theorem mask_kind (hp : Framed P) {p : ℕ} (hp' : p < P.steps.val.length) {a : Wire} (ha : a ∈ (step P p).mask) :
    IsWire P a.val (step P p).ring (step P p).count.val ∧ (IsDrawn P a.val ∨ (∃ b, (node P a.val).op = .Low b) ∧ (step P p).ring = .Bit) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -⟩ := hp.steps p hp'
  obtain ⟨hw, ⟨G, i, e⟩ | ⟨b, e⟩⟩ := hm a ha
  · exact ⟨hw, .inl ⟨G, i, .inl e⟩⟩
  · exact ⟨hw, .inr ⟨⟨b, e⟩, hw.2.1.symm.trans (low_bit (hp.nodes _ hw.1) e).1⟩⟩
/-- A further mask is drawn, and its wire stands after the round. -/
theorem also_facts (hp : Framed P) {p : ℕ} (hp' : p < P.steps.val.length) {a : Wire × Wire} (ha : a ∈ (step P p).also.val) :
    (step P p).kind = .Kept ∧ LaneRing (step P p).ring ∧ IsWire P a.1.val (step P p).ring (step P p).count.val ∧
      IsWire P a.2.val (step P p).ring (step P p).count.val ∧ IsDrawn P a.1.val ∧ (node P a.2.val).op = .Shown ∧
      (node P a.2.val).ready = (step P p).round := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨-, h⟩, -⟩ := hp.steps p hp'
  obtain ⟨a1, a2, a3, a4, ⟨G, i, a5⟩, a6⟩ := h a ha
  exact ⟨a1, a2, a3, a4, ⟨G, i, .inl a5⟩, a6⟩
theorem Mems.grows {d c e s : ℕ} (hp : Framed P) (h : Mems P me m d c e s) (g : Grows P me s m m') : Mems P me m' d c e s := by
  refine ⟨fun t w a b c => g.points w (h.points t w a b c), fun w a b c => g.values w (h.values w a b c), fun p hp' a ha t u => ?_,
    fun p a b c u hu => g.publics _ (h.publics p a b c u hu), g.bits h.bits,
    fun a ha => (h.stars a (g.stars ▸ ha)).keep le_rfl fun w _ => g.still w, g.stars ▸ h.few, fun p hp' a ha t => by
      rw [g.drawn _ (also_facts hp hp' ha).2.2.1.1 (also_facts hp hp' ha).2.2.2.2.1]; exact h.also p hp' a ha t⟩
  refine ⟨?_, fun k => g.values _ ((h.masks p hp' a ha t u).2 k)⟩
  obtain ⟨hw, hd | hd⟩ := mask_kind hp hp' ha
  · rw [g.drawn _ hw.1 hd]; exact (h.masks p hp' a ha t u).1
  · rw [hd.2]; exact (g.bits h.bits).points _ (hw.2.1.trans hd.2) (g.points _ (h.masks p hp' a ha t u).1.there)
theorem Waits.more {wait c} (h : Waits P me m wait c) (g : More m m') : Waits P me m' wait c :=
  ⟨h.1, h.2.1, fun w a b c d => (h.2.2 w a b c d).imp_right fun t => ⟨g.points w t.1, fun k => g.values w (t.2 k)⟩⟩

theorem bang {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
theorem bang_mem {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := bang h ▸ List.getElem_mem h

/-! ## Last reads -/
theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left ..
    · exact (ih h).trans (le_max_right ..)
theorem le_lastRead {w r : ℕ} (h : (w, r) ∈ readers P) : r ≤ lastRead P w :=
  le_foldr_max (List.mem_map.2 ⟨(w, r), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩)
theorem read_own {w : ℕ} (hw : w < P.nodes.val.length) :
    (if (node P w).ring = .Bit ∧ (node P w).output = false then (node P w).ready.val else Usize.max) ≤ lastRead P w := by
  refine le_lastRead ?_
  simp only [readers, List.mem_append, List.mem_flatMap, List.mem_range]
  exact .inl (.inl (.inl ⟨w, hw, .inr (by simp)⟩))
theorem read_ready {w : ℕ} (hw : w < P.nodes.val.length) : (node P w).ready.val ≤ lastRead P w := by
  have := read_own (P := P) hw
  have : (node P w).ready.val ≤ Usize.max := by scalar_tac
  split at * <;> omega
theorem read_other {w : ℕ} (hw : w < P.nodes.val.length) (h : (node P w).ring ≠ .Bit) : Usize.max ≤ lastRead P w := by
  simpa [h] using read_own (P := P) hw
theorem step_mem {p : ℕ} (hp : p < P.steps.val.length) : step P p ∈ P.steps.val := by
  rw [step, bang hp]; exact List.getElem_mem hp
theorem exists_step {s : Step} (h : s ∈ P.steps.val) : ∃ p < P.steps.val.length, step P p = s := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem h
  exact ⟨p, hp, by rw [step, bang hp]⟩
theorem line_mem {i : ℕ} (hi : i < P.lines.val.length) : line P i ∈ P.lines.val := by
  rw [line, bang hi]; exact List.getElem_mem hi
theorem read_mask {s : Step} (h : s ∈ P.steps.val) {a : Wire} (ha : a ∈ s.mask) : Usize.max ≤ lastRead P a.val := by
  refine le_lastRead ?_
  simp only [readers, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inl (.inr ⟨s, h, a, .inl (by simpa using ha), rfl⟩)
theorem read_also {s : Step} (h : s ∈ P.steps.val) {a : Wire × Wire} (ha : a ∈ s.also.val) : Usize.max ≤ lastRead P a.1.val := by
  refine le_lastRead ?_
  simp only [readers, List.mem_append, List.mem_flatMap, List.mem_map]
  exact .inl (.inr ⟨s, h, a.1, .inr ⟨a, ha, rfl⟩, rfl⟩)
/-- The masks that the reply to a place may use up. -/
def spent (s : Step) : List Wire := s.mask.toList ++ s.also.val.map (·.1)
theorem spent_nodup (F : FlowOk P) {p : ℕ} (hp : p < P.steps.val.length) : (spent (step P p)).Nodup :=
  (List.nodup_flatMap.1 F.also.1).1 _ (step_mem hp)
theorem spent_apart (F : FlowOk P) {p q : ℕ} (hp : p < P.steps.val.length) (hq : q < P.steps.val.length) (ne : p ≠ q) {a b : Wire}
    (ha : a ∈ spent (step P p)) (hb : b ∈ spent (step P q)) : a.val ≠ b.val := fun e => by
  obtain rfl : a = b := UScalar.eq_of_val_eq e
  have h := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 F.also.1).2
  rw [step, bang hp] at ha
  rw [step, bang hq] at hb
  rcases Nat.lt_or_gt_of_ne ne with c | c
  · exact h p q hp hq c ha hb
  · exact h q p hq hp c hb ha
/-- The wires of a line beside those of its form. -/
abbrev beside (L : Line) : List Wire := L.wire.toList ++ L.parts.val ++ L.dot.toList.flatMap fun d => [d.left.wire, d.right.wire]
theorem read_product {L : Line} (h : L ∈ P.lines.val) {p : Wire × Wire} (hp : p ∈ L.form.products.val) {w : ℕ}
    (hw : w = p.1.val ∨ w = p.2.val) : P.weighed.val + (if (P.folds.val[0]!).blocks.val = [] then 0 else 1) +
      (P.folds.val[0]!).split.toNat ≤ lastRead P w := by
  refine le_lastRead ?_
  simp only [readers, List.mem_append, List.mem_flatMap]
  exact .inl (.inl (.inr ⟨L, h, .inl ⟨p, hp, by rcases hw with rfl | rfl <;> simp⟩⟩))
theorem read_line {L : Line} (h : L ∈ P.lines.val) {w : ℕ} (hw : w ∈ formWires L.form ++ nats (beside L)) :
    P.weighed.val ≤ lastRead P w := by
  have other {a : Wire} (ha : a ∈ L.form.linear.toList ++ beside L) : P.weighed.val ≤ lastRead P a.val := by
    refine le_lastRead ?_
    simp only [readers, List.mem_append, List.mem_flatMap]
    exact .inl (.inl (.inr ⟨L, h, .inr (List.mem_map.2 ⟨a, by simpa only [List.append_assoc] using ha, rfl⟩)⟩))
  rcases List.mem_append.1 hw with hw | hw
  · rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨p, hp, hw⟩ := List.mem_flatMap.1 hw
      have := read_product h hp (w := w) (by simpa using hw); omega
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
      exact other (List.mem_append_left _ ha)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    exact other (List.mem_append_right _ ha)
theorem read_leaf (h : LinkOk P) {l : Link} (hl : l ∈ P.link) {d : Dealer} (hd : d ∈ dealers P) {w : ℕ} (hw : w ∈ leafWires P d) :
    l.after.val + 4 ≤ lastRead P w := by
  refine le_lastRead ?_
  have e : P.link = some l := hl
  simp only [readers, List.mem_append, List.mem_flatMap]
  refine .inr ⟨l, by simp [e], ?_⟩
  have D := h.dealers d hd
  rcases List.mem_append.1 hw with hw | hw
  · simp only [numberWires, List.mem_flatMap, List.mem_map] at hw
    obtain ⟨i, hi, b, hb, rfl⟩ := hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have lt := D.numbers.2.2.1 j hj
    refine List.mem_map.2 ⟨b.1, List.mem_append.2 (.inl (List.mem_flatMap.2 ⟨numbersAt P j.val, ?_, List.mem_map.2 ⟨b, hb, rfl⟩⟩)), rfl⟩
    rw [numbersAt, bang lt]; exact List.getElem_mem lt
  · have hd' : d ∈ l.dealers.val := by simpa [dealers, e] using hd
    obtain ⟨u, hs, hw⟩ := List.mem_flatMap.1 hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact List.mem_map.2 ⟨_, List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨d, hd', List.mem_flatMap.2 ⟨_, hs, by simp⟩⟩)), rfl⟩
    · exact List.mem_map.2 ⟨_, List.mem_append.2 (.inr (List.mem_flatMap.2 ⟨d, hd', List.mem_flatMap.2 ⟨_, hs, by simp⟩⟩)), rfl⟩
theorem rounds_max (W : Words64) (h : Framed P) : rounds P < Usize.max := by
  have := h.lengths.2.2.2.2.2.1; rw [cap_eq] at this; rw [umax W]; omega
theorem rounds_lt (W : Words64) (h : Plain P) : rounds P < Usize.max := rounds_max W h.toFramed

/-! ## Steps that may halt -/
/-- The step finds all that it reads, and its result meets Q. -/
def Fine {α : Type} (a : Halts α) (Q : α → Prop) : Prop := a ≠ .error .missing ∧ ∀ r, a = .ok r → Q r
section
variable {α β : Type} {Q : α → Prop} {R : β → Prop}
theorem Fine.pure {a : α} (h : Q a) : Fine (pure a) Q := ⟨by simp [Pure.pure, Except.pure], fun r e => by cases e; exact h⟩
theorem Fine.bind {a : Halts α} {f : α → Halts β} (h : Fine a Q) (hf : ∀ r, Q r → Fine (f r) R) : Fine (a >>= f) R := by
  cases a with
  | ok r => exact hf r (h.2 r rfl)
  | error e => exact ⟨fun c => h.1 (by cases c; rfl), fun r c => by cases c⟩
theorem Fine.map {a : Halts α} {f : α → β} (h : Fine a fun r => R (f r)) : Fine (f <$> a) R := by
  cases a with
  | ok r => exact ⟨fun c => (by cases c), fun r' c => by cases c; exact h.2 r rfl⟩
  | error e => exact ⟨fun c => h.1 (by cases c; rfl), fun r c => by cases c⟩
theorem Fine.mono {a : Halts α} {Q' : α → Prop} (h : Fine a Q) (i : ∀ r, Q r → Q' r) : Fine a Q' := ⟨h.1, fun r e => i r (h.2 r e)⟩
theorem Fine.need {p : Prop} {f : Unit → Halts β} (hp : p) (hf : Fine (f ()) R) : Fine (need p >>= f) R := by
  simpa [Batch.need, hp, Bind.bind, Except.bind] using hf
theorem Fine.draws {o : Option α} (h : ∀ r, o = some r → Q r) : Fine (draws o) Q := by
  cases o with
  | none => exact ⟨fun c => (by cases c), fun r c => by cases c⟩
  | some r => exact ⟨fun c => (by cases c), fun r' c => by cases c; exact h r rfl⟩
theorem Fine.dry : Fine (.error .dry) Q := ⟨fun c => (by cases c), fun r c => by cases c⟩
end

end Refine.SeedEngine.Batch.Proof.Safe
