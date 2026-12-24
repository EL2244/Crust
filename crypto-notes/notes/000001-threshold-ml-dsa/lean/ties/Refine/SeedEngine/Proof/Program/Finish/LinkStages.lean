import Refine.SeedEngine.Proof.Program.Finish.Fine
import Refine.SeedEngine.Proof.Program.Effects
import Refine.SeedEngine.Proof.Program.Turns
/-! # The stages of the link, and what each keeps -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c c' c'' : Program} {n m : ℕ}

/-- c' is sound, extends c, and has its numbers and slot. -/
structure Keep (c c' : Program) (m : ℕ) : Prop where
  sound : Sound c' m
  ext : Extends c c'
  numbers : c'.plan.numbers = c.plan.numbers
  slot : c'.slot = c.slot
  late : Late c → Late c'
  short : Short c → Short c'
  outer : Outer c → Outer c'
theorem Keep.refl (h : Sound c n) : Keep c c n := ⟨h, .refl c, rfl, rfl, id, id, id⟩
theorem Keep.trans (h : Keep c c' n) (h' : Keep c' c'' m) : Keep c c'' m :=
  ⟨h'.sound, h.ext.trans h'.ext, h'.numbers.trans h.numbers, h'.slot.trans h.slot, h'.late ∘ h.late, h'.short ∘ h.short, h'.outer ∘ h.outer⟩
theorem Keep.mono (h : Keep c c' n) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 20) : Keep c c' m := ⟨h.sound.mono hm hs, h.ext, h.numbers, h.slot, h.late, h.short, h.outer⟩
theorem late_snoc {v : alloc.vec.Vec Step} {s : Step} (hl : v.val.length + 1 < 2 ^ 32) (h : ∀ t ∈ v.val, 0 < t.round.val) (hs : 0 < s.round.val) :
    ∀ t ∈ (snoc v s).val, 0 < t.round.val := by
  rw [snoc_val _ hl]; intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact h t ht
  · rwa [List.mem_singleton.1 ht]
/-- Wire w exists and has this count. -/
def Counts (c : Program) (w : Wire) (k : ℕ) : Prop := w.val < c.plan.nodes.val.length ∧ (node c.plan w.val).count.val = k
theorem Counts.mono {w k} (h : Counts c w k) (e : Extends c c') : Counts c' w k := ⟨(e.node h.1).1, by rw [(e.node h.1).2.2.1, h.2]⟩

section
variable (h : Sound c n) (hm : m < 2 ^ 32 - 2 ^ 20)
include h
theorem keep_need (p : Prop) : Keep c (need c p) n := ⟨h.need p, extends_need h p, rfl, rfl, id, id, id⟩
include hm
theorem keep_drawn (u : Use) (family : Family) {ring : Ring} {count : Usize} (hr : RingOk ring)
    (h1 : n + room ring count.val + count.val + 1 ≤ m) : Keep c (drawn u family ring count false c).2 m :=
  ⟨h.drawn hm u family false hr (by omega) (by omega), extends_drawn h .., rfl, rfl, id, id, id⟩
theorem keep_listed (j : Usize) {ring : Ring} {count round : Usize} (hr : RingOk ring)
    (h1 : n + count.val + room ring count.val + 4 ≤ m) (h2 : 0 < round.val ∧ round.val ≤ m) :
    Keep c (listed' j ring count round c).2 m ∧ Counts (listed' j ring count round c).2 (listed' j ring count round c).1 count.val := by
  have l1 := h.lengths.1
  have l2 := h.steps_le
  have := h.small
  refine ⟨⟨h.masked hm _ _ _ hr h1 ⟨h2.2, rfl, vec_nil, vec_nil⟩, extends_masked h .., rfl, rfl, fun hl => ?_, id, id⟩, ?_⟩
  · unfold Late listed'; rw [masked_steps]; exact late_snoc (by omega) hl h2.1
  · have e : (listed' j ring count round c).1.val = c.plan.nodes.val.length + 1 := outOf_val c _ _ (by omega)
    unfold Counts node
    rw [e]; unfold listed'
    rw [masked_nodes, snoc_val _ (by rw [snoc_val _ (by omega)]; simp; omega), snoc_val _ (by omega)]
    simp [bare]
theorem keep_told (s : Step) (hr : RingOk s.ring) (h1 : n + s.count.val + 2 ≤ m)
    (hs : s.round.val ≤ m ∧ s.dot = none ∧ s.parts.val = [] ∧ s.also.val = [] ∧ s.mask = none) (ho : s.out = none) (h0 : 0 < s.round.val) :
    Keep c (told s c).2 m := by
  have l2 := h.steps_le
  have := h.small
  refine ⟨h.told hm s hr h1 hs, extends_told h s ho, rfl, rfl, fun hl => ?_, id, id⟩
  unfold Late; rw [told_steps]; exact late_snoc (by omega) hl h0
theorem keep_given {count ready : Usize} (h1 : n + 1 ≤ m) (h2 : count.val ≤ m) (h3 : ready.val ≤ m) :
    Keep c (given .K count ready 0#u32 c).2 m ∧ (given .K count ready 0#u32 c).1.val < (given .K count ready 0#u32 c).2.plan.nodes.val.length := by
  have l1 := h.lengths.1
  have := h.small
  refine ⟨(keep_need h _).trans ⟨(h.need _).addNode hm _ h1 ⟨ok_k, h2, h3, h.slotOf_lt _, trivial⟩,
    extends_addNode (h.need _) _, rfl, rfl, id, id, id⟩, ?_⟩
  show (word c.plan.nodes.val.length).val < (snoc c.plan.nodes _).val.length
  rw [word_val (by omega), snoc_val _ (by omega)]; simp
theorem keep_line {ring : Ring} {count : Usize} {f : Form} (w : Option Wire) (u : Option Public) {slot : Option Usize} (rule : ℕ)
    (h1 : n + (count.val + 1) * (f.products.val.length + 1) ≤ m) (hl : RingOk ring ∧ f.star = none ∧ formWires f ≠ [] ∧
    (∀ w ∈ formWires f, w < c.plan.nodes.val.length) ∧ ∀ s ∈ slot, s.val < c.plan.terms.slots.val) (hf : f.products.val.length ≤ 1)
    (hk : ring = .K := by rfl) : Keep c (addLine ring count f w u slot rule c) m := by
  have l := h.lines_le
  have := h.small
  refine ⟨h.addLine hm w u rule h1 hl, extends_addLine h .., rfl, rfl, id, fun hs L hL => ?_,
    fun hs L hL => (mem_snoc hL).elim (hs L) fun e => e ▸ not_inner (hk ▸ .inr (.inr (.inl rfl)))⟩
  rw [addLine_lines, snoc_val _ (by omega), List.mem_append, List.mem_singleton] at hL
  rcases hL with hL | rfl
  · exact hs L hL
  · exact lt_of_le_of_lt hf (by norm_num)
end

/-- The form that opens a coin. -/
def coinForm (w : Wire) : Form := ⟨vec [], some w, none⟩
theorem coinForm_wires (w : Wire) : formWires (coinForm w) = [w.val] := by simp [formWires, coinForm]
theorem keep_opened (h : Sound c n) (hm : m < 2 ^ 32 - 2 ^ 20) {w : Wire} (U : U32) {after : ℕ} (hw : w.val < c.plan.nodes.val.length)
    (hn : (node c.plan w.val).ring = .K ∧ (node c.plan w.val).count = 1#usize ∧ (node c.plan w.val).ready = 0#usize)
    (h1 : n + 5 ≤ m) (h2 : after + 3 ≤ m) : Keep c (opened (coinForm w) U (word after) 8 c).2 m := by
  have e3 : head c (coinForm w) = node c.plan w.val := by simp [head, coinForm_wires]
  have r1 : (sends c .Open (coinForm w) U (word after)).round.val = after + 1 := by
    simp only [sends, bare, readyOf, reads_none (f := coinForm w) rfl, coinForm_wires, List.map_cons, List.map_nil, hn.2.2, most_cons, most_nil]
    rw [word_val (n := after) (by omega), word_val (by simp; omega)]; simp
  have r2 : (sends c .Open (coinForm w) U (word after)).ring = .K := by simp only [sends, bare, e3, hn.1]
  have r3 : (sends c .Open (coinForm w) U (word after)).count = 1#usize := by simp only [sends, bare, e3, hn.2.1]
  have r4 : (sends c .Open (coinForm w) U (word after)).slot = (node c.plan w.val).slot := by simp only [sends, bare, e3]
  have k2 := keep_told (m := m - 2) (h.need (Sendable c .Open (coinForm w) U (word after))) (by omega)
    (sends c .Open (coinForm w) U (word after)) (by simp [r2, ok_k]) (by simp [r3]; omega)
    ⟨by omega, rfl, vec_nil, vec_nil, rfl⟩ rfl (by omega)
  refine ((keep_need h _).trans k2).trans (keep_line k2.sound hm _ _ _ (by rw [r3]; simp [coinForm]; omega)
    ⟨by simp [r2, ok_k], rfl, by simp [coinForm_wires], by simpa [coinForm_wires] using hw, ?_⟩ (by simp [coinForm]) r2)
  intro s hs
  rw [← Option.some.inj hs, r4]
  exact (h.wire hw).2.2.2.1
theorem coin_wire (h : Sound c n) : let a := source .All .K 1#usize c
    a.1.val < a.2.plan.nodes.val.length ∧ node a.2.plan a.1.val = drawnNode c .Source .All .K 1#usize false := by
  have l1 := h.lengths.1
  have := h.small
  have e : (source .All .K 1#usize c).1.val = c.plan.nodes.val.length := word_val (n := c.plan.nodes.val.length) (by omega)
  have e' : (source .All .K 1#usize c).2.plan.nodes.val = c.plan.nodes.val ++ [drawnNode c .Source .All .K 1#usize false] := by
    exact snoc_val _ (show c.plan.nodes.val.length + 1 < _ by omega)
  exact ⟨by simp [e, e'], by simp [node, e, e']⟩
theorem keep_source (h : Sound c n) (hn : n + 6 < 2 ^ 32 - 2 ^ 20) : Keep c (source .All .K 1#usize c).2 (n + 6) :=
  (keep_need h _).trans (keep_drawn (h.need _) hn _ _ ok_k (by simp [room]))
theorem keep_coin (h : Sound c n) (hm : m < 2 ^ 32 - 2 ^ 20) {after : ℕ} (h1 : n + 16 ≤ m) (h2 : after + 3 ≤ m) : Keep c (coin after c).2 m := by
  obtain ⟨e1, e2⟩ := coin_wire h
  have k1 := keep_source h (by omega)
  exact k1.trans (keep_opened k1.sound hm _ e1 (by simp [e2, drawnNodeAs]) (by omega) h2)

/-! ## The three loops -/
def nuStep (j : ℕ) : Makes (ℕ × Wire × Wire) := fun c =>
  let v := source (.Known (word j) 0#u32) .Residue 9#usize c
  let b := input (word j) .Bit 207#usize 1#usize v.2
  ((j, v.1, b.1), b.2)
def sumStep (after : ℕ) (x : ℕ × Wire × Wire) : Makes (ℕ × Sums) := fun c =>
  let note := told (bare (word (after + 2)) (.Note (word x.1)) .Residue 9#usize (one (word x.1))) c
  let k := input (word x.1) .Bit 387#usize (word (after + 2)) note.2
  ((x.1, ⟨0#usize, x.2.1, x.2.2, note.1.1, k.1⟩), k.2)
theorem link_eq (c : Program) : (link c).2 =
    (let after := afterOf c.plan
     let a := (ownersOf c.plan).mapM nuStep c
     let b := coin after a.2
     let d := a.1.mapM (sumStep after) b.2
     let e := coin (after + 2) d.2
     let g := d.1.mapM (fun x => dealer after x.1 x.2) e.2
     { g.2 with plan.link := some ⟨word after, .make 2#usize [b.1, e.1], vec g.1⟩ }) := rfl

theorem keep_input (h : Sound c n) (hm : m < 2 ^ 32 - 2 ^ 20) (j : Usize) {count round : Usize}
    (h1 : n + count.val + room .Bit count.val + 4 ≤ m) (h2 : 0 < round.val ∧ round.val ≤ m) :
    Keep c (input j .Bit count round c).2 m ∧ Counts (input j .Bit count round c).2 (input j .Bit count round c).1 count.val :=
  have k := keep_listed (h.need (Ring.Bit = .Bit ∨ Ring.Bit = .Residue)) hm j ok_bit h1 h2
  ⟨(keep_need h _).trans k.1, k.2⟩
theorem keep_nuSource (h : Sound c n) (hn : n + 19 < 2 ^ 32 - 2 ^ 20) (j : ℕ) :
    Keep c (source (.Known (word j) 0#u32) .Residue 9#usize c).2 (n + 19) :=
  (keep_need h _).trans (keep_drawn (h.need _) hn _ _ ok_res (by simp [room]))
theorem nu_keep (h : Sound c n) (hn : n + 256 < 2 ^ 32 - 2 ^ 20) (j : ℕ) :
    Keep c (nuStep j c).2 (n + 256) ∧ Counts (nuStep j c).2 (nuStep j c).1.2.2 207 := by
  have k1 := keep_nuSource h (by omega) j
  have k2 := keep_input k1.sound hn (word j) (count := 207#usize) (round := 1#usize) (by simp [room]) (by simp)
  exact ⟨k1.trans k2.1, k2.2⟩
theorem keep_note (h : Sound c n) (hm : m < 2 ^ 32 - 2 ^ 20) {after : ℕ} (h1 : n + 11 ≤ m) (h2 : after + 2 ≤ m) (j : ℕ) :
    Keep c (told (bare (word (after + 2)) (.Note (word j)) .Residue 9#usize (one (word j))) c).2 m := by
  have e : (word (after + 2)).val = after + 2 := word_val (by omega)
  exact keep_told h hm _ ok_res (by simp [bare]; omega) ⟨by simp only [bare, e]; omega, rfl, vec_nil, vec_nil, rfl⟩ rfl
    (by simp only [bare, e]; omega)
theorem sum_keep (h : Sound c n) (hn : n + 512 < 2 ^ 32 - 2 ^ 20) {after : ℕ} (ha : after ≤ n) (x : ℕ × Wire × Wire) :
    Keep c (sumStep after x c).2 (n + 512) ∧ Counts (sumStep after x c).2 (sumStep after x c).1.2.quotients 387 := by
  have e : (word (after + 2)).val = after + 2 := word_val (by omega)
  have k1 := keep_note h (m := n + 11) (by omega) le_rfl (after := after) (by omega) x.1
  have k2 := keep_input k1.sound hn (word x.1) (count := 387#usize) (round := word (after + 2)) (by simp [room]) (by omega)
  exact ⟨k1.trans k2.1, k2.2⟩

/-- The numbers of dealer j, the words of its leaves and the depth of its tree. -/
def ownOf (l : List Numbers) (j : ℕ) : List ℕ := (List.range l.length).filter fun i => (l[i]!).owner.val = j
def wordsOf' (l : List Numbers) (j : ℕ) : ℕ := 11 + ((ownOf l j).map fun i => ((l[i]!).count.val + 63) / 64 * (l[i]!).bits.val.length).sum
def depthOf (l : List Numbers) (j : ℕ) : ℕ := Nat.clog 2 (64 * wordsOf' l j)
theorem dealer_eq (after j : ℕ) (s : Sums) (c : Program) : dealer after j s c =
    (let l := c.plan.numbers.val
     let d := depthOf l j
     let r := word (after + 4)
     let c1 := need c (((ownOf l j).map fun i => (l[i]!).count.val).sum ≤ 2 ^ 20)
     let a := listed' (word j) .K (word (d * (d + 1))) r c1
     let left := given .K (word d) r 0#u32 a.2
     let right := given .K (word d) r 0#u32 left.2
     let claims := given .K (word d) r 0#u32 right.2
     let last := given .K c.plan.terms.slots r 0#u32 claims.2
     (⟨word j, vec ((ownOf l j).map word), vec [s], word d, word c.plan.steps.val.length, left.1, right.1, claims.1, last.1⟩,
      addLine .K 1#usize ⟨vec [], some last.1, none⟩ none none none 5
        (addLine .K (word d) ⟨vec [(left.1, right.1)], none, none⟩ (some claims.1) none (some 0#usize) 4 last.2))) := rfl
theorem range_map {α β : Type} [Inhabited α] (l : List α) (f : α → β) : (List.range l.length).map (fun i => f l[i]!) = l.map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp at h2
  simp [h2]
/-- Bounds on the numbers, which the link does not change. -/
def Few (l : List Numbers) : Prop := (l.map fun x => 16 * x.bits.val.length + 1).sum ≤ 2 ^ 31 ∧ ∀ x ∈ l, x.count.val ≤ 2 ^ 31
theorem Few.length {l} (h : Few l) : l.length ≤ 2 ^ 31 := by
  refine le_trans ?_ h.1
  have := List.sum_le_sum (l := l) (f := fun _ => 1) (g := fun x => 16 * x.bits.val.length + 1) fun _ _ => Nat.le_add_left ..
  rwa [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
theorem Few.part {l} (h : Few l) (f : Numbers → ℕ) (k : ℕ) (hf : ∀ x ∈ l, f x ≤ k * (16 * x.bits.val.length + 1)) {t : List ℕ}
    (ht : t.Sublist (List.range l.length)) : (t.map fun i => f l[i]!).sum ≤ k * 2 ^ 31 := by
  refine ((ht.map _).sum_le_sum (by simp)).trans ?_
  rw [range_map l f]
  refine (List.sum_le_sum hf).trans ?_
  rw [List.sum_map_mul_left]
  exact Nat.mul_le_mul_left _ h.1
theorem Few.leaves {l} (h : Few l) {t : List ℕ} (ht : t.Sublist (List.range l.length)) :
    (t.map fun i => ((l[i]!).count.val + 63) / 64 * (l[i]!).bits.val.length).sum ≤ 2 ^ 22 * 2 ^ 31 :=
  h.part (fun x => (x.count.val + 63) / 64 * x.bits.val.length) _ (fun x hx => by
    have := h.2 x hx
    calc _ ≤ 2 ^ 26 * x.bits.val.length := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by omega) ht
theorem Few.counts {l} (h : Few l) {t : List ℕ} (ht : t.Sublist (List.range l.length)) :
    (t.map fun i => (l[i]!).count.val).sum ≤ 2 ^ 31 * 2 ^ 31 :=
  h.part (fun x => x.count.val) _ (fun x hx => by have := h.2 x hx; omega) ht
theorem Few.words {l} (h : Few l) (j : ℕ) : 64 * wordsOf' l j ≤ 2 ^ 60 := by
  have := h.leaves (t := ownOf l j) List.filter_sublist
  unfold wordsOf'; omega
theorem Few.depth {l} (h : Few l) (j : ℕ) : depthOf l j ≤ 60 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (h.words j)

/-- The rows of one dealer. -/
theorem rows_keep (h : Sound c n) (hn : n + 544 < 2 ^ 32 - 2 ^ 20) {d r slots : Usize} (hd : d.val ≤ 60) (hr : r.val ≤ n) (hs : slots.val ≤ 16)
    (h0 : 60 ≤ n) {left right claims last : Wire × Program} (e1 : left = given .K d r 0#u32 c) (e2 : right = given .K d r 0#u32 left.2)
    (e3 : claims = given .K d r 0#u32 right.2) (e4 : last = given .K slots r 0#u32 claims.2) :
    Sound left.2 (n + 1) ∧ Sound right.2 (n + 2) ∧ Sound claims.2 (n + 3) ∧ Sound last.2 (n + 4) ∧
      Keep c (addLine .K 1#usize ⟨vec [], some last.1, none⟩ none none none 5
        (addLine .K d ⟨vec [(left.1, right.1)], none, none⟩ (some claims.1) none (some 0#usize) 4 last.2)) (n + 544) := by
  obtain ⟨k2, w2⟩ := keep_given (m := n + 1) h (by omega) (count := d) (ready := r) le_rfl (by omega) (by omega)
  rw [← e1] at k2 w2
  obtain ⟨k3, w3⟩ := keep_given (m := n + 2) k2.sound (by omega) (count := d) (ready := r) le_rfl (by omega) (by omega)
  rw [← e2] at k3 w3
  obtain ⟨k4, w4⟩ := keep_given (m := n + 3) k3.sound (by omega) (count := d) (ready := r) le_rfl (by omega) (by omega)
  rw [← e3] at k4 w4
  obtain ⟨k5, w5⟩ := keep_given (m := n + 4) k4.sound (by omega) (count := slots) (ready := r) le_rfl (by omega) (by omega)
  rw [← e4] at k5 w5
  clear e1 e2 e3 e4
  have v1 : (vec [(left.1, right.1)]).val = [(left.1, right.1)] := vec_val (by simp)
  have k6 := keep_line (m := n + 200) k5.sound (by omega) (ring := .K) (count := d) (f := ⟨vec [(left.1, right.1)], none, none⟩)
    (some claims.1) none (slot := some 0#usize) 4 (by simp only [v1, List.length_singleton]; omega)
    ⟨ok_k, rfl, by simp [formWires, v1], by
      simp only [formWires, v1]
      intro w hw
      simp at hw
      rcases hw with rfl | rfl
      · exact (((k3.trans k4).trans k5).ext.node w2).1
      · exact ((k4.trans k5).ext.node w3).1, by
      intro s hs
      rw [← Option.some.inj hs]
      exact lt_of_le_of_lt (by simp) k5.sound.slot⟩ (by simp [v1])
  have k7 := keep_line (m := n + 544) k6.sound hn (ring := .K) (count := 1#usize) (f := ⟨vec [], some last.1, none⟩) none none
    (slot := none) 5 (by simp) ⟨ok_k, rfl, by simp [formWires], by simpa [formWires] using w5, by simp⟩ (by simp)
  exact ⟨k2.sound, k3.sound, k4.sound, k5.sound, ((((k2.trans k3).trans k4).trans k5).trans k6).trans k7⟩
theorem Sound.slots_le (h : Sound c n) : c.plan.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := h.terms; omega
theorem list_keep (h : Sound c n) (hn : n + 18400 < 2 ^ 32 - 2 ^ 20) {d after : ℕ} (hd : d ≤ 60) (ha : after ≤ n) (j : Usize) (p : Prop) :
    Keep c (listed' j .K (word (d * (d + 1))) (word (after + 4)) (need c p)).2 (n + 18400) := by
  have hdd : d * (d + 1) ≤ 60 * 61 := Nat.mul_le_mul hd (by omega)
  have e2 : (word (d * (d + 1))).val = d * (d + 1) := word_val (by omega)
  have e3 : (word (after + 4)).val = after + 4 := word_val (by omega)
  exact (keep_need h _).trans (keep_listed (h.need _) hn _ ok_k (by simp only [room, e2]; omega) (by omega)).1
theorem dealer_keep (h : Sound c n) (hn : n + 18944 < 2 ^ 32 - 2 ^ 20) (few : Few c.plan.numbers.val) {after : ℕ} (ha : after ≤ n) (j : ℕ)
    (s : Sums) : Keep c (dealer after j s c).2 (n + 18944) := by
  have hd := few.depth j
  have k1 := list_keep h (by omega) hd ha (word j) (((ownOf c.plan.numbers.val j).map fun i => (c.plan.numbers.val[i]!).count.val).sum ≤ 2 ^ 20)
  have k2 := (rows_keep k1.sound (by omega) (d := word (depthOf c.plan.numbers.val j)) (r := word (after + 4)) (slots := c.plan.terms.slots)
    (by rw [word_val (by omega)]; exact hd) (by rw [word_val (by omega)]; omega) (Sound.slots_le h) (by omega) rfl rfl rfl rfl).2.2.2.2
  rw [dealer_eq]
  exact k1.trans k2

/-! ## The loops -/
theorem owners_lt {P : Plan} {j : ℕ} (h : j ∈ ownersOf P) : j < 32 := List.mem_range.1 (List.mem_filter.1 h).1
theorem owners_le (P : Plan) : (ownersOf P).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
theorem owners_nodup (P : Plan) : (ownersOf P).Nodup := List.nodup_range.filter _
theorem after_le (h : Sound c n) : afterOf c.plan ≤ n + 1 := by
  refine max_le (max_le (by omega) (h.factors.1.trans (by omega))) (most_le fun x hx => ?_)
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  refine (h.wire ?_).2.2.1.trans (by omega)
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨t, ht, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨v, e, hv⟩ := h.ties t ht
    rw [e, List.mem_singleton] at hw
    rwa [hw]
  · obtain ⟨y, hy, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hw
    exact e ▸ (h.numbers y hy).2.2 b hb
theorem Sound.few (h : Sound c n) (hn : n ≤ 2 ^ 31) : Few c.plan.numbers.val :=
  ⟨h.sums.2.2.2.trans hn, fun x hx => (h.numbers x hx).2.1.trans hn⟩

def NuI (c : Program) (n : ℕ) (l : List ℕ) (i : ℕ) (a : List (ℕ × Wire × Wire)) (c' : Program) : Prop :=
  Keep c c' (n + 256 * i) ∧ a.map (·.1) = l.take i ∧ ∀ x ∈ a, Counts c' x.2.2 207
theorem nu_step {l : List ℕ} (hn : n ≤ 2 ^ 31) (hl : l.length ≤ 32) (i : ℕ) (hi : i < l.length) (a) (c') (_ : a.length = i) (h : NuI c n l i a c') :
    NuI c n l (i + 1) (a ++ [(nuStep l[i] c').1]) (nuStep l[i] c').2 := by
  obtain ⟨k, w⟩ := nu_keep h.1.sound (by omega) l[i]
  refine ⟨(h.1.trans k).mono (by omega) (by omega), by rw [List.map_append, h.2.1, List.take_succ_eq_append_getElem hi]; rfl, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact (h.2.2 x hx).mono k.ext
  · rwa [List.mem_singleton.1 hx]
def SumI (c : Program) (n : ℕ) (l : List (ℕ × Wire × Wire)) (i : ℕ) (a : List (ℕ × Sums)) (c' : Program) : Prop :=
  Keep c c' (n + 512 * i) ∧ a.map (·.1) = (l.map (·.1)).take i ∧ ∀ x ∈ a, Counts c' x.2.nu_bits 207 ∧ Counts c' x.2.quotients 387
theorem sum_step {l : List (ℕ × Wire × Wire)} {after : ℕ} (hn : n ≤ 2 ^ 31 + 2 ^ 14) (hl : l.length ≤ 32) (ha : after ≤ n)
    (hw : ∀ x ∈ l, Counts c x.2.2 207) (i : ℕ) (hi : i < l.length) (a) (c') (_ : a.length = i) (h : SumI c n l i a c') :
    SumI c n l (i + 1) (a ++ [(sumStep after l[i] c').1]) (sumStep after l[i] c').2 := by
  obtain ⟨k, w⟩ := sum_keep h.1.sound (by omega) (after := after) (by omega) l[i]
  refine ⟨(h.1.trans k).mono (by omega) (by omega), by rw [List.map_append, h.2.1, List.take_succ_eq_append_getElem (by simpa using hi)]; simp [sumStep], fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · exact ⟨(h.2.2 x hx).1.mono k.ext, (h.2.2 x hx).2.mono k.ext⟩
  · rw [List.mem_singleton.1 hx]
    exact ⟨(hw _ (List.getElem_mem hi)).mono (h.1.trans k).ext, w⟩
def DealI (c : Program) (n : ℕ) (i : ℕ) (_ : List Dealer) (c' : Program) : Prop := Keep c c' (n + 18944 * i)
theorem deal_step {l : List (ℕ × Sums)} {after : ℕ} (hn : n ≤ 2 ^ 31 + 2 ^ 15) (hl : l.length ≤ 32) (ha : after ≤ n)
    (few : Few c.plan.numbers.val) (i : ℕ) (hi : i < l.length) (a) (c') (_ : a.length = i) (h : DealI c n i a c') :
    DealI c n (i + 1) (a ++ [(dealer after l[i].1 l[i].2 c').1]) (dealer after l[i].1 l[i].2 c').2 :=
  (Keep.trans h (dealer_keep (Keep.sound h) (by omega) (by rw [Keep.numbers h]; exact few) (by omega) _ _)).mono (by omega) (by omega)

/-- The five stages in turn. -/
theorem stages (h : Sound c n) (hn : n ≤ 2 ^ 31) {a b d e} (ea : a = (ownersOf c.plan).mapM nuStep c) (eb : b = coin (afterOf c.plan) a.2)
    (ed : d = a.1.mapM (sumStep (afterOf c.plan)) b.2) (ee : e = coin (afterOf c.plan + 2) d.2) :
    (Keep c a.2 (n + 8192) ∧ a.1.map (·.1) = ownersOf c.plan) ∧ (Keep c b.2 (n + 8208) ∧ ∀ x ∈ a.1, Counts b.2 x.2.2 207) ∧
      (Keep c d.2 (n + 24592) ∧ d.1.map (·.1) = ownersOf c.plan) ∧
      (Keep c e.2 (n + 24608) ∧ ∀ x ∈ d.1, Counts e.2 x.2.nu_bits 207 ∧ Counts e.2 x.2.quotients 387) ∧
      Keep c (d.1.mapM (fun x => dealer (afterOf c.plan) x.1 x.2) e.2).2 (n + 2 ^ 20) := by
  have ha := after_le h
  have ho := owners_le c.plan
  obtain ⟨⟨k1, m1, w1⟩, l1⟩ := mapM_inv nuStep _ (NuI c n (ownersOf c.plan)) c ⟨.refl h, rfl, by simp⟩ (nu_step hn ho)
  rw [← ea] at k1 m1 w1 l1
  rw [List.take_length] at m1
  have k1 := k1.mono (m := n + 8192) (by omega) (by omega)
  have k2 := keep_coin k1.sound (m := n + 8208) (by omega) (after := afterOf c.plan) le_rfl (by omega)
  rw [← eb] at k2
  have w2 : ∀ x ∈ a.1, Counts b.2 x.2.2 207 := fun x hx => (w1 x hx).mono k2.ext
  obtain ⟨⟨k3, m3, w3⟩, l3⟩ := mapM_inv (sumStep (afterOf c.plan)) _ (SumI b.2 (n + 8208) a.1) b.2 ⟨.refl k2.sound, rfl, by simp⟩
    (sum_step (by omega) (by omega) (by omega) w2)
  rw [← ed] at k3 m3 w3 l3
  rw [List.take_of_length_le (by simp), m1] at m3
  have k3 := k3.mono (m := n + 24592) (by omega) (by omega)
  have k4 := keep_coin k3.sound (m := n + 24608) (by omega) (after := afterOf c.plan + 2) le_rfl (by omega)
  rw [← ee] at k4
  have j4 := ((k1.trans k2).trans k3).trans k4
  obtain ⟨k5, -⟩ := mapM_inv (fun x : ℕ × Sums => dealer (afterOf c.plan) x.1 x.2) d.1 (DealI e.2 (n + 24608)) e.2 (Keep.refl k4.sound)
    (deal_step (by omega) (by omega) (by omega) (by rw [j4.numbers]; exact Sound.few h hn))
  exact ⟨⟨k1, m1⟩, ⟨k1.trans k2, w2⟩, ⟨(k1.trans k2).trans k3, m3⟩, ⟨j4, fun x hx => ⟨(w3 x hx).1.mono k4.ext, (w3 x hx).2.mono k4.ext⟩⟩,
    j4.trans (Keep.mono k5 (by omega) (by omega))⟩

end Refine.SeedEngine.Batch.Build.Code
