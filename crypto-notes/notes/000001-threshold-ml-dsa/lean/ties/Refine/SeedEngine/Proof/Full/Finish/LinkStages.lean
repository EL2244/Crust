import Refine.SeedEngine.Proof.Full.Finish.LinkTies
/-! # The stages of the link, and what each keeps -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val vec_nil most_le most_cons most_nil afterOf ownersOf)
open Build.Code (Counts Few ownOf mapM_snoc)
variable {m : ℕ}

theorem served_k : Served .K := .inl (.inr (.inr (.inl rfl)))
theorem served_bit : Served .Bit := .inl (.inl rfl)
theorem lone_wires (w : Wire) : formWires (lone (some w)) = [w.val] := by simp [formWires, lone]
variable [M : Mode]
theorem keep_opened (h : Firm c n) (hm : m < 2 ^ 32 - 2 ^ 22) {w : Wire} (U : U32) {after : ℕ} (hw : w.val < c.plan.nodes.val.length)
    (hn : (node c.plan w.val).ring = .K ∧ (node c.plan w.val).count = 1#usize ∧ (node c.plan w.val).ready = 0#usize)
    (h1 : n + 5 ≤ m) (h2 : after + 3 ≤ m) : Keep c (opened (lone (some w)) U (word after) 8 c).2 m := by
  have e3 : head c (lone (some w)) = node c.plan w.val := by simp [head, lone_wires]
  unfold opened
  generalize hs : sends c .Open (lone (some w)) U (word after) = s
  have r1 : s.round.val = after + 1 := by
    simp only [← hs, sends, sent, bare, readyOf, lone_wires, List.map_cons, List.map_nil, hn.2.2, most_cons, most_nil]
    rw [word_val (n := after) (by omega), word_val (by simp; omega)]; simp
  have r2 : s.ring = .K := by simp only [← hs, sends, sent, bare, e3, hn.1]
  have r3 : s.count = 1#usize := by simp only [← hs, sends, sent, bare, e3, hn.2.1]
  have r4 : s.slot = (node c.plan w.val).slot := by simp only [← hs, sends, sent, bare, e3]
  have r5 : s.mask = none := by simp only [← hs, sends, sent, bare]
  have r7 : s.packed = none := by simp [← hs, sends, sent, bare, e3, hn.1, Whole]
  have r6 : s.slot.val < 32 := r4 ▸ (h.wire hw).2.2.2.1
  dsimp only
  generalize (Shaped c (lone (some w)) ∧ Panel c U ((lone (some w)).products.val ≠ []) ∧ Lies c s) = p
  have k2 := keep_told (m := m - 2) (h.need p) (by omega) s (by simp [r3]; omega) ⟨by omega, r6, r5⟩ (by omega) ⟨r2 ▸ served_k.wire, r7⟩
  have y := (h.need p).publics_told s
  refine ((keep_need h _).trans k2).trans (keep_line k2.firm hm _ (by rw [r3]; simp [lone]; omega)
    ⟨r2 ▸ served_k.wire, rfl, by simp [lone_wires], by simpa [lone_wires] using hw, nofun, ?_, ?_⟩ (by simp [lone]))
  · rintro _ ⟨⟩; omega
  · rintro _ ⟨⟩; exact r6
theorem coin_wire (h : Firm c n) : (source .All .K 1#usize c).1.val < (source .All .K 1#usize c).2.plan.nodes.val.length ∧
    let x := node (source .All .K 1#usize c).2.plan (source .All .K 1#usize c).1.val
    x.ring = .K ∧ x.count = 1#usize ∧ x.ready = 0#usize := by
  have l1 := h.lens.1
  have e : (source .All .K 1#usize c).1.val = c.plan.nodes.val.length := word_val (n := c.plan.nodes.val.length) (by omega)
  obtain ⟨r, a, e'⟩ := drawn_nodes (c := c) (by omega) .Source .All .K 1#usize false
  unfold node
  rw [e]
  unfold source
  rw [e']
  simp
theorem keep_source (h : Firm c n) (hn : n + 6 < 2 ^ 32 - 2 ^ 22) : Keep c (source .All .K 1#usize c).2 (n + 6) :=
  keep_drawn h hn _ _ served_k.wire (by simp [room, Build.room])
theorem keep_coin (h : Firm c n) (hm : m < 2 ^ 32 - 2 ^ 22) {after : ℕ} (h1 : n + 16 ≤ m) (h2 : after + 3 ≤ m) : Keep c (coin after c).2 m := by
  obtain ⟨e1, e2⟩ := coin_wire h
  have k1 := keep_source h (by omega)
  exact k1.trans (keep_opened k1.firm hm _ e1 e2 (by omega) h2)
theorem keep_input (h : Firm c n) (hm : m < 2 ^ 32 - 2 ^ 22) (j : Usize) {count round : Usize}
    (h1 : n + count.val + room .Bit count.val + 4 ≤ m) (h2 : 0 < round.val ∧ round.val ≤ m) :
    Keep c (input j .Bit count round c).2 m ∧ Counts (input j .Bit count round c).2 (input j .Bit count round c).1 count.val :=
  have k := keep_masked (h.need (Ring.Bit = .Bit ∨ Ring.Bit = .Residue)) hm round (.Input j) count (one j) (.Known j 0#u32) (one j) served_bit.wire h1 h2
  ⟨(keep_need h _).trans k.1, k.2⟩

/-! ## The sums -/
omit M in
theorem word_if (p : Prop) [Decidable p] {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : (word (if p then a else b)).val = if p then a else b :=
  word_val (by split <;> assumption)
omit M in
theorem served_if (k : ℕ) : Served (if k = 0 then .Residue else .Short) := by split <;> simp [Served, PlainRing]
theorem keep_nuSource (h : Firm c n) (hn : n + 41 < 2 ^ 32 - 2 ^ 22) (j k : ℕ) :
    Keep c (source (.Known (word j) 0#u32) (if k = 0 then .Residue else .Short) (word (if k = 0 then 9 else 20)) c).2 (n + 41) :=
  keep_drawn h hn _ _ (served_if k).wire (by rw [word_if _ (by omega) (by omega)]; split <;> simp [room, Build.room])
theorem nu_keep (h : Firm c n) (hn : n + 256 < 2 ^ 32 - 2 ^ 22) (j k : ℕ) :
    Keep c (firstSums j k c).2 (n + 256) ∧ Counts (firstSums j k c).2 (firstSums j k c).1.2.2.2 (if k = 0 then 207 else 200) := by
  have k1 := keep_nuSource h (by omega) j k
  have e := word_if (k = 0) (a := 207) (b := 200) (by omega) (by omega)
  have k2 := keep_input k1.firm hn (word j) (count := word (if k = 0 then 207 else 200)) (round := 1#usize)
    (by rw [e]; split <;> simp [room, Build.room]) (by simp)
  rw [e] at k2
  exact ⟨k1.trans k2.1, k2.2⟩
theorem nu_all (h : Firm c n) (hn : n ≤ 2 ^ 31) (l : List (ℕ × ℕ)) (hl : l.length ≤ 64) :
    let a := l.mapM (m := Makes) (fun x => firstSums x.1 x.2) c
    Keep c a.2 (n + 256 * l.length) ∧ a.1.map (fun x => (x.1, x.2.1)) = l ∧ ∀ x ∈ a.1, Counts a.2 x.2.2.2 (if x.2.1 = 0 then 207 else 200) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨.refl h, rfl, nofun⟩
  | append_singleton l y ih =>
    rw [List.length_append, List.length_singleton] at hl ⊢
    obtain ⟨k1, e1, w1⟩ := ih (by omega)
    obtain ⟨k, w⟩ := nu_keep k1.firm (by omega) y.1 y.2
    rw [mapM_snoc]
    refine ⟨(k1.trans k).mono (by omega) (by omega), by rw [List.map_append, e1]; rfl, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact k.counts (w1 x hx)
    · rw [List.mem_singleton.1 hx]; exact w
theorem keep_note (h : Firm c n) (hm : m < 2 ^ 32 - 2 ^ 22) {after : ℕ} (h1 : n + 22 ≤ m) (h2 : after + 2 ≤ m) (j k : ℕ) :
    Keep c (told (bare (word (after + 2)) (.Note (word j)) (if k = 0 then .Residue else .Short) (word (if k = 0 then 9 else 20))
      (one (word j))) c).2 m := by
  have e : (word (after + 2)).val = after + 2 := word_val (by omega)
  exact keep_told h hm _ (by simp only [bare]; rw [word_if _ (by omega) (by omega)]; split <;> omega)
    ⟨by simp only [bare, e]; omega, by simp [bare], rfl⟩ (by simp only [bare, e]; omega) ⟨(served_if k).wire, rfl⟩
theorem sum_keep (h : Firm c n) (hn : n + 768 < 2 ^ 32 - 2 ^ 22) {after : ℕ} (ha : after ≤ n) (x : ℕ × ℕ × Wire × Wire) :
    Keep c (secondSums after x c).2 (n + 768) ∧
      Counts (secondSums after x c).2 (secondSums after x c).1.2.quotients (if x.2.1 = 0 then 387 else 620) := by
  have e : (word (after + 2)).val = after + 2 := word_val (by omega)
  have k1 := keep_note h (m := n + 22) (by omega) le_rfl (after := after) (by omega) x.1 x.2.1
  have e' := word_if (x.2.1 = 0) (a := 387) (b := 620) (by omega) (by omega)
  have k2 := keep_input k1.firm hn (word x.1) (count := word (if x.2.1 = 0 then 387 else 620)) (round := word (after + 2))
    (by rw [e']; split <;> simp [room, Build.room]) (by omega)
  rw [e'] at k2
  exact ⟨k1.trans k2.1, k2.2⟩
/-- The counts of the bits of some sums. -/
def Sized' (c : Program) (s : Sums) : Prop :=
  Counts c s.nu_bits (if s.modulus.val = 0 then 207 else 200) ∧ Counts c s.quotients (if s.modulus.val = 0 then 387 else 620)
theorem sum_all' (h : Firm c n) (hn : n ≤ 2 ^ 31 + 2 ^ 15) {after : ℕ} (ha : after ≤ n) (l : List (ℕ × ℕ × Wire × Wire)) (hl : l.length ≤ 64)
    (hw : ∀ x ∈ l, x.2.1 < 2 ∧ Counts c x.2.2.2 (if x.2.1 = 0 then 207 else 200)) :
    let d := l.mapM (m := Makes) (secondSums after) c
    Keep c d.2 (n + 768 * l.length) ∧ d.1.map (·.1) = l.map (·.1) ∧ ∀ x ∈ d.1, Sized' d.2 x.2 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨.refl h, rfl, nofun⟩
  | append_singleton l y ih =>
    rw [List.length_append, List.length_singleton] at hl ⊢
    obtain ⟨k1, e1, w1⟩ := ih (by omega) fun x hx => hw x (List.mem_append_left _ hx)
    obtain ⟨k, w⟩ := sum_keep k1.firm (by omega) (after := after) (by omega) y
    obtain ⟨y1, y2⟩ := hw y (by simp)
    rw [mapM_snoc]
    refine ⟨(k1.trans k).mono (by omega) (by omega), by rw [List.map_append, e1, List.map_append]; rfl, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨k.counts (w1 x hx).1, k.counts (w1 x hx).2⟩
    · rw [List.mem_singleton.1 hx]
      have v : (secondSums after y (l.mapM (m := Makes) (secondSums after) c).2).1.2.modulus.val = y.2.1 := word_val (n := y.2.1) (by omega)
      unfold Sized'
      rw [v]
      exact ⟨(k1.trans k).counts y2, w⟩

/-! ## The dealers -/
omit M
def sumsOf (all : List (ℕ × Sums)) (j : ℕ) : List Sums := (all.filter (·.1 = j)).map (·.2)
def baseOf (l : List Sums) : ℕ := (l.map fun s => if s.modulus.val = 0 then 11 else 14).sum
def leavesOf (l : List Numbers) (j : ℕ) : ℕ := ((ownOf l j).map fun i => upto (l[i]!).count.val 64 * (l[i]!).bits.val.length).sum
def depthAt (l : List Numbers) (all : List (ℕ × Sums)) (j : ℕ) : ℕ := Nat.clog 2 (64 * (baseOf (sumsOf all j) + leavesOf l j))
theorem dealer_eq (after : ℕ) (all : List (ℕ × Sums)) (j : ℕ) (c : Program) : dealer after all j c =
    (let l := c.plan.numbers.val
     let d := depthAt l all j
     let r := word (after + 4)
     let c1 := need c (((ownOf l j).map fun i => (l[i]!).count.val).sum ≤ 2 ^ 20)
     let a := entered (word j) .K (word (d * (d + 1))) r c1
     let left := given .K (word d) r 0#u32 a.2
     let right := given .K (word d) r 0#u32 left.2
     let claims := given .K (word d) r 0#u32 right.2
     let last := given .K c.plan.terms.slots r 0#u32 claims.2
     (⟨word j, vec ((ownOf l j).map word), vec (sumsOf all j), word d, word c.plan.steps.val.length, left.1, right.1, claims.1, last.1⟩,
      addLine .K 1#usize (lone (some last.1)) none none none 5
        (addLine .K (word d) ⟨vec [(left.1, right.1)], none, none⟩ (some claims.1) none (some 0#usize) 4 last.2))) := rfl
theorem baseOf_le (l : List Sums) : baseOf l ≤ 14 * l.length := by
  induction l with
  | nil => simp [baseOf]
  | cons s l ih => simp only [baseOf, List.map_cons, List.sum_cons, List.length_cons] at *; split <;> omega
theorem up64 (a : ℕ) : (a + 63) / 64 = upto a 64 := by unfold upto; omega
theorem words_le {l} (h : Few l) {all : List (ℕ × Sums)} (ha : all.length ≤ 64) (j : ℕ) : 64 * (baseOf (sumsOf all j) + leavesOf l j) ≤ 2 ^ 60 := by
  have := h.leaves (t := ownOf l j) List.filter_sublist
  have b := baseOf_le (sumsOf all j)
  have : (sumsOf all j).length ≤ all.length := by rw [sumsOf, List.length_map]; exact List.length_filter_le ..
  simp only [up64] at *
  unfold leavesOf; omega
theorem depth_le {l} (h : Few l) {all : List (ℕ × Sums)} (ha : all.length ≤ 64) (j : ℕ) : depthAt l all j ≤ 60 :=
  (Nat.clog_le_iff_le_pow (by norm_num)).2 (words_le h ha j)
variable [M : Mode]
/-- The rows of one dealer. -/
theorem rows_keep (h : Firm c n) (hn : n + 544 < 2 ^ 32 - 2 ^ 22) {d r slots : Usize} (hd : d.val ≤ 60) (hr : r.val ≤ n) (hs : slots.val ≤ 16)
    (h0 : 60 ≤ n) {left right claims last : Wire × Program} (e1 : left = given .K d r 0#u32 c) (e2 : right = given .K d r 0#u32 left.2)
    (e3 : claims = given .K d r 0#u32 right.2) (e4 : last = given .K slots r 0#u32 claims.2) :
    Firm left.2 (n + 1) ∧ Firm right.2 (n + 2) ∧ Firm claims.2 (n + 3) ∧ Firm last.2 (n + 4) ∧
      Keep c (addLine .K 1#usize (lone (some last.1)) none none none 5
        (addLine .K d ⟨vec [(left.1, right.1)], none, none⟩ (some claims.1) none (some 0#usize) 4 last.2)) (n + 544) := by
  obtain ⟨k2, w2⟩ := keep_given (m := n + 1) h (by omega) (count := d) (ready := r) le_rfl (by omega) (by omega)
  rw [← e1] at k2 w2
  obtain ⟨k3, w3⟩ := keep_given (m := n + 2) k2.firm (by omega) (count := d) (ready := r) le_rfl (by omega) (by omega)
  rw [← e2] at k3 w3
  obtain ⟨k4, w4⟩ := keep_given (m := n + 3) k3.firm (by omega) (count := d) (ready := r) le_rfl (by omega) (by omega)
  rw [← e3] at k4 w4
  obtain ⟨k5, w5⟩ := keep_given (m := n + 4) k4.firm (by omega) (count := slots) (ready := r) le_rfl (by omega) (by omega)
  rw [← e4] at k5 w5
  clear e1 e2 e3 e4
  have v1 : (vec [(left.1, right.1)]).val = [(left.1, right.1)] := vec_val (by simp)
  have k6 := keep_line (m := n + 200) k5.firm (by omega) (ring := .K) (count := d) (f := ⟨vec [(left.1, right.1)], none, none⟩)
    (w := some claims.1) (u := none) (slot := some 0#usize) 4 (by simp only [v1, List.length_singleton]; omega)
    ⟨served_k.wire, rfl, by simp [formWires, v1], by
      simp only [formWires, v1]
      intro w hw
      simp at hw
      rcases hw with rfl | rfl
      · exact (((k3.trans k4).trans k5).node w2).1
      · exact ((k4.trans k5).node w3).1, by rintro _ ⟨⟩; exact (k5.node w4).1, nofun, by rintro _ ⟨⟩; simp⟩ (by simp [v1])
  have k7 := keep_line (m := n + 544) k6.firm hn (ring := .K) (count := 1#usize) (f := lone (some last.1)) (w := none) (u := none)
    (slot := none) 5 (by simp [lone]) ⟨served_k.wire, rfl, by simp [lone_wires], by simpa [lone_wires] using w5, nofun, nofun, nofun⟩ (by simp [lone])
  exact ⟨k2.firm, k3.firm, k4.firm, k5.firm, ((((k2.trans k3).trans k4).trans k5).trans k6).trans k7⟩
theorem list_keep (h : Firm c n) (hn : n + 18400 < 2 ^ 32 - 2 ^ 22) {d after : ℕ} (hd : d ≤ 60) (ha : after ≤ n) (j : Usize) (p : Prop) :
    Keep c (entered j .K (word (d * (d + 1))) (word (after + 4)) (need c p)).2 (n + 18400) := by
  have hdd : d * (d + 1) ≤ 60 * 61 := Nat.mul_le_mul hd (by omega)
  have e2 : (word (d * (d + 1))).val = d * (d + 1) := word_val (by omega)
  have e3 : (word (after + 4)).val = after + 4 := word_val (by omega)
  exact (keep_need h _).trans (keep_masked (h.need _) hn _ _ _ _ _ _ served_k.wire (by simp [room, Build.room, e2]; omega) (by omega)).1
theorem dealer_keep (h : Firm c n) (hn : n + 18944 < 2 ^ 32 - 2 ^ 22) (few : Few c.plan.numbers.val) {after : ℕ} (ha : after ≤ n)
    {all : List (ℕ × Sums)} (hl : all.length ≤ 64) (j : ℕ) : Keep c (dealer after all j c).2 (n + 18944) := by
  have hd := depth_le few hl j
  have k1 := list_keep h (by omega) hd ha (word j) (((ownOf c.plan.numbers.val j).map fun i => (c.plan.numbers.val[i]!).count.val).sum ≤ 2 ^ 20)
  have k2 := (rows_keep k1.firm (by omega) (d := word (depthAt c.plan.numbers.val all j)) (r := word (after + 4)) (slots := c.plan.terms.slots)
    (by rw [word_val (by omega)]; exact hd) (by rw [word_val (by omega)]; omega) (slots_le h) (by omega) rfl rfl rfl rfl).2.2.2.2
  rw [dealer_eq]
  exact k1.trans k2
theorem dealer_lines (h : Firm c n) (after : ℕ) (all : List (ℕ × Sums)) (j : ℕ) :
    (dealer after all j c).2.plan.lines.val.length = c.plan.lines.val.length + 2 := by
  have := h.lens.2.2.2.1
  have e (s y k p) : (masked s y k (need c p)).2.plan.lines = c.plan.lines := (masked_same ..).2.2.2.2.2.2.2
  simp only [dealer_eq, Build.addLine_lines, given, Build.addNode_lines, Build.need_plan, entered, e]
  rw [Build.snoc_val _ (by rw [Build.snoc_val _ (by omega)]; simp; omega), Build.snoc_val _ (by omega)]; simp
theorem deal_all (h : Firm c n) (hn : n ≤ 2 ^ 31 + 2 ^ 17) (few : Few c.plan.numbers.val) {after : ℕ} (ha : after ≤ n)
    {all : List (ℕ × Sums)} (hl : all.length ≤ 64) (l : List ℕ) (ho : l.length ≤ 32) :
    Keep c (l.mapM (m := Makes) (dealer after all) c).2 (n + 18944 * l.length) ∧ (l.mapM (m := Makes) (dealer after all) c).1.length = l.length ∧
      2 * l.length ≤ (l.mapM (m := Makes) (dealer after all) c).2.plan.lines.val.length := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨.refl h, rfl, Nat.zero_le _⟩
  | append_singleton l y ih =>
    rw [List.length_append, List.length_singleton] at ho ⊢
    obtain ⟨k1, e1, e2⟩ := ih (by omega)
    rw [mapM_snoc]
    exact ⟨(k1.trans (dealer_keep k1.firm (by omega) (by rw [k1.numbers]; exact few) (by omega) hl y)).mono (by omega) (by omega), by simp [e1],
      by rw [dealer_lines k1.firm]; omega⟩

theorem after_le (h : Firm c n) : afterOf c.plan ≤ n + 1 := by
  refine max_le (max_le (by omega) (h.factors.1.trans (by omega))) (most_le fun x hx => ?_)
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
  refine (h.wire ?_).2.2.1.trans (by omega)
  rcases List.mem_append.1 hw with hw | hw
  · obtain ⟨t, ht, hw⟩ := List.mem_flatMap.1 hw
    exact tie_in h ht hw
  · obtain ⟨y, hy, hw⟩ := List.mem_flatMap.1 hw
    obtain ⟨b, hb, e⟩ := List.mem_map.1 hw
    exact e ▸ (h.numbers y hy).2.2 b hb
theorem few_of (h : Firm c n) (hn : n ≤ 2 ^ 31) : Few c.plan.numbers.val :=
  ⟨h.sums.2.2.2.trans hn, fun x hx => (h.numbers x hx).2.1.trans hn⟩

end Refine.SeedEngine.Batch.Full.Code
