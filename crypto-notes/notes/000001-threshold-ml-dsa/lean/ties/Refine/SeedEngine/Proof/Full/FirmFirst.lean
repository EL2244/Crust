import Refine.SeedEngine.Proof.Full.Runs.Stages
/-! # The calls of sections 2 and 10 keep Firm -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes word_val vec_val snoc_val most most_le le_most vec_nil bare readyOf)
variable [M : Mode] {c : Program} {n m : ℕ}

omit M in
theorem served_bit : Served .Bit := .inl (.inl rfl)
omit M in
theorem served_residue : Served .Residue := .inl (.inr (.inl rfl))
omit M in
theorem served_k : Served .K := .inl (.inr (.inr (.inl rfl)))
omit M in
theorem line_wires (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u slot rule) (l : List Wire) (hl : l.length < 2 ^ 32) (x) :
    lineWires ⟨ring, count, f, w, u, slot, rule, none, vec l, x⟩ = formWires f ++ nats w.toList ++ nats l := by
  simp [lineWires, vec_val hl]
/-- A wire of bits in the present slot. -/
theorem Firm.bitNode (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (hm : n + 1 ≤ m) (p : Prop) {count ready : Usize} (known : U32) {op : Op}
    (h1 : count.val ≤ m) (h2 : ready.val ≤ m) (h3 : (∀ a b, ¬ (op = .Second a b ∨ op = .Drawn a b)) ∧ ∀ a, op ≠ .Low a) :
    Firm (Build.newNode .Bit count ready known op (Build.need c p)).2 m :=
  (h.need p).addNode hs hm ⟨served_bit, h1, h2, by show (Build.slotOf _ .Bit).val < 32; rw [Build.slotOf_bit]; exact h.slot,
    fun a b e => absurd e (h3.1 a b),    fun a e => absurd e (h3.2 a)⟩
theorem Firm.sends_round (h : Firm c n) {f : Form} (hf : ∀ w ∈ formWires f, w < c.plan.nodes.val.length) (kind : Kind) (U : U32)
    {after : Usize} (ha : after.val + 1 < 2 ^ 32) : (sends c kind f U after).round.val = max (readyOf c f) after.val + 1 := by
  have := h.readyOf_le hf
  have := h.small
  exact word_val (by omega)
/-- The lanes of the star of a form. -/
def lanesOf (c : Program) (f : Form) : ℕ := ((starWires f).map fun w => (node c.plan w).count.val).sum
theorem Firm.openedStar (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {f : Form}
    (h0 : ∀ w ∈ starWires f, M.firm = true ∧ w < c.plan.nodes.val.length) (h1 : formWires f ≠ [])
    (hf : ∀ w ∈ formWires f, w < c.plan.nodes.val.length) (U : U32) (after : Usize) (rule : ℕ)
    (hm : n + (f.products.val.length + 2) * ((Build.head c f).count.val + 1) + 1 ≤ m) (hr : max n after.val + 1 ≤ m)
    (hz : n + lanesOf c f ≤ m) : Firm (Full.opened f U after rule c).2 m := by
  have hh := h.head h1 hf
  have r := h.readyOf_le hf
  have e : (sends c .Open f U after).round.val = max (readyOf c f) after.val + 1 := word_val (by omega)
  have e2 : (f.products.val.length + 2) * ((Build.head c f).count.val + 1) =
    ((Build.head c f).count.val + 1) * (f.products.val.length + 1) + ((Build.head c f).count.val + 1) := by ring
  have s := h.sums.2.2.1
  have h0' := h.need (Shaped c f ∧ Build.Panel c U (f.products.val ≠ []) ∧ Lies c (sends c .Open f U after))
  have y := h0'.publics_told (sends c .Open f U after)
  refine (h0'.told hs (s := sends c .Open f U after) (by show n + (Build.head c f).count.val + 2 ≤ m; omega)
    ⟨by omega, hh.2.2.2.1, fun _ _ => by omega, rfl⟩).addStarred ?_ (le_trans (Nat.add_le_add_right h.stars _) hz)
    ⟨hh.1, h0, fun _ => h1, fun w hw => ?_, ?_, ?_⟩
  · show (c.plan.lines.val.map _).sum + (((Build.head c f).count.val + 1) * (f.products.val.length + 1) + 0) ≤ m
    omega
  · rw [line_wires _ _ _ _ _ _ _ [] (by simp)] at hw
    exact hf w (by simpa [nats] using hw)
  · rintro _ ⟨⟩; exact lt_of_eq_of_lt y.2.1 (lt_of_lt_of_eq (Nat.lt_succ_self _) y.1.symm)
  · rintro _ ⟨⟩; exact hh.2.2.2.1
theorem Firm.opened (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {f : Form} (h0 : f.star = none) (h1 : formWires f ≠ [])
    (hf : ∀ w ∈ formWires f, w < c.plan.nodes.val.length) (U : U32) (after : Usize) (rule : ℕ)
    (hm : n + (f.products.val.length + 2) * ((Build.head c f).count.val + 1) + 1 ≤ m) (hr : max n after.val + 1 ≤ m) :
    Firm (Full.opened f U after rule c).2 m :=
  h.openedStar hs (by simp [stars_none h0]) h1 hf U after rule hm hr (by simp only [lanesOf, stars_none h0]; simp; omega)
theorem maskedIn_old (h : Firm c n) (s : Step) (y : Family) (k also : U32) {w : ℕ} (hw : w < c.plan.nodes.val.length) :
    node (maskedIn s y k also c).2.plan w = node c.plan w := by
  have := h.small; have := h.lengths.1; have := Proof.listed_le also.val
  have a := (h.drawnIn_grows .Mask y s.ring s.count also false).1
  show (vec ((drawnIn .Mask y s.ring s.count also false c).2.plan.nodes.val ++ _)).val[w]! = _
  rw [vec_val (by simp [slotsOf_length]; omega), get_left _ (by omega)]
  show (vec (c.plan.nodes.val ++ _)).val[w]! = _
  rw [vec_val (by simp [slotsOf_length]; omega), get_left _ hw]; rfl
theorem Firm.keepIn (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) {f : Form} (hf : Formed c f) (U : U32) (after : Usize) (also : U32)
    (hr : max n after.val + 1 ≤ m) (hm : n + (f.products.val.length + 1) * ((Build.head c f).count.val + 1) + 1 +
      ((listed also.val).length + 1) * (room (Build.head c f).ring (Build.head c f).count.val + 2) ≤ m) (hz : n + lanesOf c f ≤ m) :
    Firm (Full.keepIn f U after also c).2 m := by
  have hw := fun w hw => (hf.wires (w := w) hw).lt
  have hh := h.head hf.2.1 hw
  have r := h.readyOf_le hw
  have e : (sends c .Kept f U after).round.val = max (readyOf c f) after.val + 1 := word_val (by omega)
  have e2 : (f.products.val.length + 1) * ((Build.head c f).count.val + 1) =
    ((Build.head c f).count.val + 1) * (f.products.val.length + 1) := Nat.mul_comm ..
  have e3 : (Build.head c f).count.val + 1 ≤ ((Build.head c f).count.val + 1) * (f.products.val.length + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have s := h.sums.2.2.1
  unfold Full.keepIn
  dsimp only
  generalize (Shaped c f ∧ _) = p
  obtain ⟨a, -, -, -, b⟩ := (h.need p).maskedIn_grows (sends c .Kept f U after) .All 0#u32 also
  have old := fun w => maskedIn_old (h.need p) (sends c .Kept f U after) .All 0#u32 also (w := w)
  have st (g : Form) (hg : ∀ w ∈ starWires g, M.firm = true ∧ w < c.plan.nodes.val.length) :
      ((starWires g).map fun w => (node (Full.maskedIn (sends c .Kept f U after) .All 0#u32 also (Build.need c p)).2.plan w).count.val).sum =
        lanesOf c g := congrArg List.sum (List.map_congr_left fun w hw => by rw [old w (hg w hw).2]; rfl)
  have a' : c.plan.nodes.val.length ≤ (Full.maskedIn (sends c .Kept f U after) .All 0#u32 also (Build.need c p)).2.plan.nodes.val.length :=
    le_of_le_of_eq (Nat.le_add_right ..) a.symm
  refine ((h.need p).maskedIn hs (s := sends c .Kept f U after) .All 0#u32 also hh.1 ?_
    ⟨by omega, hh.2.2.2.1, fun _ _ => by omega⟩).addStarred ?_ ?_
    ⟨hh.1, fun w x => ⟨(hf.stars w x).1, (hf.stars w x).2.trans_le a'⟩, fun _ => hf.2.1, fun w hx => ?_, nofun, ?_⟩
  · show n + _ * (room (Build.head c f).ring (Build.head c f).count.val + 2) + (Build.head c f).count.val + 2 ≤ m
    omega
  · show (c.plan.lines.val.map _).sum + (((Build.head c f).count.val + 1) * (f.products.val.length + 1) + 0) ≤ m
    omega
  · have l : (Full.maskedIn (sends c .Kept f U after) .All 0#u32 also (Build.need c p)).2.plan.lines = c.plan.lines := by
      simp only [Full.maskedIn, Build.addStep, Build.addShown, Full.addNodes, Build.need, Full.drawnIn]
    generalize (Full.maskedIn (sends c .Kept f U after) .All 0#u32 also (Build.need c p)).2 = d at st l ⊢
    have x : (c.plan.lines.val.map (starOf d.plan)).sum = (c.plan.lines.val.map (starOf c.plan)).sum :=
      congrArg List.sum (List.map_congr_left fun L hL => st L.form (h.lines L hL).2.1)
    rw [l, x]
    exact (Nat.add_le_add h.stars (st f hf.stars).le).trans hz
  · rw [line_wires _ _ _ _ _ _ _ [] (by simp), b] at hx
    refine lt_of_lt_of_eq ?_ a.symm
    simp only [nats, Option.toList, List.map_cons, List.map_nil, List.append_nil, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact (hw w hx).trans_le (Nat.le_add_right ..)
    · exact (word_le _).trans_lt (by omega)
  · rintro _ ⟨⟩; exact hh.2.2.2.1
theorem Firm.entered (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (j : Usize) {ring : Ring} (hr : WireRing ring) {count round : Usize}
    (hm : n + room ring count.val + count.val + 4 ≤ m) (ht : round.val ≤ m) : Firm (Full.entered j ring count round c).2 m :=
  h.masked hs (s := bare round (.Input j) ring count (Build.one j)) _ _ hr hm ⟨ht, by simp [bare], nofun⟩
theorem Firm.drawn (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (u : Use) (family : Family) {ring : Ring} (hr : WireRing ring) {count : Usize}
    (sealed : Bool) (hm : n + room ring count.val + 1 ≤ m) (hc : count.val ≤ m) : Firm (Full.drawn u family ring count sealed c).2 m :=
  h.drawnIn hs u family hr 0#u32 sealed (by rw [listed_none]; simp; omega) hc
theorem Firm.withTie (h : Firm c n) (hm : c.plan.ties.val.length + 1 ≤ n) (l : List Wire) (hl : l.length < 2 ^ 32)
    (h1 : (l.map fun w => (Build.wire c w).count.val).sum ≤ n) (h2 : ∀ w ∈ l, w.val < c.plan.nodes.val.length) :
    Firm { c with plan.ties := snoc c.plan.ties (vec l) } n := by
  have e : (snoc c.plan.ties (vec l)).val = c.plan.ties.val ++ [vec l] := snoc_val _ (by have := h.small; omega)
  exact { h with
    lengths := by have := h.lengths; simp only [e, List.length_append, List.length_singleton]; omega
    ties := fun t ht => by
      simp only [tied, sides, e] at ht ⊢
      by_cases o : t < c.plan.ties.val.length
      · rw [get_left _ o]; exact h.ties t o
      · obtain rfl : t = c.plan.ties.val.length := by simp at ht; omega
        rw [Build.getElem!_snoc, vec_val hl]
        refine ⟨by rw [nats, List.map_map]; exact h1, fun w hw => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
        exact h2 x hx
    extra := fun F e' => { h.extra F e' with
      summed := ⟨fun a ha => let y := (h.extra F e').summed.1 a ha; ⟨by simp only [e]; simp; omega, y.2⟩, (h.extra F e').summed.2⟩ } }
theorem Firm.countOf_le (h : Firm c n) {j : Usize} {y : Factors} (hy : (Build.Call.numbers j [] y).Ok c) : (Build.countOf c y).val ≤ n := by
  cases y with
  | Direct i a => exact (word_le _).trans (h.ties _ hy.2).1
  | Given s => exact h.factors.2 _ (mem_get hy.2)
theorem Firm.numbers' (h : Firm c n) (hs : m < 2 ^ 32 - 2 ^ 22) (j : Usize) (bits : List (Wire × U32)) (y : Factors)
    (h1 : ∀ b ∈ bits, b.1.val < c.plan.nodes.val.length) (hy : (Build.Call.numbers j [] y).Ok c) (hm : n + (16 * bits.length + 1) ≤ m) :
    Firm (Full.numbers j bits y c) m := by
  have h' := h.mono (m := m) (by omega) hs
  have e (x) : (snoc c.plan.numbers x).val = c.plan.numbers.val ++ [x] := snoc_val _ (by have := h.numbers_le; omega)
  have v : (vec bits).val = bits := vec_val (by omega)
  unfold Full.numbers
  refine Firm.need (c := { c with plan.numbers := snoc c.plan.numbers _ }) { h' with
    sums := ⟨h'.sums.1, h'.sums.2.1, h'.sums.2.2.1, by
      have := h.sums.2.2.2
      simp only [e, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, v]; omega⟩
    numbers := fun x hx => by
      simp only [e] at hx
      refine (List.mem_append.1 hx).elim (h'.numbers x) fun o => ?_
      rw [List.mem_singleton.1 o]
      refine ⟨(word_le _).trans ?_, (h.countOf_le hy).trans (by omega), by simpa only [v] using h1⟩
      cases y <;> simp only [modulusOf]
      · split <;> omega
      · omega } _
theorem Firm.sourceInAll (h : Firm c n) (count : Usize) (hs : n + 16 * (4 * count.val + 1) < 2 ^ 32 - 2 ^ 22) :
    Firm (Full.sourceInAll count c).2 (n + 16 * (4 * count.val + 1)) := by
  have k := h.slots_le.1
  have := mapM_keeps (fun s => Full.apart .Source .K count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none))
    (fun i d => Firm d (n + i * (4 * count.val + 1)) ∧ d.plan.regions.val.length = c.plan.regions.val.length + i)
    (List.range c.plan.terms.slots.val) c ⟨by simpa using h, rfl⟩ fun i hi d e => by
      rw [List.length_range] at hi
      have b : (i + 1) * (4 * count.val + 1) ≤ 16 * (4 * count.val + 1) := Nat.mul_le_mul_right _ (by omega)
      have b' : (i + 1) * (4 * count.val + 1) = i * (4 * count.val + 1) + (4 * count.val + 1) := by ring
      have r : room .K count.val = 4 * count.val := by simp [room, Build.room]
      simp only [List.getElem_range]
      refine ⟨e.1.apart (by omega) .Source served_k (by omega) (by omega) ((word_le _).trans_lt (by omega)) fun x hx => ?_,
        by rw [(e.1.apart_grows ..).2, e.2]; rfl⟩
      split at hx
      · cases hx; exact (word_le _).trans_lt (by omega)
      · cases hx
  rw [List.length_range] at this
  exact this.1.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ k) _) hs

theorem Firm.first (h : Firm c n) (x : Build.Call) (hx : Fine c (.first x)) (hc : n + (Call.first x).cost c < 2 ^ 31) :
    Firm ((Call.first x).next c) (n + (Call.first x).cost c) := by
  have hl := h.lengths
  have hs : n + (Call.first x).cost c < 2 ^ 32 - 2 ^ 22 := by omega
  cases x <;> simp only [Call.cost, Build.Call.cost, Call.next, Build.Call.next, Fine, Build.Call.Ok] at *
  case turnTo s => exact (h.atSlot (by have := h.slots_le; omega)).mono (by omega) hs
  case output w =>
    have e : (vec (c.plan.nodes.val.set w.val { Build.wire c w with output := true })).val = _ := vec_val (by simp; omega)
    refine (h.withNodes _ (by simp [e]) (by simp [e, hl.1]) (fun y hy => ?_) fun v hv => ?_).mono (by omega) hs
    · rw [e] at hy
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · simpa [e] using h.nodes y hy
      · rw [e, List.length_set]; exact h.wire hx.lt
    · rw [e]
      by_cases o : w.val = v
      · subst o; rw [getElem!_pos _ _ (by simpa using hv), List.getElem_set_self]; exact ⟨rfl, rfl⟩
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne o, ← List.getElem!_eq_getElem?_getD]; exact ⟨rfl, rfl⟩
  case source y r k => exact h.drawn hs _ y hx.1 false (by omega) (by omega)
  case paired k =>
    have r : room .Residue k.val = k.val := by simp [room, Build.room]
    have a := h.apart (m := n + k.val + 1) (by omega) .Source served_residue.wire (count := k) (slot := 0#usize) (copy := none) (by omega) (by omega)
      (by simp) nofun
    unfold Full.paired
    dsimp only
    split
    · exact a.mono (by omega) hs
    · refine a.apart hs .Source served_residue.wire (by omega) (by omega) h.slot ?_
      rintro _ ⟨⟩
      rw [(h.apart_grows ..).2]
      exact (word_le _).trans_lt (Nat.lt_succ_self _)
  case given r k t U => exact (h.need _).addNode hs (by omega) ⟨hx, by show k.val ≤ _; omega, by show t.val ≤ _; omega, h.slotOf_lt _, nofun, nofun⟩
  case ofSet U k t => exact h.bitNode hs (by omega) _ _ (by omega) (by omega) ⟨nofun, nofun⟩
  case givenPublic k t => exact h.addShown hs (by omega) _ _ ⟨by omega, by omega⟩
  case xor a b =>
    have b1 := h.wire hx.1.lt; have b2 := h.wire hx.2.lt
    exact h.bitNode hs (by omega) _ _ (b1.2.1.trans (by omega)) ((word_le _).trans (max_le (b1.2.2.1.trans (by omega)) (b2.2.2.1.trans (by omega))))
      ⟨nofun, nofun⟩
  case not a =>
    have b1 := h.wire hx.lt
    exact h.bitNode hs (by omega) _ _ (b1.2.1.trans (by omega)) (b1.2.2.1.trans (by omega)) ⟨nofun, nofun⟩
  case and a p =>
    have b1 := h.wire hx.1.lt; have b2 := h.shown hx.2
    exact h.bitNode hs (by omega) _ _ (b2.1.trans (by omega)) ((word_le _).trans (max_le (b1.2.2.1.trans (by omega)) (b2.2.trans (by omega))))
      ⟨nofun, nofun⟩
  case flip a p =>
    have b1 := h.wire hx.1.lt; have b2 := h.shown hx.2
    exact h.bitNode hs (by omega) _ _ (b2.1.trans (by omega)) ((word_le _).trans (max_le (b1.2.2.1.trans (by omega)) (b2.2.trans (by omega))))
      ⟨nofun, nofun⟩
  case concat l =>
    refine h.bitNode hs (by omega) _ _ ((word_le _).trans (by omega)) ((word_le _).trans (most_le fun r hr => ?_)) ⟨nofun, nofun⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact (h.wire (hx z hz).1.lt).2.2.1.trans (by omega)
  case input j r k t => exact (h.need _).entered hs j hx (by omega) (by omega)
  case keep f U t =>
    have := Nat.mul_le_mul_right ((Build.head c f).count.val + 1) (show f.products.val.length + 1 ≤ f.products.val.length + 2 by omega)
    exact h.keepIn hs hx.2 U t 0#u32 (by omega) (by rw [listed_none]; simp only [List.length_nil]; omega) (by unfold lanesOf; omega)
  case «open» f U t => exact h.opened hs (hx.2.none hx.1) hx.2.2.1 (fun w hw => (hx.2.wires hw).lt) U t 1 (by omega) (by omega)
  case low w =>
    have b1 := h.wire hx.2.lt
    refine (h.need _).addNode hs (by omega) ⟨served_bit, b1.2.1.trans (by omega), b1.2.2.1.trans (by omega),
      by show (Build.slotOf _ .Bit).val < 32; rw [Build.slotOf_bit]; exact h.slot, nofun, ?_⟩
    rintro _ ⟨⟩; exact ⟨hx.1, hx.2.lt⟩
  case checkRing b =>
    exact Firm.mono (n := n) { h.need _ with wide := by rintro _ ⟨⟩; exact hx.2 } (by omega) hs
  case loose r k v U t =>
    unfold Full.loose
    dsimp only
    generalize ((r = .K ∨ r = .F) ∧ _) = p
    have s := h.sums.1
    have g := ((h.need p).drawnIn_grows .Mask .All r k 0#u32 true).1
    refine ((h.need p).drawn hs .Mask .All hx true (by omega) (by omega)).addStep'
      (by show (c.plan.steps.val.map _).sum + k.val + 1 ≤ _; omega) ⟨by show t.val ≤ _; omega, by simp [bare], nofun, ?_, nofun⟩
    rintro _ ⟨⟩
    exact lt_of_lt_of_eq ((word_le _).trans_lt (by omega)) g.symm
  case sum U k t => exact h.told hs (s := bare t .Sum .Residue k U) (by show n + k.val + 2 ≤ _; omega) ⟨by show t.val ≤ _; omega, by simp [bare], nofun, rfl⟩
  case cut U k x t =>
    have le : k.val / max x.group.val 1 * Build.card U ≤ 32 * k.val := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul (Proof.members_le _) (Nat.div_le_self ..)
    have s := h.sums.1
    unfold Build.cut
    dsimp only
    generalize (0 < x.group.val ∧ _) = p
    have e (y) : (snoc c.plan.publics y).val = c.plan.publics.val ++ [y] := snoc_val _ (by omega)
    have a := ((h.need p).mono (by omega) hs).addShown' (by show c.plan.publics.val.length + 1 ≤ _; omega) .Residue (count := k) (ready := t) false
      ⟨by omega, by omega⟩
    have b := a.addShown' (by simp only [Build.addShown_publics, Build.need_plan, e]; simp; omega) .Bit
      (count := word (k.val / max x.group.val 1 * Build.card U)) (ready := t) false ⟨(word_le _).trans (by omega), by omega⟩
    refine b.addStep' (by show (c.plan.steps.val.map _).sum + k.val + 1 ≤ _; omega) ⟨by show t.val ≤ _; omega, by simp [bare], nofun, nofun, ?_⟩
    rintro _ ⟨⟩
    simp only [Build.addShown_publics, Build.need_plan, Build.addShown_fst]
    rw [snoc_val _ (by rw [e]; simp; omega), e]
    exact (word_le _).trans_lt (by simp)
  case claim f =>
    have hw := fun w hw => (hx.wires (w := w) hw).lt
    have hh := h.head hx.2.1 hw
    have s := h.sums.2.2.1
    refine ((h.mono (by omega) hs).need _).addStarred (L := ⟨_, _, f, none, none, some c.slot, _, none, vec [], _⟩) ?_
      (le_trans (Nat.add_le_add_right h.stars _) (Nat.add_le_add_left (by show lanesOf c f ≤ _; unfold lanesOf; omega) _))
      ⟨hh.1, hx.stars, fun _ => hx.2.1, fun w hy => ?_, nofun, ?_⟩
    · show (c.plan.lines.val.map _).sum + (((Build.head c f).count.val + 1) * (f.products.val.length + 1) + 0) ≤ _
      rw [Nat.mul_comm]; omega
    · rw [line_wires _ _ _ _ _ _ _ [] (by simp)] at hy
      exact hw w (by simpa [nats] using hy)
    · rintro _ ⟨⟩; exact h.slot
  case tie w =>
    have := (h.wire hx.lt).2.1
    exact ((h.mono (by omega) hs).withTie (by omega) [w] (by simp) (by simp [Build.wire]; omega) (by simpa using hx.lt)).need _
  case factors k t =>
    have h' := h.mono (m := n + (k.val + t.val + 1 + 0)) (by omega) hs
    have e : (snoc c.plan.factors k).val = c.plan.factors.val ++ [k] := snoc_val _ (by omega)
    exact { h' with
      lengths := by simp only [Build.factors, e, List.length_append, List.length_singleton]; omega
      factors := ⟨(word_le _).trans (max_le h'.factors.1 (by omega)), fun x hy => by
        simp only [Build.factors, e] at hy
        exact (List.mem_append.1 hy).elim (h'.factors.2 x) fun o => by rw [List.mem_singleton.1 o]; omega⟩ }
  case numbers j bits y => exact h.numbers' hs j bits y (fun b hb => (hx.1 b hb).lt) hx.2 (by omega)
  case sourceInAll k => exact h.sourceInAll k hs
  case sumOf l b =>
    have := (h.wire (hx.2 _ (mem_get (List.length_pos_iff.2 hx.1))).lt).2.1
    exact h.bitNode hs (by omega) _ _ (this.trans (by omega)) ((word_le _).trans ((h.most_ready fun w hw => (hx.2 w hw).lt).trans (by omega)))
      ⟨nofun, nofun⟩
  case zeros k =>
    exact h.addNode hs (by omega) ⟨served_bit, by show k.val ≤ _; omega, Nat.zero_le _,
      by show (Build.slotOf _ .Bit).val < 32; rw [Build.slotOf_bit]; exact h.slot, nofun, nofun⟩
  case guard U lean => exact Firm.mono (n := n) { h.need _ with forced := fun S e => by cases e; simp } (by omega) hs
  case «seal» on =>
    refine Firm.mono (n := n) { h.need _ with forced := fun S e => ?_ } (by omega) hs
    obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.1 (show c.plan.seals.map _ = some S from e)
    exact h.forced T hT
  case note j k t =>
    exact (h.need _).told hs (s := bare t (.Note j) .Residue k (Build.one j)) (by show n + k.val + 2 ≤ _; omega)
      ⟨by show t.val ≤ _; omega, by simp [bare], nofun, rfl⟩

end Refine.SeedEngine.Batch.Full
