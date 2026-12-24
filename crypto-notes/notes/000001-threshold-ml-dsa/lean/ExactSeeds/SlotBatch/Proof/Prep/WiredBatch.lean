import ExactSeeds.SlotBatch.Proof.Prep.WiredParts
/-! # The written program of a slot gives its openings and outputs -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Wired
open Classical Finset Batch Lines
open Common hiding shown
open ExactSeeds.Prep.Wiring
open ExactSeeds.Prep.Sizes (schedule)
open ExactSeeds.Prep.Wired (all_parts all_uses)
open Gates (Case small_le bit_top bit_zero shown_form digit_slot output)
open SlotBatch.Proof.Batch (bits_le hiddenBits_le digitAt_some tops_at)
open ExactSeeds.Proof (bit_num num_lt bit_div bit_mod)
open scoped BigOperators

variable {N : ℕ} {D : Design N} {Λ : D.Pattern} {b : Stock → ℕ} {r : BatchReq N} {s : D.base.σ}
  {F : ℕ → ExactSeeds.Prep.Wiring.Gate (Plan.View N) (In D.n D.ι)} {B B' L : ℕ}
variable (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Whole b) (drops : Λ.Drops) (steady : Λ.Steady) (thin : D.Thin L B B')
variable {line : Stock → ℕ → (plan D Λ b r).Bits} (h : Lined D Λ b r s F B L line) {nonce : ℕ → (plan D Λ b r).Bits × (plan D Λ b r).Sum}
  {ten : Use → ℕ → (plan D Λ b r).Bits} {made' : Part → ℕ → (plan D Λ b r).Made}
variable (hn : ∀ l < b .nonce, Λ.line r .nonce l = s → Holds (world D Λ r s F B) 44 (L + 1) (nonce l).2 fun ω => bit (D.line ω.s.r ω.v .nonce l) 20 +
    carry (Lines.below 23 (bit (D.line ω.s.r ω.v .nonce l))) (summandQ (bit (D.line ω.s.r ω.v .nonce l))) 0 20)
  (hd : ∀ u, ∀ l < b (.digit u), Λ.line r (.digit u) l = s → ∀ e < 10,
    Holds (world D Λ r s F B) 20 (3 * L + 2) (ten u l e) fun ω => bit (ω.x.ten u l) e)
  (hp : ∀ P, ∀ i < b (.mask P) / (D.lay P).slots, Λ.part r P i = s →
    (∀ t < P.width * P.height, Placed Λ r s F B L P i t ((made' P i).1 t)) ∧ Slotted Λ r s F B B' L P i (made' P i).2)
include thin in
theorem wide_le : 3 * L + 106 ≤ B' := le_trans (by omega) (thin.2.2.2 .low).2.2
include hb in
theorem made_lt (ω : Case D) {P : Part} {i : ℕ} (hi : i < made ω.s.r P) : i < b (.mask P) / (D.lay P).slots :=
  (Nat.le_div_iff_mul_le (D.lay P).pos).2 ((mul_comm ..).trans_le ((Nat.mul_le_mul_left _ hi).trans (hb.1 _ ω.fits (.mask P))))
include hT hb thin h hn in
theorem top_ok (l : Fin D.n) (e) (m : Λ.line r .nonce l = s) : Holds (world D Λ r s F B) (D.times.opens (.top l e : Opening D.n) - 1) B'
    ((plan D Λ b r).opens line nonce ten made' (.top l e)) fun ω => D.opened ω.s.r ω.x.opened (.top l e) := by
  have wide := wide_le thin
  have top : D.times.top = 45 := by rw [hT]; rfl
  change Holds (world D Λ r s F B) (D.times.top + e - 1) _ _ fun ω : Case D => bit (ω.x.top l) e
  simp only [Plan.opens]
  by_cases hl : l.val < b .nonce
  swap
  · rw [if_neg hl]
    refine .of_zero fun ω => ?_
    rw [show ω.x.top l = 0 from if_neg fun a => hl (lt_of_lt_of_le a (hb.1 _ ω.fits .nonce))]
    exact bit_zero _
  rw [if_pos hl]
  have q := reads_request (Λ := Λ) (r := r) (s := s) (F := F) (B := B) (fun r => l.val < D.lines r) 0
  have form (ω : Case D) : ω.x.top l = if l.val < D.lines ω.s.r then topDigits (bit (D.line ω.s.r ω.v .nonce l))
    (bit (D.line ω.s.r ω.v .nonce l) 20 + carry (Lines.below 23 (bit (D.line ω.s.r ω.v .nonce l)))
      (summandQ (bit (D.line ω.s.r ω.v .nonce l))) 0 20) else 0 := rfl
  have t (i) : Holds (world D Λ r s F B) (1 + i) L (line .nonce l i) fun ω => bit (D.line ω.s.r ω.v .nonce l) i := by
    simpa [hT, schedule, Stock.family] using h .nonce l hl m i
  have step (e : ℕ) (he : e < 2) := ((t (21 + e)).add ((t (20 + e)).when (reads_bit l (he.trans (by decide))))).when q
  have not (x y : Bit) : (if y = 0 then x else 0) = x * (1 + y) := by revert x y; decide
  fin_cases e
  · refine ((hn l hl m).when q).le.congr fun ω => ?_
    rw [form]
    split_ifs
    exacts [(bit_top ..).1, bit_zero _]
  · refine ((step 0 (by omega)).le ⟨by rw [top]; decide, by omega⟩).congr fun ω => ?_
    rw [form, not]
    split_ifs
    exacts [by rw [(bit_top ..).1]; exact (bit_top ..).2.1, bit_zero _]
  · refine ((step 1 (by omega)).le ⟨by rw [top]; decide, by omega⟩).congr fun ω => ?_
    rw [form, not]
    split_ifs
    exacts [by rw [(bit_top ..).2.1]; exact (bit_top ..).2.2, bit_zero _]
include hb drops steady in
/-- The wire of the line that a test slot takes. -/
theorem taken_ok {τ m : ℕ} (u : Use) (l : ℕ) (mine : Λ.part r u.1 (l / (D.lay u.1).slots) = s) {w : Use × ℕ → (plan D Λ b r).Sum}
    {g : Case D → Use × ℕ → Bit} (hw : ∀ x : Use × ℕ, x.2 < b (.digit x.1) → Λ.line r (.digit x.1) x.2 = s → Holds (world D Λ r s F B) τ m (w x) (g · x)) :
    Holds (world D Λ r s F B) (max D.times.high τ) m ((plan D Λ b r).taken u l w)
      fun ω => (digitAt D.batch ω.s.r ω.x.shown u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots)).elim 0 (g ω) := by
  have lt (ω : Case D) {x} (c : digitAt D.batch ω.s.r ω.x.shown u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots) = some x) :
    x.2 < b (.digit x.1) := (digitAt_some c).2.2.1.trans_le (hb.1 _ ω.fits (.digit x.1))
  refine (Holds.route (W := world D Λ r s F B) (reads_digitAt drops steady u _ _) (fun ω k c => ?_) fun k _ =>
    .cond (fun c => hw _ c.1 (c.2.trans mine)) fun _ => .zero).congr fun ω => ?_
  · obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 c
    unfold digitAt at a
    split_ifs at a
    obtain ⟨k, e, rfl⟩ := Option.map_eq_some_iff.1 a
    rw [Equiv.symm_apply_apply, sum_uses]
    exact ((D.batch.seat _).kept _ _ _ _ e).1.trans_le (Nat.mul_le_mul_left _ (sum_le_sum fun v _ => hb.1 _ ω.fits (.digit v)))
  · cases c : digitAt D.batch ω.s.r ω.x.shown u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots) with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.elim_some, Equiv.apply_symm_apply]
      exact (if_pos ⟨lt ω c, digit_slot drops steady c⟩).symm
include hT hb drops steady thin h hn hd hp in
theorem opens_ok (y) (m : Λ.opening r y = s) : Holds (world D Λ r s F B) (D.times.opens y - 1) B' ((plan D Λ b r).opens line nonce ten made' y)
    fun ω => D.opened ω.s.r ω.x.opened y := by
  have wide := wide_le thin
  have high : D.times.high = 21 := by rw [hT]; rfl
  cases y with
  | top l e => exact top_ok hT hb thin h hn l e m
  | high u l e =>
    change Holds (world D Λ r s F B) (D.times.high - 1) _ _ fun ω : Case D =>
      bit ((ω.x.shown u l).getD 0) (6 - hiddenBits D.batch ω.s.r ω.x.shown (u, l) + e)
    have form (ω : Case D) : ω.x.shown u l = if l < D.digits ω.s.r u then (if ω.x.ten u l / 64 = 0 then none
      else some (ω.x.ten u l / 2 ^ hiddenBits D.batch ω.s.r ω.x.shown (u, l))) else none := shown_form ω.x u l
    simp only [Plan.opens]
    split_ifs with a
    · refine ((hd u l a m (6 + e) (by omega)).when (reads_request (fun r => l.val < D.digits r u) 0)).le.congr fun ω => ?_
      have c := form ω
      have hb := hiddenBits_le (G := D.batch) ω.s.r ω.x.shown (u, l)
      generalize hiddenBits D.batch ω.s.r ω.x.shown (u, l) = w at c hb ⊢
      rw [c]
      split_ifs with a c
      · exact (bit_zero _).trans ((bit_zero _).symm.trans (c ▸ bit_div _ 6 e))
      · rw [Option.getD_some, bit_div, ← add_assoc, Nat.add_sub_cancel' hb]
      · exact bit_zero _
    · refine .of_zero fun ω => ?_
      rw [show ω.x.shown u l = none from if_neg fun c => a (lt_of_lt_of_le c (hb.1 _ ω.fits (.digit u)))]
      exact bit_zero _
  | mid u l e =>
    have six := bits_le u
    change Holds (world D Λ r s F B) (D.times.high + 1 - 1) _ _ fun ω : Case D => (digitAt D.batch ω.s.r ω.x.shown u (l / (D.lay u.1).slots)
      (l % (D.lay u.1).slots)).elim 0 fun x => if e.val < 6 - u.bits then bit ((ω.x.shown x.1 x.2).getD 0) e else 0
    simp only [Plan.opens]
    split_ifs with a
    · refine (taken_ok hb drops steady u l m fun x lt k => hd _ _ lt k (u.bits + e) (by omega)).le.congr fun ω => ?_
      cases c : digitAt D.batch ω.s.r ω.x.shown u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots) with
      | none => rfl
      | some y =>
        have form : ω.x.shown y.1 y.2 = Lines.shown u.bits (ω.x.ten y.1 y.2) := tops_at c
        have kept := (digitAt_some c).2.2.2
        rw [form, Lines.shown] at kept
        rw [Option.elim_some, Option.elim_some, form, Lines.shown, if_neg fun z => kept (if_pos z), Option.getD_some, bit_div]
    · refine .of_zero fun ω => ?_
      cases digitAt D.batch ω.s.r ω.x.shown u _ _ <;> rfl
  | theta u l e =>
    have late : 21 ≤ D.times.theta - 1 := by simp only [hT, schedule]; omega
    have six := bits_le u
    change Holds (world D Λ r s F B) (D.times.theta - 1) _ _ fun ω : Case D => bit (((digitAt D.batch ω.s.r ω.x.shown u
      (l / (D.lay u.1).slots) (l % (D.lay u.1).slots)).map (ω.x.link u (l / (D.lay u.1).slots) (l % (D.lay u.1).slots))).getD 0) e
    simp only [Plan.opens]
    split_ifs with a
    · refine (taken_ok hb drops steady u l m fun x lt k => (((hp u.1 _ a.1 m).2 _ (Nat.mod_lt _ (D.lay u.1).pos)).1 _).add
        (hd _ _ lt k e (by omega))).le.congr fun ω => ?_
      cases digitAt D.batch ω.s.r ω.x.shown u _ _ with
      | none => exact bit_zero _
      | some y => exact (congrFun (bit_num ..) _).trans (if_pos a.2)
    · refine .of_zero fun ω => ?_
      cases c : digitAt D.batch ω.s.r ω.x.shown u _ _ with
      | none => exact bit_zero _
      | some y => exact (congrFun (bit_num ..) _).trans (if_neg fun d => a ⟨made_lt hb ω (digitAt_some c).1, d⟩)
include hT hb drops steady thin hp in
theorem gives_ok (y) (m : Λ.output r y = s) : Holds (world D Λ r s F B) D.times.depth B' ((plan D Λ b r).gives made' y) (output y) := by
  have wide := wide_le thin
  have gate (P i) {a} {g : Case D → Bit} (hg : i < b (.mask P) / (D.lay P).slots → Holds (world D Λ r s F B) D.times.depth B' a g) :
      Holds (world D Λ r s F B) D.times.depth B' ((plan D Λ b r).given P i a)
        fun ω => if ω.x.opened.Gives D.batch 0 ω.s.r P i then g ω else 0 := by
    unfold Plan.given
    split_ifs with c
    · exact ((hg c).when (reads_gives drops steady P i)).le ⟨by simp only [hT, schedule]; omega, le_rfl⟩
    · exact .of_zero fun ω => if_neg fun d => c (made_lt hb ω d.1.1)
  have slot (P) (l : Fin D.n) (m) (a : l / (D.lay P).slots < b (.mask P) / (D.lay P).slots) := (hp P _ a m).2 _ (Nat.mod_lt l (D.lay P).pos)
  have cut (ω : Case D) (P) (l : Fin D.n) {f : ExactSeeds.Slot → Bit} (hf : f ⟨0, 0, 0, 0, 0, 0⟩ = 0) :
      f (((computed ω.x).cut D.batch ω.s.r (ω.x.opened.Gives D.batch 0 ω.s.r)).slot (l / (D.lay P).slots) P (l % (D.lay P).slots)) =
        if ω.x.opened.Gives D.batch 0 ω.s.r P (l / (D.lay P).slots) then
          f (ω.x.slot P (l / (D.lay P).slots) (l % (D.lay P).slots)) else 0 := by
    simp only [Handed.cut, computed, Nat.mod_lt _ (D.lay P).pos, and_true]
    split_ifs
    exacts [rfl, hf]
  cases y with
  | w1 l e =>
    have lt : l.val % 1536 < 6 * 256 := Nat.mod_lt _ (by decide)
    refine (gate .low (l / 1536) fun a => (((hp _ _ a m).1 _ lt).2.2 rfl lt e e.2).1.le
      ⟨by simp only [hT, schedule]; omega, by omega⟩).congr fun ω => ?_
    simp only [output, Design.value, Handed.cut, computed]
    split_ifs
    · rw [Run.w1, ZMod.val_natCast, Nat.mod_eq_of_lt (b := 16) (num_lt 4 _), bit_num]
      exact if_pos e.2
    · exact bit_zero _
  | table P l high k =>
    cases high
    · exact (gate P _ fun a => (slot P l m a).2.2.1 k).congr fun ω => cut ω P l (f := (·.B k)) rfl
    · exact (gate P _ fun a => (slot P l m a).2.1 k k.2).congr fun ω => cut ω P l (f := (·.A k)) rfl
  | lam P l => exact (gate P _ fun a => (slot P l m a).2.2.2).congr fun ω => cut ω P l (f := (·.lam)) rfl
  | part f i t => cases f <;> exact .zero
  | gate | vector | zeta | scaled => exact .zero
include hp in
/-- A digit of the high bits names one gate at most. -/
theorem once (l e) (m : Λ.output r (.w1 l e) = s) : ∃ n, ∀ v, ∀ y ∈ ((plan D Λ b r).gives made' (.w1 l e)).terms v, y = .inr n := by
  simp only [Plan.gives, Plan.given]
  split_ifs with a
  · have lt : l.val % 1536 < 6 * 256 := Nat.mod_lt _ (by decide)
    obtain ⟨n, hn⟩ := (((hp _ _ a m).1 _ lt).2.2 rfl lt e e.2).2
    refine ⟨n, fun v y hy => ?_⟩
    simp only [Wire.when, hn] at hy
    split_ifs at hy
    exacts [Multiset.mem_singleton.1 hy, absurd hy (Multiset.notMem_zero _)]
  · exact ⟨0, fun v y hy => absurd hy (Multiset.notMem_zero _)⟩

theorem batch_ok (hT : D.times = schedule D.k D.sortRounds) (hN : D.Narrow) (hb : D.Whole b) (drops : Λ.Drops) (steady : Λ.Steady)
    (thin : D.Thin L B B') : Builds (world D Λ r s F B) ((plan D Λ b r).batch s) fun x =>
      (∀ y, Λ.opening r y = s → Holds (world D Λ r s F B) (D.times.opens y - 1) B' (x.1 y) fun ω => D.opened ω.s.r ω.x.opened y) ∧
      (∀ y, Λ.output r y = s → Holds (world D Λ r s F B) D.times.depth B' (x.2 y) (output y)) ∧
      ∀ l e, Λ.output r (.w1 l e) = s → ∃ n, ∀ v, ∀ y ∈ (x.2 (.w1 l e)).terms v, y = .inr n := by
  have cap : 4 * L + 11 ≤ (world D Λ r s F B).cap := thin.2.1
  unfold Plan.batch
  refine Builds.bind (lined_ok steady thin.1 (le_trans (by omega) thin.2.1)) fun line h => ?_
  have nonce (l) (hl : l ∈ (plan D Λ b r).mine s .nonce) :
      Skew (world D Λ r s F B) 1 L (line .nonce l) fun ω => bit (D.line ω.s.r ω.v .nonce l) := by
    simpa [hT, schedule, Stock.family] using h .nonce l (mem_mine.1 hl).1 (mem_mine.1 hl).2
  have digit (u l) (hl : l ∈ (plan D Λ b r).mine s (.digit u)) :
      Skew (world D Λ r s F B) 1 L (line (.digit u) l) fun ω => bit (D.line ω.s.r ω.v (.digit u) l) := by
    simpa [hT, schedule, Stock.family] using h (.digit u) l (mem_mine.1 hl).1 (mem_mine.1 hl).2
  refine Builds.bind (Builds.each _ fun l hl => foldLarge_ok (nonce l hl)) fun x hx => ?_
  refine Builds.bind (Builds.all all_uses.1 fun u => Builds.each _ fun l hl => foldSmall_ok (digit u l hl) fun ω =>
    (Nat.div_le_div_right (Nat.le_add_right ..)).trans (small_le hN ω.s.r ω.v (c := .digit u) rfl l)) fun ten ht => ?_
  refine Builds.bind (Builds.all all_parts.1 fun P => Builds.each _ fun i hi => whole_ok hT hN hb drops steady thin h
    (fun l hl m => (hx.1 l (mem_mine.2 ⟨hl, m⟩)).1) (mem_parts.1 hi).1 (mem_parts.1 hi).2) fun made hp => ?_
  have hp (P i a m) := (hp P).1 i (mem_parts.2 ⟨a, m⟩)
  refine Builds.pure ⟨opens_ok hT hb drops steady thin h (fun l hl m => (hx.1 l (mem_mine.2 ⟨hl, m⟩)).2)
    (fun u l hl m e he => ((ht u).1 l (mem_mine.2 ⟨hl, m⟩) e).le.congr fun ω => ?_) hp, gives_ok hT hb drops steady thin hp, once hp⟩
  exact (congrFun (bit_mod _ 10) e).trans (if_pos he)
theorem batch_cost (hN : D.Narrow) : Costs ((plan D Λ b r).batch s) (Λ.size b r s) := by
  refine Costs.mono (lined_cost.bind fun _ => (mine_cost _ fun _ => foldLarge_cost _).bind fun _ =>
    (Costs.all all_uses fun _ => mine_cost _ fun _ => foldSmall_cost _).bind fun _ =>
    Costs.last (Costs.all all_parts fun P => each_cost (S := Gates.parts b Λ r s P) (List.nodup_range.filter _)
      (fun _ => mem_parts.trans (by simp)) fun i => whole_cost hN P i)) (le_of_eq ?_)
  rw [Design.Pattern.size, ← add_assoc, ← add_assoc]
end ExactSeeds.SlotBatch.Prep.Wired
