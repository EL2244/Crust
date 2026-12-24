import ExactSeeds.SlotBatch.Statement.Wired
import ExactSeeds.SlotBatch.Proof.Prep.GatesTop
import ExactSeeds.Prep.Proof.WiredWorld
/-! # The runs of a design as one slot sees them, as a world of written gates, and its lines -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Wired
open Classical Finset Batch Lines
open Common hiding shown
open ExactSeeds.Prep.Wiring
open ExactSeeds.Prep.Wired (all_parts all_uses all_stocks scan_eq)
open ExactSeeds.Prep.Plan (allUses)
open Gates (Case group bit_line before_top top_far top_lt before_digit line_eq)
open SlotBatch.Proof.Batch (digitAt_congr)
open ExactSeeds.Proof (bit_num num_bit num_lt num_congr)
open scoped BigOperators

variable {N : ℕ} (D : Design N) (Λ : D.Pattern) (b : Stock → ℕ) (r : BatchReq N) (s : D.base.σ)
  (F : ℕ → ExactSeeds.Prep.Wiring.Gate (Plan.View N) (In D.n D.ι)) (B : ℕ)
/-- The inputs are the entered bits of the groups in the slot, and all others read 0. -/
@[reducible] def world : World (Plan.View N) (In D.n D.ι) where
  Ω := Case D
  view τ ω := (ω.s.r, D.before ω.s.r ω.x.opened (τ + 1))
  input a ω := if Λ.group r a.1.1 a.1.2.1 = s then ω.v a else 0
  enters a := D.times.enter a.1.1.family
  F := F
  cap := B
/-- The plan with the rounds of the design. -/
@[reducible] def plan : Plan N := ⟨D.M, D.k, D.n, D.ι, D.base.σ, fun l => D.chain l, D.times, D.lay, D.lines, D.digits, b,
  fun c => D.spot r c, joint, D.base.base, Λ.group r, Λ.part r, Λ.test, Λ.digit⟩
variable {D Λ b r s F B}

/-! ## What the wiring reads -/

theorem reads_request {γ : Type} (f : BatchReq N → γ) (τ : ℕ) : (world D Λ r s F B).Reads τ (fun v => f v.1) fun ω => f ω.s.r :=
  fun _ _ _ => rfl
theorem top_eq (ω : Case D) {t : ℕ} (ht : D.times.top + 2 ≤ t) : (D.before ω.s.r ω.x.opened (t + 1)).top = ω.x.top := by
  funext l
  by_cases hl : l < D.n
  · have a {x : ℕ} (h : x < 2 ^ 3) : x = num 3 (bit x) := by rw [num_bit, Nat.mod_eq_of_lt h]
    have lt : (D.before ω.s.r ω.x.opened (t + 1)).top l < 2 ^ 3 := (dif_pos hl).trans_lt (num_lt ..)
    exact (a lt).trans ((num_congr fun e he => before_top _ _ hl he (by omega)).trans (a (top_lt ..)).symm)
  · exact (dif_neg hl).trans (top_far ω hl).symm
theorem reads_bit (l : Fin D.n) {e : ℕ} (he : e < 3) :
    (world D Λ r s F B).Reads (D.times.top + e) (fun v => bit (v.2.top l) e = 0) fun ω => bit (ω.x.top l) e = 0 :=
  fun _ ht _ => congrArg (· = 0) (before_top _ _ l.2 he (Nat.lt_succ_of_le ht))
theorem seats_eq (ω : Case D) {t : ℕ} (ht : D.times.high ≤ t) :
    digitAt D.batch ω.s.r (D.before ω.s.r ω.x.opened (t + 1)).digit = digitAt D.batch ω.s.r ω.x.shown :=
  digitAt_congr fun u l _ => not_congr (before_digit ω (Nat.lt_succ_of_le ht) u l)
theorem stocked_eq {J C : Type} [i : DecidableEq J] [i' : DecidableEq C] (order : List J) (want : J → C) (stock : ℕ → C) (n : ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] (j : J) : stocked order want stock n (keep ·) j = byStock order want stock n keep j := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  obtain rfl : i' = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  unfold stocked byStock
  refine if_congr Iff.rfl ?_ rfl
  rw [scan_eq]
  simp only [decide_eq_true_eq]
theorem sum_uses (f : Use → ℕ) : (allUses.map f).sum = ∑ u, f u := by
  rw [← List.sum_toFinset _ all_uses.2, eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (all_uses.1 i)]
theorem home_eq : (plan D Λ b r).home = Λ.line r := rfl
variable (drops : Λ.Drops) (steady : Λ.Steady)
include drops steady
theorem lineOf_eq (v P i t) : (plan D Λ b r).lineOf v P i t = lineAt D.batch v.1 v.2.top P i t := by
  refine if_congr Iff.rfl ((stocked_eq ..).trans ?_) rfl
  rw [show (D.batch.fill v.1).get = _ from drops.nonces v.1, line_eq steady r v.1, (steady v.1 r).1]
  rfl
theorem digitOf_eq (v u i j) : ((plan D Λ b r).digitOf v u i j).map joint = digitAt D.batch v.1 v.2.digit u i j := by
  unfold Plan.digitOf digitAt
  rw [apply_ite (Option.map joint)]
  refine if_congr Iff.rfl (congrArg _ ((stocked_eq ..).trans ?_)) rfl
  rw [show (D.batch.seat v.1).get = _ from drops.digits v.1, line_eq steady r v.1, (steady v.1 r).1, sum_uses]
  rfl
theorem reads_lineAt (P : Part) (i t : ℕ) : (world D Λ r s F B).Reads (D.times.top + 2) (fun v => (plan D Λ b r).lineOf v P i t)
    fun ω => lineAt D.batch ω.s.r ω.x.top P i t := fun _ ht ω =>
  (lineOf_eq drops steady ..).trans (congrArg (lineAt D.batch ω.s.r · P i t) (top_eq ω ht))
theorem reads_digitAt (u : Use) (i j : ℕ) : (world D Λ r s F B).Reads D.times.high (fun v => (plan D Λ b r).digitOf v u i j)
    fun ω => (digitAt D.batch ω.s.r ω.x.shown u i j).map joint.symm := fun t ht ω => by
  dsimp only
  rw [← seats_eq ω ht, ← digitOf_eq (b := b) (r := r) drops steady (_, _), Option.map_map]
  simp
theorem reads_gives (P : Part) (i : ℕ) : (world D Λ r s F B).Reads (max (D.times.top + 2) D.times.high) (fun v => (plan D Λ b r).Gives v P i)
    fun ω => ω.x.opened.Gives D.batch 0 ω.s.r P i := fun t ht ω => by
  have a (u i j) : (plan D Λ b r).digitOf (ω.s.r, D.before ω.s.r ω.x.opened (t + 1)) u i j ≠ none ↔
      digitAt D.batch ω.s.r ω.x.opened.digit u i j ≠ none := by
    rw [show ω.x.opened.digit = ω.x.shown from rfl, ← seats_eq ω (le_of_max_le_right ht), ← digitOf_eq (b := b) (r := r) drops steady (_, _)]
    simp
  have c : (D.before ω.s.r ω.x.opened (t + 1)).top = ω.x.opened.top := top_eq ω (le_of_max_le_left ht)
  simp only [Plan.Gives, Plan.Fills, lineOf_eq drops steady, Opened.Gives, Opened.Fills, a, c]
omit drops steady

/-! ## Lines -/

variable {L : ℕ}
theorem mem_mine {c l} : l ∈ (plan D Λ b r).mine s c ↔ l < b c ∧ Λ.line r c l = s := by
  simp only [Plan.mine, List.mem_filter, List.mem_range, decide_eq_true_eq]
  rfl
theorem mem_parts {P i} : i ∈ (plan D Λ b r).parts s P ↔ i < b (.mask P) / (D.lay P).slots ∧ Λ.part r P i = s := by
  simp only [Plan.parts, List.mem_filter, List.mem_range, decide_eq_true_eq]
/-- One program of one cost for each member of a list. -/
theorem each_cost {V A α : Type} [Inhabited α] {f : ℕ → Build V A α} {c : ℕ × ℕ} {l : List ℕ} {S : Finset ℕ} (hl : l.Nodup) (h : ∀ i, i ∈ l ↔ i ∈ S)
    (hf : ∀ i, Costs (f i) c) : Costs (each f l) (#S • c) := (Costs.each l hf).mono (by
  rw [List.map_const', List.sum_replicate, ← List.toFinset_card_of_nodup hl, show l.toFinset = S from Finset.ext fun i => List.mem_toFinset.trans (h i)])
theorem mine_cost {V A α : Type} [Inhabited α] {f : ℕ → Build V A α} {c : ℕ × ℕ} (k : Stock) (hf : ∀ i, Costs (f i) c) :
    Costs (each f ((plan D Λ b r).mine s k)) (#(Gates.mine b Λ r s k) • c) :=
  each_cost (List.nodup_range.filter _) (fun _ => mem_mine.trans (by simp)) hf
theorem mem_rows (c : Chain D.ι) : c ∈ (List.range D.M).map (fun l : ℕ => D.chain l) ↔ ∃ i, D.chain i = c := by
  refine ⟨fun h => let ⟨l, _, e⟩ := List.mem_map.1 h; ⟨l, e⟩, fun ⟨i, e⟩ => List.mem_map.2 ⟨i.val, List.mem_range.2 i.val_lt, ?_⟩⟩
  rw [ZMod.natCast_zmod_val, e]
variable (D Λ b r s F B L) in
/-- The digits of the lines of the slot that are built, one in each round. -/
def Lined (line : Stock → ℕ → (plan D Λ b r).Bits) : Prop := ∀ c, ∀ l < b c, Λ.line r c l = s →
  Skew (world D Λ r s F B) (D.times.enter c.family) L (line c l) fun ω => bit (D.line ω.s.r ω.v c l)
include steady in
theorem lined_ok (few : ∀ i, terms (D.chain i) ≤ L) (le : L ≤ B) :
    Builds (world D Λ r s F B) ((plan D Λ b r).lined s) (Lined D Λ b r s F B L) := by
  refine (Builds.all all_stocks.1 fun c => Builds.each _ fun g hg => chains_ok (W := world D Λ r s F B) (τ := D.times.enter c.family) _ c.width L
    (u := fun ω => group ω.v c g) (fun d i _ => ?_) (fun x hx => ?_) le).bind fun a h => .pure fun c l hl m i =>
      ((h c).1 _ (List.mem_dedup.2 (List.mem_map.2 ⟨l, mem_mine.2 ⟨hl, m⟩, rfl⟩)) _ ((mem_rows _).2 ⟨_, rfl⟩) i).congr fun ω => ?_
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hg)
    unfold Plan.column
    split_ifs with a
    · exact ((Holds.input (W := world D Λ r s F B) ((c, ⟨_, a.1⟩, d), ⟨i, a.2⟩) rfl).le ⟨Nat.le_add_right .., le_rfl⟩).congr fun ω =>
        ((dif_pos a.1).trans (dif_pos a.2)).trans (if_pos (mem_mine.1 hl).2).symm
    · refine .of_zero fun ω => ?_
      simp only [group, Design.at']
      split_ifs with h₁ h₂
      exacts [absurd ⟨h₁, h₂⟩ a, rfl, rfl]
  · obtain ⟨i, rfl⟩ := (mem_rows x).1 hx
    exact few i
  · exact congrFun ((bit_line ω.s.r ω.v c l).1.trans (by rw [(steady ω.s.r r).2.2])) i
theorem lined_cost : Costs ((plan D Λ b r).lined s) (∑ c : Stock, #((Gates.mine b Λ r s c).image fun l => D.spot r c l / D.M) •
    (ExactSeeds.Prep.Sizes.carries D.chain c.width, ExactSeeds.Prep.Sizes.carries D.chain c.width)) :=
  Costs.last (Costs.all all_stocks fun c => each_cost (List.nodup_dedup _) (fun g => by simp [mem_mine])
    fun g => chains_cost D.chain mem_rows c.width ((plan D Λ b r).column c g))
end ExactSeeds.SlotBatch.Prep.Wired
