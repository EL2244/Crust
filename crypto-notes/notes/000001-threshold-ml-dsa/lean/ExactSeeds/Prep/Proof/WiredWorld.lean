import ExactSeeds.Prep.Statement.Written
import ExactSeeds.Prep.Proof.WiredChain
import ExactSeeds.Prep.Proof.GatesLines
/-! # The runs of a design as a world of written gates, and its lines -/
noncomputable section
namespace ExactSeeds.Prep.Wired
open Classical Finset Batch Lines Sizes Wiring
open Common hiding shown
open Gates (Case group bit_line before_top top_far top_lt before_digit)
open ExactSeeds.Proof (bit_num num_bit num_lt num_congr bit_div bit_mod bit_of_lt)
open scoped BigOperators

variable {N : ℕ} (D : Design N) (b : Stock → ℕ) (F : ℕ → Wiring.Gate (Plan.View N) (In D.n D.ι)) (B : ℕ)
@[reducible] def world : World (Plan.View N) (In D.n D.ι) where
  Ω := Case D
  view τ ω := (ω.s.r, D.before ω.s.r ω.x.opened (τ + 1))
  input a ω := ω.v a
  enters a := D.times.enter a.1.1.family
  F := F
  cap := B
/-- The plan with the rounds of the design. -/
@[reducible] def plan : Plan N := ⟨D.batch, D.M, D.k, D.n, D.ι, fun l => D.chain l, D.times, b, D.parts b⟩
variable {D b F B}

/-! ## What the wiring reads -/

theorem reads_request {γ : Type} (f : BatchReq N → γ) (τ : ℕ) : (world D F B).Reads τ (fun v => f v.1) fun ω => f ω.s.r :=
  fun _ _ _ => rfl
theorem top_eq (ω : Case D) {t : ℕ} (ht : D.times.top + 2 ≤ t) : (D.before ω.s.r ω.x.opened (t + 1)).top = ω.x.top := by
  funext l
  by_cases hl : l < D.n
  · have a {x : ℕ} (h : x < 2 ^ 3) : x = num 3 (bit x) := by rw [num_bit, Nat.mod_eq_of_lt h]
    have lt : (D.before ω.s.r ω.x.opened (t + 1)).top l < 2 ^ 3 := (dif_pos hl).trans_lt (num_lt ..)
    exact (a lt).trans ((num_congr fun e he => before_top _ _ hl he (by omega)).trans (a (top_lt ..)).symm)
  · exact (dif_neg hl).trans (top_far ω hl).symm
theorem reads_bit (l : Fin D.n) {e : ℕ} (he : e < 3) :
    (world D F B).Reads (D.times.top + e) (fun v => bit (v.2.top l) e = 0) fun ω => bit (ω.x.top l) e = 0 :=
  fun _ ht _ => congrArg (· = 0) (before_top _ _ l.2 he (Nat.lt_succ_of_le ht))
theorem reads_kept (u : Use) (l : ℕ) :
    (world D F B).Reads D.times.high (fun v => v.2.digit u l ≠ none) fun ω => ω.x.shown u l ≠ none :=
  fun _ ht ω => congrArg Not (propext (before_digit ω (Nat.lt_succ_of_le ht) u l))
theorem scan_eq (n : ℕ) (keep : ℕ → Prop) [DecidablePred keep] (t : ℕ) : Plan.scan n (keep ·) t = Batch.pick n keep t :=
  congrArg (·[t]?) (List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl)
theorem lineOf_eq (v P i t) : (plan D b).lineOf v P i t = lineAt D.batch v.1 v.2.top P i t := if_congr Iff.rfl (scan_eq ..) rfl
theorem digitOf_eq (v u i j) : (plan D b).digitOf v u i j = digitAt D.batch v.1 v.2.digit u i j := if_congr Iff.rfl (scan_eq ..) rfl
theorem reads_lineAt (P : Part) (i t : ℕ) : (world D F B).Reads (D.times.top + 2) (fun v => (plan D b).lineOf v P i t)
    fun ω => lineAt D.batch ω.s.r ω.x.top P i t := fun _ ht ω =>
  (lineOf_eq ..).trans (congrArg (lineAt D.batch ω.s.r · P i t) (top_eq ω ht))
theorem reads_digitAt (u : Use) (i j : ℕ) : (world D F B).Reads D.times.high (fun v => (plan D b).digitOf v u i j)
    fun ω => digitAt D.batch ω.s.r ω.x.shown u i j := fun t ht ω => (digitOf_eq ..).trans
  (if_congr Iff.rfl (congrArg (Batch.pick _ · _) (funext fun l => reads_kept (F := F) (B := B) u l t ht ω)) rfl)
theorem reads_gives (P : Part) (i : ℕ) : (world D F B).Reads (max (D.times.top + 2) D.times.high) (fun v => (plan D b).Gives v P i)
    fun ω => ω.x.opened.Gives D.batch 0 ω.s.r P i := fun t ht ω => by
  have a (u i j) : digitAt D.batch ω.s.r (D.before ω.s.r ω.x.opened (t + 1)).digit u i j = digitAt D.batch ω.s.r ω.x.opened.digit u i j :=
    (digitOf_eq (b := b) (_, _) ..).symm.trans (reads_digitAt (F := F) (B := B) u i j t (le_of_max_le_right ht) ω)
  have c : (D.before ω.s.r ω.x.opened (t + 1)).top = ω.x.opened.top := top_eq ω (le_of_max_le_left ht)
  simp only [Plan.Gives, Plan.Fills, lineOf_eq, digitOf_eq, Opened.Gives, Opened.Fills, a, c]

/-! ## Lines -/

variable {L : ℕ}
theorem all_parts : (∀ P, P ∈ Plan.allParts) ∧ Plan.allParts.Nodup := by decide
theorem all_uses : (∀ u, u ∈ Plan.allUses) ∧ Plan.allUses.Nodup := by decide
theorem all_stocks : (∀ s, s ∈ Plan.allStocks) ∧ Plan.allStocks.Nodup :=
  ⟨fun s => by cases s <;> simp [Plan.allStocks, all_parts.1, all_uses.1], by decide⟩
theorem mem_rows (c : Chain D.ι) : c ∈ (List.range D.M).map (fun l : ℕ => D.chain l) ↔ ∃ i, D.chain i = c := by
  refine ⟨fun h => let ⟨l, _, e⟩ := List.mem_map.1 h; ⟨l, e⟩, fun ⟨i, e⟩ => List.mem_map.2 ⟨i.val, List.mem_range.2 i.val_lt, ?_⟩⟩
  rw [ZMod.natCast_zmod_val, e]
variable (D b F B L) in
/-- The digits of the lines that are built, one in each round. -/
def Lined (line : Stock → ℕ → (plan D b).Bits) : Prop :=
  ∀ s, ∀ l < b s, Skew (world D F B) (D.times.enter s.family) L (line s l) fun ω => bit (D.line ω.v s l)
theorem lined_ok (few : ∀ i, terms (D.chain i) ≤ L) (le : L ≤ B) : Builds (world D F B) (plan D b).lined (Lined D b F B L) := by
  refine (Builds.all all_stocks.1 fun s => Builds.upTo _ fun g _ => chains_ok (W := world D F B) (τ := D.times.enter s.family) _ s.width L
    (u := fun ω => group ω.v s g) (fun d i _ => ?_) (fun c hc => ?_) le).bind fun a h => .pure fun s l hl i =>
      (h s _ ?_ _ ((mem_rows _).2 ⟨_, rfl⟩) i).congr fun ω => congrFun (bit_line ..).1 i
  · unfold Plan.column
    split_ifs with a
    · exact ((Holds.input (W := world D F B) ((s, ⟨g, a.1⟩, d), ⟨i, a.2⟩) rfl).le ⟨Nat.le_add_right .., le_rfl⟩).congr fun ω =>
        (dif_pos a.1).trans (dif_pos a.2)
    · refine .of_zero fun ω => ?_
      simp only [group, Design.at']
      split_ifs with h₁ h₂
      exacts [absurd ⟨h₁, h₂⟩ a, rfl, rfl]
  · obtain ⟨i, rfl⟩ := (mem_rows c).1 hc
    exact few i
  · have pos := NeZero.pos D.M
    have := Nat.mul_div_le l D.M
    change l / D.M < (b s + D.M - 1) / D.M
    rw [Nat.lt_div_iff_mul_lt pos, mul_comm]
    omega
theorem lined_cost : Costs (plan D b).lined
    (∑ s : Stock, ((b s + D.M - 1) / D.M) • (Sizes.carries D.chain s.width, Sizes.carries D.chain s.width)) :=
  Costs.last (Costs.all all_stocks fun s => Costs.upTo _ fun g => chains_cost D.chain mem_rows s.width ((plan D b).column s g))
end ExactSeeds.Prep.Wired
