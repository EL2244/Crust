import ExactSeeds.SlotBatch.Proof.Prep.RulesValues
import SeedEngine.Proof.PlainRules
import ExactSeeds.SlotBatch.Proof.Layout
import ExactSeeds.SlotBatch.Statement.Matching
/-! # The program of a batch meets the rules of the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
namespace Rules
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Program known)

section Sums
variable {C L F R : Type} [Fintype C] [Fintype L] [Fintype F] [AddCommMonoid R] {_ : DecidableEq (C ⊕ L)} (g : C ⊕ L × F → R)
theorem sum_left (c : C) : ∑ l : C ⊕ L × F, (if .inl c = l.map id Prod.fst then g l else 0) = g (.inl c) := by
  simp [Fintype.sum_sum_type]
theorem sum_right (a : L) : ∑ l : C ⊕ L × F, (if .inr a = l.map id Prod.fst then g l else 0) = ∑ d, g (.inr (a, d)) := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type_right]
end Sums

variable {N : ℕ} {D : Design N} (y : D.Order)

/-- The gaps, from the known streams `t`, the replies `e` and the shown sums `s`. A column of a dealer in `C⁺` reads known streams and
replies, and other columns have no gap. The gap of a gate is the shown sum less the reply, plus the numbers of corrupt leaders. -/
def gap (t : D.setting.Sets → Option D.setting.Stream) (_ : D.setting.Vals) (e s : D.setting.Replies) : D.setting.PerTie
  | ⟨_, .inl c, rfl⟩ => if D.Used y.r c ∧ y.dealer c.2.2 ∈ D.base.plus.1 then
      (entered c (hide (y.dealer c.2.2) t) e : D.base.Res (D.mod c.1)) -
        (sign c.1 * pieces (hide (y.dealer c.2.2) t) (·.1.1 c) + shift y.r (seen y e) c) else 0
  | ⟨_, .inr l, rfl⟩ => if l < 1536 * y.r.gates then (s (.sum l) - e (.sum l) : D.base.Res D.large) +
      ∑ d with y.leader l d ∈ D.base.corrupt, (summand l d (hide (y.leader l d) t) : D.base.Res D.large) else 0

variable (h : D.setting.Hand) (e : D.setting.Replies)

/-- The gap of a tie sums the numbers that it names. -/
theorem gap_eq (ι : D.setting.Ties) : (flat y).gap h e ι =
    ∑ l : D.setting.Num, (if ι.2.1 = l.map id Prod.fst then
      (owner y l).elim 0 fun j => ((flat y).num h e j l : D.base.Res ι.1) else 0) -
      (flat y).wire (side y ι) none h ((flat y).before (D.times.tied + 1) e) := by
  refine congrArg (· - _) ((sum_owned (owner y) (fun j => ?_) (fun j l => ?_) _).trans (sum_congr rfl fun l _ => ?_))
  · exact mem_filter.trans (and_iff_right (mem_univ _))
  · exact mem_filter.trans (and_iff_right (mem_univ _))
  · have e₁ (j e) : (flat y).factor j l ι e = if ι.2.1 = l.map id Prod.fst then 1 else 0 := rfl
    simp only [e₁]
    cases owner y l
    · exact (ite_self _).symm
    · exact boole_mul _ _

theorem gap_column (hT : D.times.Ok) {c : Col D.n D.ι} (hc : D.Used y.r c) : (flat y).gap h e ⟨_, .inl c, rfl⟩ =
    (entered c (Program.held (y.dealer c.2.2) h.t) e : D.base.Res (D.mod c.1)) -
      (sign c.1 * pieces (Program.held (y.dealer c.2.2) h.t) (·.1.1 c) + shift y.r (seen y e) c) := by
  rw [gap_eq, wire_side_column y h e hT hc, ← num_column y h e hT hc, sum_left, (owner_column y).2 ⟨hc, rfl⟩]
  rfl

theorem gap_column' {c : Col D.n D.ι} (hc : ¬ D.Used y.r c) : (flat y).gap h e ⟨_, .inl c, rfl⟩ = 0 := by
  rw [gap_eq, side_column' y hc, SeedEngine.Proof.Plain.wire_public, sum_left, show owner y (.inl c) = none from if_neg hc]
  exact sub_self _

theorem gap_gate (hT : D.times.Ok) {l : Fin D.n} (hl : l < 1536 * y.r.gates) : (flat y).gap h e ⟨_, .inr l, rfl⟩ =
    ∑ d, (summand l d (Program.held (y.leader l d) h.t) : D.base.Res D.large) -
      (e (.sum l) - (flat y).summed h e (.sum l)) := by
  rw [gap_eq, wire_side_gate y h e hT hl, sum_right]
  refine congrArg (· - _) (sum_congr rfl fun d _ => ?_)
  rw [(owner_gate y (x := (l, d))).2 ⟨hl, rfl⟩, ← num_gate y h e]
  rfl

theorem gap_gate' {l : Fin D.n} (hl : ¬ l < 1536 * y.r.gates) : (flat y).gap h e ⟨_, .inr l, rfl⟩ = 0 := by
  rw [gap_eq, side_gate' y hl, SeedEngine.Proof.Plain.wire_public, sum_right, sum_eq_zero fun d _ => by
    rw [show owner y (.inr (l, d)) = none from if_neg hl]; rfl]
  exact sub_self _

/-- The shown sum of a gate holds the numbers of the leaders that are not corrupt. -/
theorem shown_gate {l : Fin D.n} (hl : l < 1536 * y.r.gates) (x z) : (flat y).showsOn h x z e (.sum l) =
    ∑ d with y.leader l d ∉ D.base.corrupt, (summand l d (Program.held (y.leader l d) h.t) : D.base.Res D.large) +
      (flat y).summed h e (.sum l) := by
  simp only [Program.showsOn, Program.privately, role_sum y hl, if_true]
  refine congrArg (· + _) ?_
  rw [← sum_fiberwise_of_maps_to (s := {d | y.leader l d ∉ D.base.corrupt}) (g := y.leader l)
    (t := insert (y.further l) (univ.map (y.leader l)) \ D.base.corrupt) (by simp)]
  refine sum_congr rfl fun j hj => sum_congr ?_ fun d hd => ?_
  · ext d
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun e => ⟨e ▸ (mem_sdiff.1 hj).2, e⟩, And.right⟩
  · rw [(mem_filter.1 hd).2]
    rfl

/-- **Gaps follow from known streams, replies and shown sums.** -/
theorem gaps (hD : D.Ok) {X} (hX : (program y).Shape X) : (flat y).Gaps ((flat y).natural (layout y) (gap y)) := by
  intro _ h x z e _ hs _
  change _ = gap y _ ((flat y).open' h.vals) e _
  funext ι
  obtain ⟨_, c | l, rfl⟩ := ι
  · by_cases hc : D.Used y.r c
    · rw [gap_column y h e hD.times hc]
      by_cases hj : y.dealer c.2.2 ∈ D.base.plus.1
      · exact ((if_pos ⟨hc, hj⟩).trans (by rw [hide_known hj])).symm
      · have hd : y.dealer c.2.2 ∈ (flat y).dealers :=
          mem_filter.2 ⟨mem_univ _, .inl c, (owner_column y).2 ⟨hc, rfl⟩⟩
        rw [entered_honest y h e hD.times hc x
          (hs _ (hX.preparers.1 (hX.dealers _ hd).1) fun hc => hj (hD.setting.within hc)).2, sub_self]
        exact (if_neg fun h => hj h.2).symm
    · exact (gap_column' y h e hc).trans (if_neg fun h => hc h.1).symm
  · by_cases hl : l < 1536 * y.r.gates
    · refine (gap_gate y h e hD.times hl).trans (Eq.trans ?_ (if_pos hl).symm)
      rw [shown_gate y h e hl, sum_congr (s₁ := {d | y.leader l d ∈ D.base.corrupt}) rfl fun d hd => by
        rw [hide_known (hD.setting.within (mem_filter.1 hd).2)], ← sum_filter_add_sum_filter_not univ (y.leader l · ∈ D.base.corrupt)]
      ring
    · exact (gap_gate' y h e hl).trans (if_neg hl).symm

/-- The program of an order is the program in the first slot under a layout. -/
theorem relaid : Relaid (flat y) (program y) := SlotBatch.Proof.relays _ _ _ (no_loose y)
theorem layout_eq : Design.layout y = layout y := by rw [Design.layout, (relaid y).masked]; rfl
/-- **The program is plain.** -/
theorem plain (hT : D.times.Ok) : (program y).Plain (Design.layout y) :=
  layout_eq y ▸ SlotBatch.Proof.plain_laid _ (plain_flat y hT) (no_loose y) fun _ => inferInstanceAs (IsEmpty Empty)
/-- The program meets all rules under the natural matching. -/
theorem good (hD : D.Ok) {X} (hX : (program y).Shape X) (hs : (program y).Separates) :
    (program y).Good ((program y).natural (Design.layout y) (gap y)) X := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := SeedEngine.Proof.Plain.plainRules _ X _ _ (gap y) hX (plain y hD.times)
  refine ⟨hX, hs, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅, ?_⟩
  rw [(relaid y).gaps, (relaid y).natural, layout_eq]
  exact gaps y hD hX
end Rules
end ExactSeeds.SlotBatch.Prep.Proof
