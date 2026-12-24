import ExactSeeds.SlotBatch.Witness.Met
/-! # Witness: an honest batch on nine slots passes inside the bound, and gives output -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Full
open Classical Finset Prep Prep.Design
open Batch
open Common hiding shown
open SeedEngine.Setting (Counts Call real bound sampler)
open SeedEngine.Witness (Digest)
open ExactSeeds.Prep.Design (counted)
open ExactSeeds.Witness (layouts)
open scoped ENNReal BigOperators

variable (κ : Eight) (A : Mat) (lever : Bool)
/-- **The bound is small.** Digests have 512 bits, MACs 256, and the rings of the check at least `q¹¹` residues. With up to `2¹²⁷` calls
of the hash, `2¹⁰⁰` steps, `2¹²⁸` salts, `2⁸⁰` tests and `2⁶⁴` names, the bound of the engine and the distance to the preparation under the
written sampler are below `2⁻¹²⁰`. The environments run the two programs of the profile only. -/
theorem bound_small (c : Counts) (hashes : c.hashes ≤ 2 ^ 127) (steps : c.steps ≤ 2 ^ 100) (salts : c.salts ≤ 2 ^ 128)
    (tests : c.tests ≤ 2 ^ 80) (names : c.names ≤ 2 ^ 64) : let D := design κ A; let X := profile κ A lever
    c.Capped X ∧ bound X c (q ^ 11) 1 < 1 / 2 ^ 120 ∧
    ∀ (h : D.Sound) (α : Type) (E : Prog D.setting.Call (Call.Ans _) α), c.Bound E →
      statDist ((real X).law E) (((picker κ A lever).world h X (sampler tools)).law E) < 1 / 2 ^ 120 := by
  have calls : c.calls (design κ A).setting = c.hashes + 12092 * c.steps :=
    congrArg (c.hashes + · * c.steps) (by decide : 2 + (Fintype.card (Fin 25) + 1) * SeedEngine.parts 30 = 12092)
  have cap : c.Capped (profile κ A lever) := ⟨by omega, names, tests, salts, (by decide : 26 ≤ 2 ^ 32)⟩
  exact ⟨cap, SeedEngine.Proof.whole_paired (setting_paired κ A) (rings κ A lever) cap, fun h α E b =>
    Proof.atSize _ _ h _ (design_ok κ A) _ (serves κ A lever) _ (setting_paired κ A) (rings κ A lever) α E c b cap _ (.inr rfl)⟩

/-- With no fold no coin can meet a node. -/
theorem node_le (b rid) : (program (order κ A lever b rid 0)).nodeChance ≤ 1 / 2 ^ 240 :=
  (sum_eq_zero fun c _ => by rw [show ((program (order κ A lever b rid 0)).blocks c).length = 0 from rfl]; simp).trans_le zero_le
/-- The honest environment for the first request, with any known streams and salts of corrupt holders. -/
def plan (known : (design κ A).setting.Table) (salt : Fin 25 → Digest) : (design κ A).setting.Plan where
  prog := program (order κ A lever false 0 0)
  known := known
  lasting _ _ := none
  priv _ := ()
  salt := salt
  name ν := (ν, none)
  source _ c := (0, origin κ A (order κ A lever false 0 0) c)
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := (Fintype.equivFin (design κ A).setting.Msg m : ℕ)
  lead := (0 : Fin 25)
  back := (room κ A).lanes.value (program (plain κ A lever false 0 0))
theorem plan_fits (known salt) : (plan κ A lever known salt).Fits (profile κ A lever) where
  parse _ _ := rfl
  fresh := no_reads κ A lever 0 0
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := by
    have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
        some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
    dsimp only [profile, plan]
    exact key m
  back p b h := ((room κ A).framed_back p b h).1
theorem few_parts : ∀ s : Fin 9, ((List.range 36).filter fun i => slot i = s).length = 4 := by decide
theorem few_each : ∀ (P : Part) (s s' : Fin 9), ((List.range 36 ×ˢ List.range (layouts P).slots).filter
    fun x => slot x.1 = s ∧ slot (x.1 + x.2) = s').length ≤ if P = .low then 12 else 8 := by decide +kernel
theorem few_seats (b : Bool) (s s' : Fin 9) : ((seats (request b) fun P => (layouts P).slots).filter
    fun x => slot x.2.1 = s ∧ slot (x.2.1 + x.2.2) = s').length ≤ if b then 40 else 56 := by
  have one (u : Use) (l : List (ℕ × ℕ)) : (([u] ×ˢ l).filter fun x => slot x.2.1 = s ∧ slot (x.2.1 + x.2.2) = s').length =
      (l.filter fun x => slot x.1 = s ∧ slot (x.1 + x.2) = s').length := by
    rw [List.product_cons, List.nil_product, List.append_nil, List.filter_map, List.length_map]
    rfl
  have a := few_each .low s s'
  have c := few_each .kept s s'
  have d := few_each .fresh s s'
  simp only [reduceCtorEq, if_true, if_false] at a c d
  rw [seats, show [Part.low, .kept, .fresh] ×ˢ [false, true] = [(.low, false), (.low, true), (.kept, false), (.kept, true), (.fresh, false),
    (.fresh, true)] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.filter_append, List.length_append, one, List.filter_nil, List.length_nil]
  cases b
  · change _ + (_ + (((List.range 36 ×ˢ _).filter _).length + (((List.range 36 ×ˢ _).filter _).length + _))) ≤ 56
    simp only [show made (request false) .low = 36 from rfl, show made (request false) .fresh = 36 from rfl]
    omega
  · simp only [show made (request true) .low = 36 from rfl, show made (request true) .fresh = 36 from rfl,
      show made (request true) .kept = 0 from rfl, List.range_zero, List.nil_product, List.filter_nil, List.length_nil, if_true]
    omega
/-- **The stocks suffice.** Each slot has 6,175 nonce lines in the first request and 2,550 in the second, and each pair of slots has 95 digit
lines for at most 56 places in the first and 74 for at most 40 in the second. These are the least numbers that `Stocked` admits for the
fullest pair. Under the openings of uniform residues all parts and attempts of either request give output but for
a chance of `90 · 2⁻⁷⁰`. -/
theorem gives (b : Bool) : mean (openings (design κ A).batch (request b))
    (fun o => ind (¬ ∀ P, ∀ i < made (request b) P, o.Gives (design κ A).batch 0 (request b) P i)) ≤ 90 / 2 ^ 70 := by
  have line (c l) : (pattern κ A).line (request b) c l = slot (l / block c) := slot_spot l
  refine (Proof.stocked _ _ (pattern κ A) (request b) (Proof.batch_sound (design_ok κ A)) (pattern_drops κ A) (fun p hp => ?_)
    (fun s => ?_) fun s s' => ?_).trans_eq (by rw [show Fintype.card (design κ A).base.σ = 9 from Fintype.card_fin 9]; norm_num)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    have := List.mem_range.1 hi
    cases b <;> simp [request, this]
  · have part (P : Part) (m n : ℕ) : (([P] ×ˢ List.range m ×ˢ List.range n).filter fun x => slot x.2.1 = s).length =
        ((List.range m).filter fun i => slot i = s).length * n := by
      rw [List.product_cons, List.nil_product, List.append_nil, List.filter_map, List.length_map]
      exact (length_filter_product _ _ fun i => slot i = s).trans (by rw [List.length_range])
    have need : ((coefficients (request b)).filter fun x => slot x.2.1 = s).length = if b then 2048 else 5120 := by
      rw [coefficients, List.filter_append, List.length_append, part, part]
      cases b <;> simp [request, few_parts]
    have lines : #{l ∈ range ((design κ A).lines (request b)) | slot l = s} = if b then 2550 else 6175 := by
      cases b
      exacts [card_slot 6175 s, card_slot 2550 s]
    have : ExactSeeds.Batch.Covers [(1196, 92), (1162, 214), (1151, 456)] (if b then 2550 else 6175) (if b then 2048 else 5120) := by
      cases b <;> simp [ExactSeeds.Batch.Covers]
    simp only [line, block, Nat.div_one]
    rw [← need, ← lines] at this
    convert this
  · have need := few_seats b s s'
    have lines := card_pair (if b then 74 else 95) s s'
    refine .inr ⟨(1315, 21), by simp, le_trans (b := 1000 * if b then 74 else 95)
      (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by convert need)) _) (by cases b <;> decide))
      (Nat.mul_le_mul_left _ (le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (.low, false)))))⟩
    have e : (design κ A).digits (request b) (.low, false) = 81 * if b then 74 else 95 := by cases b <;> rfl
    simp only [line, block, Nat.div_one, e]
    convert lines <;> rfl
/-- **An honest batch passes inside the bound, and gives output.** The honest environment for 36 attempts on new parts keeps to counts
within the caps. All holders outside the corrupt set get a result whose public values say that all parts and attempts give output,
but for a chance of `2⁻⁶³`, on the engine and over the preparation. The counts put tests under `2²⁷` for this batch, so by them the cap of
`2⁸⁰` tests is shown to hold `2⁵³` batches only, and the cap of `2⁷²` under short verdicts `2⁴⁵`, fewer than `2⁶⁴` signatures take. -/
theorem outputs_met (known salt) (h : (design κ A).Sound) : let p := plan κ A lever known salt; let X := profile κ A lever; let π := picker κ A lever
    let fails (x : (design κ A).setting.Dg × (design κ A).setting.Replies × ((design κ A).setting.H → Option (design κ A).setting.Result)) :=
      ind (¬ ∀ j, p.Honest j → ∃ out ∈ x.2.2 j, ∀ P, ∀ i < 36, π.reading.gives p.prog out.shown P i)
    p.Fits X ∧ (∀ j, p.Honest j ↔ j ∉ κ.C) ∧ (counted p).Bound (p.run X) ∧ (counted p).Capped X ∧ (counted p).steps ≤ 2 ^ 27 ∧
    mean ((real X).law (p.run X)) fails ≤ 1 / 2 ^ 63 ∧ mean ((π.world h X (sampler tools)).law (p.run X)) fails ≤ 1 / 2 ^ 63 := by
  intro p X π fails
  have one : 1 ≤ q ^ 11 := Nat.one_le_pow _ _ (by decide)
  have small : (counted p).steps ≤ 2 ^ 27 := by
    have las : Fintype.card ((s : (design κ A).setting.S) × (design κ A).setting.Las s) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim⟩
    have holders : Fintype.card (design κ A).setting.H = 25 := Fintype.card_fin 25
    have parts : SeedEngine.parts (design κ A).setting.deep = 465 := (by decide : SeedEngine.parts 30 = 465)
    simp only [counted, las, holders, parts, show p.prog.last = 142 from last_eq κ A lever false 0 0]
    decide
  obtain ⟨cap, lt, -⟩ := bound_small κ A lever (counted p) (small.trans (by norm_num)) (small.trans (by norm_num))
    (small.trans (by norm_num)) (small.trans (by norm_num)) (by decide : 1 ≤ 2 ^ 64)
  have req : π.reading.req p.prog = request false := congrArg (Option.elim · _ Order.r) (get_order κ A lever false 0 fun _ => rfl)
  obtain ⟨real, ideal⟩ := Proof.outputs _ _ h _ (design_ok κ A) _ (serves κ A lever) _ one (least κ A lever) p (plan_fits ..) rfl
    fun g => ∀ P, ∀ i < 36, g P i
  rw [req] at real ideal
  have short : mean (openings (design κ A).batch (request false))
      (fun o => ind (¬ ∀ P, ∀ i < 36, o.Gives (design κ A).batch 0 (request false) P i)) ≤ 90 / 2 ^ 70 := by
    refine le_trans (le_of_eq ?_) (gives κ A false)
    refine congrArg (mean _) (funext fun o => congrArg (fun x => ind (¬ x)) (propext (forall_congr' fun P => ?_)))
    cases P <;> rfl
  have two := add_le_add (node_le κ A lever false 0) short
  have sum : (1 : ℝ≥0∞) / 2 ^ 240 + 90 / 2 ^ 70 + .ofReal (1 / 2 ^ 120) ≤ 1 / 2 ^ 63 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num
  exact ⟨plan_fits .., fun j => and_iff_right (mem_univ _),
    (Proof.passes _ _ h _ (design_ok κ A) _ (serves κ A lever) _ one (least κ A lever) p (plan_fits ..) rfl).1, cap, small,
    real.trans (two.trans (le_self_add.trans sum)),
    (ideal _ (.inr rfl)).trans ((add_le_add two (ENNReal.ofReal_le_ofReal lt.le)).trans sum)⟩
end ExactSeeds.SlotBatch.Witness.Full
