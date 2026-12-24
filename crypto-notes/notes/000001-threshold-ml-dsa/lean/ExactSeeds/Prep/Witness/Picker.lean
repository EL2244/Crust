import ExactSeeds.Prep.Witness.Nine
import ExactSeeds.Prep.Proof.Top
/-! # Witness: a picker for the profile among nine holders, and a small bound for runs that can pass -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Design
open Common (q Prog statDist)
open SeedEngine.Setting (Counts Call real bound sampler)
open scoped ENNReal

variable (κ : Key)
/-- The order that a program names. It is the second one if the program carries its first coefficient, with the name in the
address of this coefficient. -/
def Key.read (P : κ.design.setting.Program) : κ.design.Order :=
  κ.order (P.reads .large (0, 0)).isSome (((P.reads .large (0, 0)).map (·.rid)).getD 0)
/-- It reads the order, and refuses a program that this order does not give. -/
def Key.picker : κ.design.Picker where
  get P := if program (κ.read P) = P then some (κ.read P) else none
  ok P y e := by
    split_ifs at e with h
    cases e
    exact ⟨κ.order_ok .., h⟩
theorem Key.read_of {P : κ.design.setting.Program} {a} (e : P.reads .large (0, 0) = a) :
    κ.read P = κ.order a.isSome ((a.map (·.rid)).getD 0) := e ▸ rfl
theorem Key.read_parse {x z} (h : κ.profile.parse x = some z) : program (κ.read z.prog) = z.prog := by
  cases h
  obtain ⟨ν, _ | ⟨rid, g⟩⟩ := x
  · exact congrArg program (κ.read_of (P := program (κ.order false 0)) (a := none) (if_neg fun c => c.2.2 rfl))
  · exact congrArg program (κ.read_of (κ.reads_second rid (t := 0) (by decide)))
theorem Key.serves : κ.picker.Serves κ.profile := by
  obtain ⟨-, a, b, c, d, -⟩ := realized_met κ
  refine ⟨a, b, c, fun x z h => ?_⟩
  obtain ⟨a, y, -, e, b, c⟩ := d x z h
  exact ⟨a, (if_pos (κ.read_parse h)).trans_ne (Option.some_ne_none _), e ▸ b, e ▸ c⟩
/-- **The premises on design, picker and profile hold together** among nine holders. The design deals soundly, and on each program
of the profile a picker gives the order that one address of the program names. The sizes of rings are in `realized_met`. -/
theorem picked : let D := κ.design; let X := κ.profile
    D.Ok ∧ D.Sound ∧ ∃ π : D.Picker, π.Serves X ∧ ∀ x z, X.parse x = some z → π.get z.prog = some (κ.read z.prog) :=
  ⟨κ.design_ok, Proof.deals _ _ κ.design_ok, κ.picker, κ.serves, fun _ _ h => if_pos (κ.read_parse h)⟩

theorem last_lt (b : Bool) (rid) : (program (κ.order b rid)).last < 2 ^ 26 := by
  have height : (program (κ.order b rid)).height ≤ few := Finset.sup_le fun _ _ => List.length_replicate.le
  have depth : (program (κ.order b rid)).depth = 2 * Fintype.card (In 4096 Cols) + 72 := rfl
  rw [card_in] at depth
  rw [SeedEngine.Setting.Program.last_eq_closing rfl]
  unfold SeedEngine.Setting.Program.closing
  rw [few_eq] at height
  split_ifs <;> omega
theorem node_le (b : Bool) (rid) : (program (κ.order b rid)).nodeChance ≤ 1 / 2 ^ 220 := by
  have least := (realized_met κ).2.2.2.2.2.1
  have card : Fintype.card κ.design.setting.Rg ≤ 3 := by
    let code : SeedEngine.Ring3 Bool Empty → Option Bool | .two => none | .odd m => some m | .more r => r.elim
    refine (Fintype.card_le_of_injective code fun a c h => ?_).trans_eq (by decide)
    rcases a with _ | _ | ⟨⟨⟩⟩ <;> rcases c with _ | _ | ⟨⟨⟩⟩ <;> simp_all [code]
  unfold SeedEngine.Setting.Program.nodeChance
  refine (sum_le_card_nsmul _ _ ((few : ℝ≥0∞) * (15 / (q ^ 11 : ℕ))) fun c _ => ?_).trans ?_
  · rw [show ((program (κ.order b rid)).blocks c).length = few from List.length_replicate]
    gcongr
    exact least c (mem_univ _)
  · rw [card_univ, nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 card) _).trans ?_
    rw [few_eq, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_pow,
      ENNReal.toReal_one]
    norm_num
/-- **The bound is small for counts that let all holders pass.** A batch has under `2²⁶` rounds, so nine holders need under `2³⁰`
steps, and the coin of a level meets a node with chance at most `2⁻²²⁰`. With up to `2¹⁰⁰` steps the bound and the distance are under
`2⁻¹²⁰`. -/
theorem bound_small : let D := κ.design; let X := κ.profile
    (∀ x z, X.parse x = some z → 9 * (z.prog.last + 2) < 2 ^ 30 ∧ z.prog.nodeChance ≤ 1 / 2 ^ 220) ∧
    ∀ c : Counts, c.hashes ≤ 2 ^ 127 → c.steps ≤ 2 ^ 100 → c.salts ≤ 2 ^ 128 → c.tests ≤ 2 ^ 80 → c.names ≤ 2 ^ 64 →
      c.Capped X ∧ bound X c (q ^ 11) 1 < 1 / 2 ^ 120 ∧
      ∀ (h : D.Sound) (α : Type) (E : Prog D.setting.Call (Call.Ans _) α), c.Bound E →
        statDist ((real X).law E) ((κ.picker.world h X (sampler tools)).law E) < 1 / 2 ^ 120 := by
  refine ⟨fun x z h => ?_, fun c hashes steps salts tests names => ?_⟩
  · cases h
    have := last_lt κ x.2.isSome ((x.2.map Prod.fst).getD 0)
    exact ⟨by dsimp only; omega, node_le ..⟩
  · obtain ⟨-, -, -, -, -, -, paired, rings, -⟩ := realized_met κ
    have calls : c.calls κ.design.setting = c.hashes + 3252 * c.steps :=
      congrArg (c.hashes + · * c.steps) (by decide : 2 + (Fintype.card (Fin 9) + 1) * SeedEngine.parts 25 = 3252)
    have cap : c.Capped κ.profile := ⟨by omega, names, tests, salts, (by decide : 10 ≤ 2 ^ 32)⟩
    exact ⟨cap, SeedEngine.Proof.whole_paired paired rings cap, fun h α E b =>
      Proof.atSize _ _ h _ κ.design_ok _ κ.serves _ paired rings α E c b cap _ (.inr rfl)⟩
end ExactSeeds.Prep.Witness
