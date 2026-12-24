import SeedEngine.Specified.Witness.CipherSizedPrices

/-! # The price of the cipher by blocks: where the figures stop

The first part is arithmetic at stated lengths, counted as in the cost scripts and rounded down. No setting with these lengths is shown.
The second part shows what the instances
at size lack, and that no premise limits a part that is not long. -/
noncomputable section
namespace SeedEngine.Specified.Witness

namespace Cipher
set_option exponentiation.threshold 600

/-- **Control: the figures fail with the three labels of the specification,** where the entries of all 25 owners count. The window at 42 attempts costs between `2⁻⁹³` and `2⁻⁹²`. First batches of
Nunatak, split by use, pass `2⁻⁹²` at 32 attempts and `2⁻⁸⁸` at 128. The written prices of four rows for mean batches pass their figures as one stream. -/
theorem three_parts : (1 / 2 ^ 93 < namePrice [capQ 134400, capQ 200104, capQ 1000] ∧ namePrice [capQ 134400, capQ 200105, capQ 1000] < 1 / 2 ^ 92) ∧
    (1 / 2 ^ 92 < namePrice [capQ 173248, capQ 226126, capQ 151] ∧ 1 / 2 ^ 88 < namePrice [capQ 692992, capQ 849721, capQ 151]) ∧
    1 / 2 ^ 32 < batchesPrice (10 * 2 ^ 64 / 49) 191947 ∧ 1 / 2 ^ 32 < batchesPrice (10 * 2 ^ 64 / 109) 261137 ∧
    1 / 2 ^ 33 < batchesPrice (10 * 2 ^ 64 / 109) 192530 ∧ 1 / 2 ^ 30 < batchesPrice (10 * 2 ^ 64 / 197) 741415 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [namePrice, capQ, batchesPrice]

/-- **Control: totals at the seed that reads most break figures.** As one stream, first batches of Nunatak pass `2⁻⁹²` and `2⁻⁸⁸`. The row for mean batches of Nunatak at 32 attempts
fails at 143,300 blocks, 0.4% over its total at this seed, and the row for local tests with the binary top fails at its total. With 1% more blocks than its row, one stream with the hash left alone passes `2⁻⁹¹`. -/
theorem largest_seed : 1 / 2 ^ 92 < namePrice [capQ 279443, capQ 0, capQ 0] ∧ 1 / 2 ^ 88 < namePrice [capQ 1088546, capQ 0, capQ 0] ∧
    1 / 2 ^ 32 < batchesPrice (10 * 2 ^ 64 / 49) 143300 ∧ 1 / 2 ^ 32 < batchesPrice (10 * 2 ^ 64 / 109) 214103 ∧
    1 / 2 ^ 91 < namePrice [capQ 368145, capQ 0, capQ 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [namePrice, capQ, batchesPrice]

/-- **Control: the figures over `2⁶⁴` signatures fail if batches fail.** At `2⁶⁴` names of first batches the price passes `2⁻³⁰` for the window, `2⁻²⁹` for Nunatak at 32 attempts and `2⁻²⁵`
at 128, as one stream at its row and by use at the seed that reads most. With a request of its own for each of 13 parties the row for `2⁻³²` passes `2⁻²⁹`, at a count of names over `2⁶⁴`. -/
theorem failed_batches : 1 / 2 ^ 30 < 2 ^ 64 * namePrice [capQ 69888, capQ 148324, capQ 0] ∧
    (1 / 2 ^ 29 < 2 ^ 64 * namePrice [capQ 259000, capQ 0, capQ 0] ∧ 1 / 2 ^ 29 < 2 ^ 64 * namePrice [capQ 105664, capQ 173627, capQ 151]) ∧
    (1 / 2 ^ 25 < 2 ^ 64 * namePrice [capQ 1006000, capQ 0, capQ 0] ∧ 1 / 2 ^ 25 < 2 ^ 64 * namePrice [capQ 422656, capQ 665739, capQ 151]) ∧
    1 / 2 ^ 29 < batchesPrice (13 * (10 * 2 ^ 64 / 49)) 129100 := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> norm_num [namePrice, capQ, batchesPrice]
end Cipher

namespace Size
open Finset Function Classical Common Setting SeedEngine.Witness
open GyreHelped.Links (Key)

/-- **Among 25 holders with twelve corrupt at most one seed is hidden,** where each figure prices two. -/
theorem one_hidden (C : Finset (G among25).Sets) (h : ∀ U ∈ C, (G among25).corrupt ⊆ U.1) : #C ≤ 1 := by
  refine card_le_one.2 fun U hU V hV => Subtype.ext ?_
  have c : #(G among25).corrupt = 12 := by decide
  have u : #U.1 = 12 := U.2
  have v : #V.1 = 12 := V.2
  rw [← eq_of_subset_of_card_le (h U hU) (by omega), ← eq_of_subset_of_card_le (h V hV) (by omega)]

/-- **The streams of the instances are short, and the caps with three parts are padded.** A stream has `2¹⁵` main blocks, and three of them hold fewer than the shortest row. The program fills at most
960, 37,890 and 2,130 cells of four to a block, and each cap adds room for the up to 43,710 cells of the whole table. -/
theorem caps_padded (Z) [Fact (Z.N ≤ 31)] (pick) : blockCount = 193 * 2 ^ 15 ∧ 3 * 2 ^ 15 < 129100 ∧
    (∀ k, (front Z pick k).length ≤ ![960, 37890, 2130] k) ∧ (rest (seedCode Z).kind).length ≤ 43710 ∧
    ∀ k, ![960, 37890, 2130] k + 43710 ≤ 4 * mainBlocks k := by
  refine ⟨by decide, by decide, length_front' Z pick, ?_, fun k => by fin_cases k <;> decide⟩
  have b := length_rest (seedCode Z).kind
  have c := tallies Z
  rw [← Coded.tally_eq, ← Coded.tally_eq, ← Coded.tally_eq] at b
  omega

/-- **Among 25 holders the fourth part holds more bits than all blocks under the three caps.** -/
theorem fourth_long : 128 * (462 + 4412 + 846) < Fintype.card (Bits (seedCode among25).kind) := by
  let f : Fin 25 × Fin 66 × (Fin 256 ⊕ Fin 256) → Bits (seedCode among25).kind := fun x =>
    ⟨.inr (.inl (.inr (.inr (.inr (.inr (.inl ⟨x.1, x.2.1, x.2.2⟩)))))), ⟨0, Nat.succ_pos _⟩, ⟨0, bits_pos _⟩⟩
  have inj : Injective f := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    have := congrArg Sigma.fst h
    simp only [f] at this
    cases this
    rfl
  refine lt_of_lt_of_le ?_ (Fintype.card_le_of_injective f inj)
  simp

variable (Z : SeedEngine.Witness.Sizes) [few : Fact (Z.N ≤ 31)]

/-- All entries stand in the fourth part. -/
def inFourth : Bits (seedCode Z).kind ↪ (Fin 3 × (Fin blockCount × Fin 4) × Fin 32) ⊕ Bits (seedCode Z).kind := ⟨Sum.inr, Sum.inr_injective⟩

/-- Streams whose programs read the fourth part alone. -/
@[reducible] def allFourth : Streaming (hashing Z) where
  Key := Key
  Other := Bool
  reach := (fourth Z).reachAt
  Plain := (fourth Z).PlainAt
  plain := (fourth Z).streaming.plain
  plain' := (fourth Z).streaming.plain'
  read P
    | .seed _ _ => readAt (seedCode Z) (rawBits Z) (inFourth Z)
    | u => (fourth Z).streaming.read P u
  seeds := (fourth Z).streaming.seeds
  Shown := Seen Z
  shown P
    | .seed _ _ => fun t => .inl fun i => leading (refusedIn (seedCode Z) (rawBits Z) (inFourth Z) t i)
    | u => (fourth Z).streaming.shown P u

theorem allFourth_reads (X) : (allFourth Z).long.Reads X (1 / 2 ^ 263) 1 := by
  refine ⟨by positivity, fun x y h u => ?_, .inl rfl⟩
  have old := (tested_reads Z (fun _ => true) X).near x y h u
  cases u with
  | seed n U => exact near_any ((readAt_near ..).trans (tallies_cost Z))
  | _ => exact near_any old

theorem allFourth_timed (X) : (allFourth Z).Timed X (1 / 2 ^ 263) 1 := by
  refine ⟨fun x y h u => ?_, .inl rfl⟩
  have old := (tested_timed Z (fun _ => true) X).near x y h u
  cases u with
  | seed n U => exact leak_any ((Proof.coded _ _ _ (Seen Z) _ _ fun m : (seedCode Z).Marks => .inl fun i => leading (m i)).trans
      ((readAt_timed ..).trans (tallies_cost Z)))
  | _ => exact leak_any old

variable (P : Setup.Setting) (enc : Key → Equiv.Perm Block) (F₀ : Key → (b : (fourParts Z P).B) → PartOf Z Digest b.1.2 b.2)

/-- The form with AES and a fourth part for these streams. -/
def freeForm : Form (allFourth Z) P where
  π := fourParts Z P
  Y₀ b := PartOf Z Digest b.1.2 b.2
  F₀ := F₀
  gen b := widen Z enc b.1.2 b.2
  long b := LongPart Z b.1.2 b.2
  Blk := Block
  κ := Key
  enc := enc
  counter := ⟨fun _ => blockCount, fun _ => counters, fun l => blocksIn Z _ _ l.2⟩
  parts := 4
  blocks := blockCount
  seeds := (fourForm Z P enc F₀).seeds
  count := (fourForm Z P enc F₀).count
  len _ := le_rfl
  plain := (fourForm Z P enc F₀).plain
  cipher := (fourForm Z P enc F₀).cipher

omit few in
theorem stop_capped {I V : Type} [Fintype I] [Fintype V] : (Probe.stop : Probe I V).Capped 0 0 := by
  unfold Probe.Capped
  rw [filter_false_of_mem fun t _ => by simp [Probe.asked]]
  simp

/-- Rules that ask for no block. -/
def freeRules : (freeForm Z P enc F₀).Rules := ⟨fun _ => .stop, fun _ => 0, 0⟩

theorem free_cost (b) : (freeRules Z P enc F₀).cost b = 0 := by
  unfold Probes.cost
  split_ifs
  · show ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) / 2 / _ + (0 : ℝ) = 0
    rw [Nat.cast_zero, zero_mul, zero_div, zero_div, add_zero]
  · rfl

theorem free_spares (X) : (freeForm Z P enc F₀).SparesFor X (freeRules Z P enc F₀) (fun _ => 0) (fun _ => 0) := by
  have plain (o n l) (h : ∀ i, ¬ (freeForm Z P enc F₀).long ((freeForm Z P enc F₀).π.part (n, l) i)) (a a')
      (k : (freeForm Z P enc F₀).AlikeFor (freeRules Z P enc F₀) o (n, l) a a') : a = a' :=
    ((freeForm Z P enc F₀).π.join (n, l)).symm.injective (funext fun i => (dif_neg (h i)).mp (k i))
  refine ⟨fun l => ?_, fun x y _ n u a a' k => ?_, ?_, fun x y _ n r U => ?_, fun n U x => ?_⟩
  · exact stop_capped
  · cases u with
    | seed r U =>
      have e : a.2.2 = a'.2.2 := funext fun i => by
        obtain rfl : (0 : Fin 1) = i := Subsingleton.elim ..
        exact (dif_neg id).mp (k (0 : Fin 4))
      have s (w) (b : (Fin 3 → Blocks) × (Fin 1 → Extra Z)) (i) : stringsAt (seedCode Z) (rawBits Z) (inFourth Z) (w, b) i =
          fun s => finFunctionFinEquiv fun β => b.2 default ⟨i, s, β⟩ := rfl
      refine ⟨Subsingleton.elim (α := Fin 0 → _) .., fun w => ⟨congrArg (seedCode Z).e (funext fun i => ?_), congrArg Sum.inl (funext fun i => ?_)⟩⟩
      · rw [s w a.2, s w a'.2, e]
      · rw [refusedIn, refusedIn, s w a.2, s w a'.2, e]
    | _ =>
      obtain rfl := plain _ n _ (fun _ => id) a a' k
      exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rintro n ⟨a, _ | _⟩ b b' - <;> exact Subsingleton.elim (α := Fin 0 → _) ..
  · exact (sum_eq_zero fun i _ => free_cost Z P enc F₀ _).le
  · exact (sum_eq_zero fun i _ => free_cost Z P enc F₀ _).le

/-- **No premise limits the fourth part.** With all entries there, all premises at size hold with three long parts under each seed and a price of zero for each name. So a price in a form
with a fourth part shows where the form puts its entries, and the term for the function on parts carries the rest. -/
theorem free_fourth (sel : (G Z).Name → Fin Z.N → Bool) (h : P.Ok) :
    Met (allFourth Z) P (chosen Z sel) (matchings Z) sizes caps (2 ^ 126) (2 ^ 120) ∧
    (freeForm Z P enc F₀).SparesFor (chosen Z sel) (freeRules Z P enc F₀) (fun _ => 0) (fun _ => 0) ∧ (freeForm Z P enc F₀).blocks = 6324224 ∧
    ∀ x r U (i : Fin 3), (freeForm Z P enc F₀).long ((freeForm Z P enc F₀).π.part (x, .inl (.seed r U)) i.succ) :=
  let o := met Z (fun _ => true) _ (tested_reads Z (fun _ => true) _) (tested_timed Z (fun _ => true) _) (fun _ => Nat.zero_le _) h
  ⟨⟨h, ⟨ok Z, chosen_ok Z sel, o.premises.one, SeedEngine.Proof.least_paired (paired Z) ⟨.inl rfl, fun r => r.elim⟩, .inl rfl, allFourth_reads Z _,
    allFourth_timed Z _, chosen_suffices Z sel, (fourth Z).most fun _ => Nat.zero_le _, mem_singleton_self _⟩,
    o.within, o.paired, o.numbers, o.refused, o.capped, o.types⟩, free_spares .., rfl, fun _ _ _ _ => trivial⟩
end Size

end SeedEngine.Specified.Witness
