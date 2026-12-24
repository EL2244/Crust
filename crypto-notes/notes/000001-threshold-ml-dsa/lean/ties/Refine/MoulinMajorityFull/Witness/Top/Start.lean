import Refine.MoulinMajorityFull.Proof.ClaimCombinedTop
import Refine.MoulinMajorityFull.Proof.ClaimPops
import Refine.MoulinMajorityFull.Proof.ClaimStopValues
import Refine.MoulinMajorityFull.Proof.ClaimStopsBesideInv
import Refine.MoulinMajorityFull.Proof.PartyRefTop
import Refine.MoulinMajorityFull.Witness.Top.Lower
import Refine.MoulinMajorityFull.Witness.Top.Prem
/-! # A start on the translated Signer shows a handle with a chance above 0

The kit and the outside class are those of Witness.Top.Spec. The attacker starter registers a committee of three
parties, starts the process of party 1's host, approves a key generation there and starts it. Its output says whether
the start showed a handle, and does not read the first message. start_shows says that the play ends unbroken with that
output with a chance above 0, so the tests of World.Passes let a run begin. The play ends at this first call of the
run.

start_shows takes two premises: the code keeps step with the game beside it, and each play of that game without a stop
shows a handle. Witness.Top.StartKeeps and StartLive prove them, for words of 64 bits and a cap of at least 2 calls.
The rest is the bound on stops, which lies below 1 at these counts. -/
open MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common MeasureTheory
open scoped ENNReal
open Aeneas.Std (Usize UScalarTy)

/-- Party 1 of big, which is honest. Parties are numbered from 0. -/
def jB1 : Party big := ⟨1, by decide⟩
/-- Party 2 of big, which is honest. -/
def jB2 : Party big := ⟨2, by decide⟩
/-- The first three bytes of the committee: its threshold, its number of parties, and 65 plus the id of its parameter set. -/
def hdrB : Bytes := [big.threshold 0, (big.members 0).card, Up.most (big.params 0) + 65].map (.ofNat 256)
/-- The committee as bytes: the first three bytes, 1,568 bytes of value 1 as the corrupt party's key, the two honest host
keys, and a label and title of 96 zero bytes. -/
def committeeB (pk : Party big → Bytes) : Bytes := hdrB ++ (List.replicate 1568 1 ++ (pk jB1 ++ (pk jB2 ++ List.replicate 96 0)))
/-- The source does not fail, the disk tells truly whether a name is free, and a write stores nothing. -/
def calmB : Fault := ⟨false, false, false, false⟩
/-- The task of a key generation on all three parties of the committee with the hash y, as bytes. -/
def keyTask (y : Dig) : Bytes := encode (Asked.parts ⟨1, 0, List.ofFn y, [1, 2, 3], none, none, none, none⟩)
/-- The attacker's output: a certificate with an empty signature, on the byte 1 if the start showed a handle and else on
no bytes. It serves as a flag alone. -/
def mark (z : Shown) : Named big :=
  .inr (.inl (if ∃ r m, z = .started (some r) m then [1] else [], noSig))
/-- The attacker. It registers the committee, asks for its hash, starts the process of party 1's host, approves a key
generation and starts it. -/
def starter : Attacker big (Named big) := fun pk =>
  .ask (.committee 0 (committeeB pk)) fun _ =>
  .ask (.fn (.hash (encode (label "cohort" :: [committeeB pk])))) fun y =>
  .ask (.spawn jB1 (committeeB pk) (List.replicate 64 0) 0 calmB) fun _ =>
  .ask (.ask jB1 .approveKey calmB 0) fun _ =>
  .ask (.ask jB1 (.start (keyTask y)) calmB 0) fun z => .ret (mark z)
/-- The output says that the start showed a handle. -/
def Shows (a : Named big) : Prop := a = .inr (.inl ([1], noSig))

theorem starter_sends : Common.Sends Move.isOra starter 4 := by
  intro pk
  simp only [starter]
  exact ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra],
    fun _ => ⟨by simp [Move.isOra], fun _ => trivial⟩⟩⟩⟩⟩

set_option exponentiation.threshold 600 in
theorem keyClash_kitB : keyClash kitB ≤ 1 / 2 ^ 256 := by
  unfold keyClash
  have e : {p : Dig × Dig | (kitB.K.gen p.1).1 = (kitB.K.gen p.2).1} = {p | p.1 = p.2} := by
    ext p
    show List.ofFn p.1 ++ List.replicate 1504 0 = List.ofFn p.2 ++ List.replicate 1504 0 ↔ p.1 = p.2
    rw [List.append_cancel_right_eq, List.ofFn_inj]
  rw [e]
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have hc : Fintype.card {p : Dig × Dig | p.1 = p.2} = Fintype.card Dig :=
    Fintype.card_congr ⟨fun p => p.1.1, fun d => ⟨(d, d), rfl⟩, fun ⟨⟨a, b⟩, h⟩ => by
      simp only [Set.mem_setOf_eq] at h; subst h; rfl, fun _ => rfl⟩
  rw [hc, Fintype.card_prod, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hD : (Fintype.card Dig : ℝ) = 2 ^ 512 := by
    rw [show Fintype.card Dig = 256 ^ 64 by simp [Dig]]; push_cast; norm_num
  push_cast
  rw [hD]
  have h2 : (2 : ℝ) ^ 256 ≤ 2 ^ 512 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [div_self_mul_self', one_div] <;> first | exact inv_anti₀ (by positivity) h2 | skip
  all_goals (try field_simp); all_goals (try nlinarith [h2])

theorem caps_four : Caps kitB (sent 4) := by
  refine ⟨by simp [big], by simp [big], by simp [big], by simp [big], by simp [sent], by simp [kitB], ?_,
    by show kem2.fail ≤ _; rw [kem2_fail]; positivity, kem2_clash⟩
  calc #{h | kitB.host h = h} ≤ #(univ : Finset (Party big)) := card_le_card (filter_subset _ _)
    _ ≤ 2 ^ 20 := by rw [card_univ, Fintype.card_fin]; show (3 : ℕ) ≤ 2 ^ 20; norm_num

theorem reach_four : Reach kitB 4 := by
  simp only [Reach, sent, big]
  norm_num

theorem good_kitB (hw : System.Platform.numBits = 64) (r : Rest) (d : Drawn) : RefTop.partyGood (Tables.of kitB r d) := by
  intro s
  show (List.ofFn s ++ List.replicate 1504 0).length ≤ Usize.max
  rw [List.length_append, List.length_ofFn, List.length_replicate]
  simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]

theorem finEnd_calls' : ∀ (a : Named big) (s : St big), Law.Calls (fun _ => true) (finEnd a s) 0 := by
  intro a s
  rcases a with a | a | a
  · cases a <;> exact trivial
  · exact trivial
  · exact trivial

theorem starter_calls (pk : Party big → Bytes) : Law.Calls Move.isOra (starter pk) 1 := by
  simp only [starter]
  exact ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra], fun _ => ⟨by simp [Move.isOra],
    fun _ => ⟨by simp [Move.isOra], fun _ => trivial⟩⟩⟩⟩⟩

abbrev sideB (N : ℕ) := besideFed kitB (relayPlain kitB N (finEnd (G := big))) outEnd (lost 0)

def FedLive (N : ℕ) (r : Rest) (d : Drawn) : Prop :=
  ((sideB N).play kitB (Tables.of kitB r d) starter).toOuterMeasure {e | e.2.2 = false ∧ ¬ Shows e.1} = 0

/-- The chance, over the drawn tables and the play, that starter on the translated Signer ends unbroken with an output
that meets Shows. N caps the calls of a process, and r is the rest of the tables. The mean over the tables is taken
from below. -/
def startChance (N : ℕ) (r : Rest) : ℝ≥0∞ :=
  ∫⁻ d, (play kitB N (signerProgram (G := big) extOf) (Tables.of kitB r d) starter).toOuterMeasure
    {e | e.2.broke = false ∧ Shows e.1} ∂Drawn.dist

theorem low_at (N : ℕ) (r : Rest) (hKP : Keeps kitB N (signerProgram (G := big) extOf) r 4 (sideB N) (fun _ _ _ => False))
    (d : Drawn) : ((sideB N).play kitB (Tables.of kitB r d) starter).toOuterMeasure {e | e.2.2 = false ∧ Shows e.1} ≤
      (play kitB N (signerProgram (G := big) extOf) (Tables.of kitB r d) starter).toOuterMeasure
        {e | e.2.broke = false ∧ Shows e.1} := by
  obtain ⟨Rel, h0, h1, h2, -⟩ := hKP d
  exact lower_at (M := 4) Rel h0 h1 h2 (fun a _ => Shows a) (fun a _ => Shows a) (fun _ _ _ _ _ _ h => h) starter
    starter_sends

theorem split_at (N : ℕ) (r : Rest) (d : Drawn) (hfl : FedLive N r d) :
    1 ≤ ((sideB N).play kitB (Tables.of kitB r d) starter).toOuterMeasure {e | e.2.2 = false ∧ Shows e.1} +
      ((sideB N).play kitB (Tables.of kitB r d) starter).toOuterMeasure {e | e.2.2 = true} := by
  set μ := ((sideB N).play kitB (Tables.of kitB r d) starter).toOuterMeasure
  have hu : Set.univ ⊆ ({e : Named big × (sideB N).σ × Bool | e.2.2 = false ∧ Shows e.1} ∪
      {e : Named big × (sideB N).σ × Bool | e.2.2 = false ∧ ¬ Shows e.1}) ∪ {e : Named big × (sideB N).σ × Bool | e.2.2 = true} := by
    intro e _
    by_cases hs : e.2.2 = true
    · exact .inr hs
    · by_cases hS : Shows e.1
      · exact .inl (.inl ⟨by simpa using hs, hS⟩)
      · exact .inl (.inr ⟨by simpa using hs, hS⟩)
  calc (1 : ℝ≥0∞) = μ Set.univ := ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).symm
    _ ≤ μ (({e | e.2.2 = false ∧ Shows e.1} ∪ {e | e.2.2 = false ∧ ¬ Shows e.1}) ∪ {e | e.2.2 = true}) := measure_mono hu
    _ ≤ μ ({e | e.2.2 = false ∧ Shows e.1} ∪ {e | e.2.2 = false ∧ ¬ Shows e.1}) + μ {e | e.2.2 = true} :=
        measure_union_le _ _
    _ ≤ μ {e | e.2.2 = false ∧ Shows e.1} + μ {e | e.2.2 = false ∧ ¬ Shows e.1} + μ {e | e.2.2 = true} := by
        gcongr; exact measure_union_le _ _
    _ = μ {e | e.2.2 = false ∧ Shows e.1} + μ {e | e.2.2 = true} := by rw [hfl, add_zero]

set_option exponentiation.threshold 1100 in
set_option maxHeartbeats 1000000 in
theorem stops_num : stops (Gains.counted 1) 4 + clashes kitB < 1 := by
  have h := counted_atS kitB 4 0 (by norm_num) caps_four reach_four (keyClash_kitB.trans (by norm_num))
  rw [pow_zero] at h
  refine lt_of_le_of_lt h ?_
  simp only [zpow_neg]
  norm_num

theorem stops_bound (N : ℕ) (r : Rest) :
    upperE (fun d => ((besideProg kitB (relayPlain kitB N finEnd) outEnd (lost 0)).toFed.play kitB (Tables.of kitB r d)
      starter).toOuterMeasure {e | e.2.2 = true}) ≤ ENNReal.ofReal (stops (Gains.counted 1) 4 + clashes kitB) :=
  stop_boundSC kitB (besideProg kitB (relayPlain kitB N finEnd) outEnd (lost 0))
    (besideProg_sourcedCountedI kitB kitB_ok N finEnd finEnd_calls' outEnd (lost 0)
      (threePops kitB kitB_ok N finEnd outEnd (lost 0) _))
    r starter (Gains.counted 1) 4 ((Hop.tools.meets _ _ _ _ _).1 starter 1 starter_calls) starter_sends

theorem stops_lt (N : ℕ) (r : Rest) :
    upperE (fun d => ((sideB N).play kitB (Tables.of kitB r d) starter).toOuterMeasure {e | e.2.2 = true}) < 1 := by
  have e : sideB N = (besideProg kitB (relayPlain kitB N finEnd) outEnd (lost 0)).toFed := rfl
  rw [e]
  have h1 : ENNReal.ofReal (stops (Gains.counted 1) 4 + clashes kitB) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 stops_num
  exact lt_of_le_of_lt (stops_bound N r) h1

theorem start_shows (N : ℕ) (r : Rest)
    (hKP : Keeps kitB N (signerProgram (G := big) extOf) r 4 (sideB N) (fun _ _ _ => False)) (hfl : ∀ d, FedLive N r d) :
    0 < startChance N r := by
  obtain ⟨u, hum, hfu, hu1⟩ : ∃ u : Drawn → ℝ≥0∞, Measurable u ∧
      (fun d => ((sideB N).play kitB (Tables.of kitB r d) starter).toOuterMeasure {e | e.2.2 = true}) ≤ u ∧
      ∫⁻ d, u d ∂Drawn.dist < 1 := by
    have hlt := stops_lt N r
    unfold upperE at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨u, hum, hfu, h⟩ := hlt
    exact ⟨u, hum, hfu, h⟩
  have hpt : ∀ d, 1 - u d ≤ (play kitB N (signerProgram (G := big) extOf) (Tables.of kitB r d) starter).toOuterMeasure
      {e | e.2.broke = false ∧ Shows e.1} := fun d => by
    refine le_trans ?_ (low_at N r hKP d)
    refine tsub_le_iff_right.2 ((split_at N r d (hfl d)).trans ?_)
    gcongr
    exact hfu d
  have hint : 1 - ∫⁻ d, u d ∂Drawn.dist ≤ ∫⁻ d, (1 - u d) ∂Drawn.dist := by
    refine tsub_le_iff_right.2 ?_
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Drawn.dist := by simp only [lintegral_const, one_mul, Drawn.dist]; exact measure_univ.symm
      _ ≤ ∫⁻ d, ((1 - u d) + u d) ∂Drawn.dist := lintegral_mono fun d => le_tsub_add
      _ = ∫⁻ d, (1 - u d) ∂Drawn.dist + ∫⁻ d, u d ∂Drawn.dist := lintegral_add_right _ hum
  calc (0 : ℝ≥0∞) < 1 - ∫⁻ d, u d ∂Drawn.dist := tsub_pos_of_lt hu1
    _ ≤ ∫⁻ d, (1 - u d) ∂Drawn.dist := hint
    _ ≤ startChance N r := lintegral_mono hpt

end Refine.MoulinMajorityFull.TopWitness
