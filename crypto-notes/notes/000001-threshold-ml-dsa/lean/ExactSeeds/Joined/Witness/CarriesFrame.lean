import ExactSeeds.Prep.Witness.Full
import ExactSeeds.Proof.RoundsViewsOutput
import SeedEngine.Statement.Honest
import SeedEngine.Proof.HonestFigures
/-! # Orders for one attempt among nine holders, on circuits of small size

The first order makes a kept part, a fresh part and a gate. The second carries the kept part of the first batch. -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Carry
open Classical Finset Function Common
open Prep Prep.Design Prep.Witness Batch
open Prep.Witness.Full (room circuit columns paired)
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)
open ExactSeeds.Witness (layouts)
open scoped ENNReal

/-- The request on new parts, and the request with a new fresh part and an attempt on kept part 0 of another batch. -/
def request (second : Bool) : BatchReq 9 := ⟨univ, none, if second then 0 else 1, 1, 1, [((if second then 1 else 0, 0), (0, 0))]⟩
variable (κ : Key)
def plain (second : Bool) (rid : Digest) : (Full.design κ).Order :=
  ⟨request second, fun d => d.2, fun _ => Fin.castLEEmb (by decide : 4 ≤ 9), fun _ => (4 : Fin 9), fun _ => rid,
    (room κ).frame fun _ _ => False⟩
def order (second : Bool) (rid : Digest) : (Full.design κ).Order := (room κ).framed (plain κ second rid)
/-- Each input gives a request. A carried wire comes from the output that its address names. -/
def profile : (Full.design κ).setting.Profile :=
  { Full.profile κ with
    parse := fun x => let y := order κ x.2.isSome ((x.2.map Prod.fst).getD 0)
      some ⟨program y, x.1, fun _ c => ((x.2.map Prod.snd).getD 0, ((address y c).map (·.tag)).getD (.gate 0))⟩ }
theorem order_ok (b : Bool) (rid : Digest) : (order κ b rid).Ok where
  hides := ExactSeeds.Proof.rank9
  fits := by
    have a (P) : made (request b) P ≤ 1 := by cases b <;> cases P <;> decide
    have c (P) : (layouts P).slots * made (request b) P ≤ 26 * 1 := Nat.mul_le_mul (by cases P <;> decide) (a P)
    refine ⟨fun s => ?_, (by decide : 1536 * 1 ≤ 49161), fun P => (a P).trans (by decide : 1 ≤ 49161)⟩
    cases s with
    | nonce =>
      have k : (order κ b rid).r.kept ≤ 1 ∧ (order κ b rid).r.fresh ≤ 1 := ⟨a .kept, a .fresh⟩
      exact (Nat.add_le_add_right (if_pos ⟨k.1.trans (by decide), k.2.trans (by decide)⟩).le 9).trans (show _ ≤ 49161 by omega)
    | round => exact (by decide : 1536 * 1 + 9 ≤ 49161)
    | digit u =>
      have := c u.1
      exact show (1112 * ((layouts u.1).slots * made (request b) u.1) + 999) / 1000 + 50 + 9 ≤ 49161 by omega
    | mask P =>
      have := c P
      exact show (layouts P).slots * made (request b) P + 9 ≤ 49161 by omega
  once k := by
    change (Protocol.partsOf (request b) k).Nodup
    cases b <;> cases k <;> decide
theorem shape (b : Bool) (rid : Digest) : (program (order κ b rid)).Shape (profile κ) := by
  refine (room κ).framed_shape (fun p hp => ?_) (fun _ d => (d.2.trans_eq (rfl : 4 = (4 : Fin 9).val)).ne ∘ congrArg Fin.val) rfl rfl
    (fun j => (numbers_le (plain κ b rid) (order_ok κ b rid).fits.1 (c := 2) (by convert columns j using 2; congr)).trans
      (show 11 * (49161 / 9 * 2) + 49161 * 4 ≤ 2 ^ 20 by decide))
    (by decide : 0 < 9) ((Nat.add_le_add_left ((circuit κ).small.2 _) _).trans_lt
      (by decide : 384 * 49161 + Fintype.card (Fin 9) * SeedEngine.parts 28 + 39057356 < 8 ^ 9))
  cases List.mem_singleton.1 hp
  exact ⟨Nat.succ_pos _, Nat.succ_pos _⟩
theorem separates (b : Bool) (rid : Digest) : (program (order κ b rid)).Separates := Room.framed_separates _ _
theorem linked (b : Bool) (rid : Digest) : (program (order κ b rid)).Linked :=
  ⟨(0 : Fin 9), mem_filter.2 ⟨mem_univ _, .inr (⟨0, Nat.succ_pos _⟩, 0), by
    rw [owner, if_pos (show 0 < 1536 * (order κ b rid).r.gates from (by decide : 0 < 1536 * 1))]
    rfl⟩⟩
theorem last_eq (b : Bool) (rid : Digest) : (program (order κ b rid)).last = 151 := by
  have : (program (order κ b rid)).height = 9 := sup_const (univ_nonempty_iff.2 ⟨.two⟩) 9
  rw [Setting.Program.last_eq_closing rfl, Setting.Program.closing, this]
  rfl
theorem rings : (Full.design κ).setting.Rings 256 (profile κ).used := ⟨.inl rfl, fun r => r.elim⟩
theorem node_le (b : Bool) (rid : Digest) : (program (order κ b rid)).nodeChance ≤ 1 / 2 ^ 240 := by
  have least := SeedEngine.Proof.least_paired (paired κ) (rings κ)
  have card : Fintype.card (Full.design κ).setting.Rg ≤ 3 := by
    let code : SeedEngine.Ring3 Bool Empty → Option Bool | .two => none | .odd m => some m | .more r => r.elim
    refine (Fintype.card_le_of_injective code fun a c h => ?_).trans_eq (by decide)
    rcases a with _ | _ | ⟨⟨⟩⟩ <;> rcases c with _ | _ | ⟨⟨⟩⟩ <;> simp_all [code]
  unfold Setting.Program.nodeChance
  refine (sum_le_card_nsmul _ _ (((9 : ℕ) : ℝ≥0∞) * (15 / (q ^ 11 : ℕ))) fun c _ => ?_).trans ?_
  · rw [show ((program (order κ b rid)).blocks c).length = 9 from List.length_replicate]
    gcongr
    exact least c (mem_univ _)
  · rw [card_univ, nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 card) _).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_pow,
      ENNReal.toReal_one]
    norm_num

/-- The order that a program names: the second one if the program carries its first coefficient. -/
def read (P : (Full.design κ).setting.Program) : (Full.design κ).Order :=
  let a := P.reads .large (⟨0, Nat.succ_pos _⟩, 0)
  order κ a.isSome ((a.map (·.rid)).getD 0)
def picker : (Full.design κ).Picker where
  get P := if program (read κ P) = P then some (read κ P) else none
  ok P y e := by
    split_ifs at e with h
    cases e
    exact ⟨order_ok .., h⟩
theorem read_first : read κ (program (order κ false 0)) = order κ false 0 := by
  have : (program (order κ false 0)).reads .large (⟨0, Nat.succ_pos _⟩, 0) = none := if_neg fun ⟨_, _, ne⟩ => ne rfl
  simp only [read, this]
  rfl
theorem read_second (rid) : read κ (program (order κ true rid)) = order κ true rid := by
  have : (program (order κ true rid)).reads .large (⟨0, Nat.succ_pos _⟩, 0) = address (order κ true rid) (⟨0, Nat.succ_pos _⟩, 0) :=
    if_pos ⟨rfl, Nat.one_pos, Nat.one_ne_zero⟩
  simp only [read, this]
  rfl
theorem picker_first : (picker κ).get (program (order κ false 0)) = some (order κ false 0) :=
  (if_pos (congrArg program (read_first κ))).trans (congrArg some (read_first κ))
theorem picker_second (rid) : (picker κ).get (program (order κ true rid)) = some (order κ true rid) :=
  (if_pos (congrArg program (read_second κ rid))).trans (congrArg some (read_second κ rid))
/-- The address of a coefficient of the kept part. -/
theorem source_eq (rid : Digest) (c : Fin 49161 × Fin 1280) (hi : c.1.val = 0) (u : Fin 768) (hu : u.val = c.2.val) :
    ((address (order κ true rid) c).map (·.tag)).getD (.gate 0) = (.part false c.1 u : Out 49161) := by
  obtain ⟨i, t⟩ := c
  obtain rfl : i = 0 := Fin.ext hi
  have ht : t.val < 768 := hu ▸ u.2
  have : address (order κ true rid) (0, t) =
      some ⟨rid, .part false 0 ⟨t % 768, Nat.mod_lt _ (by decide)⟩, (Full.design κ).base.base, ∅⟩ := by
    simp only [address, ht, if_true, decide_eq_false ht.not_ge]
    rfl
  rw [this]
  exact congrArg (Out.part false 0) (Fin.ext ((Nat.mod_eq_of_lt ht).trans hu.symm))
/-- The attempt of each request gives output but for `7 · 2⁻⁷⁰`. -/
theorem gives (b : Bool) : mean (openings (Full.design κ).batch (request b))
    (fun o => ind (¬ o.Gives (Full.design κ).batch 0 (request b) .low 0)) ≤ 7 / 2 ^ 70 := by
  let G := (Full.design κ).batch
  have sound : G.Sound := ExactSeeds.Witness.onCodes_sound 4 (by decide : 2 ≤ 3) (by decide) ..
  have h := (ExactSeeds.Proof.roundsOutput 9 G ⟨κ.A, 0, request b, 0, fun _ _ => none, 0⟩ 1 sound
    (show Names 0 (request b) 1 by cases b <;> intro k <;> cases k <;> decide) ⟨?_, fun u => ?_⟩).1
  · rw [mean_ind]
    exact le_trans (MeasureTheory.measure_mono (t := {o : Opened | ¬ o.UpTo G 0 (request b) 1})
      fun o ho up => ho (up .low 0 Nat.one_pos)) h
  · refine .inr ⟨(1151, 456), by simp, ?_⟩
    cases b <;> simp [G, request]
  · refine .inr ⟨(1112, 50), by simp, ?_⟩
    have : min 1 (made (request b) u.1) = made (request b) u.1 := min_eq_right (by cases b <;> cases u.1 <;> decide)
    change 1112 * ((layouts u.1).slots * min 1 (made (request b) u.1)) + 1000 * 50 ≤
      1000 * ((1112 * ((layouts u.1).slots * made (request b) u.1) + 999) / 1000 + 50)
    rw [this]
    omega
end ExactSeeds.Joined.Witness.Carry
