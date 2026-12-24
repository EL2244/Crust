import ExactSeeds.Prep.Witness.Full
import ExactSeeds.Prep.Proof.Passes
import ExactSeeds.Proof.RoundsViewsOutput
/-! # Witness: a batch of 32 attempts among nine holders passes inside the bound, and gives output -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Full
open Classical Finset Design
open Batch hiding Counts
open Common hiding shown
open SeedEngine.Setting (Counts Call real bound sampler)
open SeedEngine.Witness (Digest)
open scoped ENNReal BigOperators

variable (κ : Key)
/-- The order that a program names. It is the second one if the program carries its first coefficient, with the name in the
address of this coefficient. -/
def read (P : (design κ).setting.Program) : (design κ).Order :=
  let a := P.reads .large (⟨0, Nat.succ_pos _⟩, 0)
  order κ a.isSome ((a.map (·.rid)).getD 0)
def picker : (design κ).Picker where
  get P := if program (read κ P) = P then some (read κ P) else none
  ok P y e := by
    split_ifs at e with h
    cases e
    exact ⟨order_ok .., h⟩
theorem no_reads (rid s c) : (program (order κ false rid)).reads s c = none := by
  refine if_neg fun ⟨_, lt, ne⟩ => ne ?_
  change (if _ then ((request false).attempts.getD c.1 default).1.1 else ((request false).attempts.getD c.1 default).2.1) = 0
  rw [List.getD_eq_getElem _ _ (show c.1.val < (request false).attempts.length from lt)]
  simp [request]
theorem read_order (b rid) (h : b = false → rid = 0) : read κ (program (order κ b rid)) = order κ b rid := by
  cases b
  · simp only [read, no_reads, h rfl]
    rfl
  · have : (program (order κ true rid)).reads .large (⟨0, Nat.succ_pos _⟩, 0) = address (order κ true rid) (⟨0, Nat.succ_pos _⟩, 0) :=
      if_pos ⟨rfl, (by decide : 0 < 32), Nat.one_ne_zero⟩
    simp only [read, this]
    rfl
theorem rings : (design κ).setting.Rings 256 (profile κ).used := ⟨.inl rfl, fun r => r.elim⟩
theorem get_order (b rid) (h : b = false → rid = 0) : (picker κ).get (program (order κ b rid)) = some (order κ b rid) :=
  (if_pos (congrArg program (read_order κ b rid h))).trans (congrArg some (read_order κ b rid h))
theorem serves : (picker κ).Serves (profile κ) := by
  refine ⟨(by decide : 2 ≤ 10), ⟨.two, mem_univ _⟩, Subset.rfl, fun x z h => ?_⟩
  cases h
  refine ⟨(SeedEngine.Witness.Pair.card_fields (S := (design κ).setting) _ _ fun _ _ => rfl).trans_eq
    (congrArg (· + 1) (Fintype.card_fin 9)), (get_order κ _ _ ?_).trans_ne (Option.some_ne_none _), shape .., separates _ _ _⟩
  cases x.2 <;> simp
theorem least : ∀ c ∈ (profile κ).used, q ^ 11 ≤ SeedEngine.residues ((design κ).setting.ring c).Λ :=
  SeedEngine.Proof.least_paired (paired κ) (rings κ)
/-- **The premises of the claims on the engine hold for batches of 32 attempts,** among nine holders, for each matrix and each corrupt
set within a set of four. The program has at most 11,446,700 nodes and 39,057,356 products. Each batch has 151 rounds before
Verdict: 141 of the program, nine levels of the check and one more. The program is shown to exist and is not written. The header of
`Witness.Full` lists the limits of the profile and of the frame. -/
theorem realized_met : let D := design κ; let X := profile κ
    D.Ok ∧ D.Sound ∧ (picker κ).Serves X ∧ (∀ c ∈ X.used, q ^ 11 ≤ SeedEngine.residues (D.setting.ring c).Λ) ∧
    D.setting.Paired 256 ∧ D.setting.Rings 256 X.used ∧ Fintype.card D.base.H = 9 ∧ D.base.f = 4 ∧ D.base.corrupt = κ.C ∧
    D.A = κ.A ∧ D.batch.slots = ExactSeeds.design ∧ (Fintype.card D.Node ≤ 11446700 ∧ ∀ r, ∑ x, (D.prods r x).length ≤ 39057356) ∧
    ∀ x z, X.parse x = some z → z.prog.depth = 141 ∧ z.prog.last = 151 :=
  ⟨design_ok κ, Proof.deals _ _ (design_ok κ), serves κ, least κ, paired κ, rings κ, Fintype.card_fin 9, rfl, rfl, rfl, rfl,
    (circuit κ).small, fun x z h => by cases h; exact ⟨rfl, last_eq ..⟩⟩
/-- **What the profile holds.** Each list of salts names a program with 32 attempts on new parts and 32 gates. With the name of its
batch, it also names a program whose attempt `a` carries kept part `a`, at the addresses that the first program gives its outputs.
The profile holds no other request. -/
theorem profile_holds (salt : Fin 9 → Digest) (rid g : Digest) : ∃ z z' y y', (profile κ).parse (salt, none) = some z ∧
    (profile κ).parse (salt, some (rid, g)) = some z' ∧ (picker κ).get z.prog = some y ∧ (picker κ).get z'.prog = some y' ∧
    (y.r.attempts = (List.range 32).map (fun i => ((0, i), (0, i))) ∧ y.r.kept = 32 ∧ y.r.fresh = 32 ∧ y.r.gates = 32) ∧
    (y'.r.attempts = (List.range 32).map (fun i => ((1, i), (0, i))) ∧ y'.r.fresh = 32) ∧ z.prog.Linked ∧ z'.prog.Linked ∧
    ∀ c : Fin 49161 × Fin 1280, c.1.val < 32 → c.2.val < 768 → ∃ a u, z'.prog.reads .large c = some a ∧
      z'.source .large c = (g, a.tag) ∧ z.prog.out .large a.tag = some u ∧
      u.tag.map (fun b => ⟨rid, b, u.wire.slot, u.knows⟩) = some a := by
  refine ⟨_, _, _, _, rfl, rfl, get_order κ false 0 fun _ => rfl, get_order κ true rid nofun, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
    linked .., linked .., fun ⟨i, t⟩ hi ht => ?_⟩
  have p : (order κ true rid).r.attempts.getD i default = ((1, i.val), (0, i.val)) := by
    rw [List.getD_eq_getElem _ _ (show i.val < (order κ true rid).r.attempts.length from hi)]
    exact List.getElem_map _ |>.trans (by simp)
  have e : address (order κ true rid) (i, t) = some ⟨rid, .part false i ⟨t % 768, Nat.mod_lt _ (by decide)⟩, (0 : Fin 1), ∅⟩ := by
    simp only [address, p, show t.val < 768 from ht, if_true, decide_eq_false (show t.val < 768 from ht).not_ge]
    exact dif_pos i.2
  have c : Carries (order κ true rid) (i, t) := ⟨hi, by simp only [p, show t.val < 768 from ht, if_true]; exact Nat.one_ne_zero⟩
  refine ⟨_, _, (if_pos ⟨rfl, c⟩).trans e, Prod.ext rfl (congrArg (fun a : Option (design κ).setting.Address =>
    ((a.map SeedEngine.Setting.Address.tag).getD (Out.gate 0) : Out 49161)) e), congrArg (Option.map _) (if_pos hi),
    congrArg (fun s => some (⟨rid, _, s, ∅⟩ : (design κ).setting.Address)) (Subsingleton.elim (α := Fin 1) _ _)⟩

/-- **The bound is small.** Digests have 512 bits, MACs 256, and the rings of the check at least `q¹¹` residues. With up to `2¹²⁷` calls
of the hash, `2¹⁰⁰` steps, `2¹²⁸` salts, `2⁸⁰` tests and `2⁶⁴` names, the bound of the engine and the distance to the preparation under the
written sampler are below `2⁻¹²⁰`. The environments run the two programs of the profile only. -/
theorem bound_small (c : Counts) (hashes : c.hashes ≤ 2 ^ 127) (steps : c.steps ≤ 2 ^ 100) (salts : c.salts ≤ 2 ^ 128)
    (tests : c.tests ≤ 2 ^ 80) (names : c.names ≤ 2 ^ 64) : let D := design κ; let X := profile κ
    c.Capped X ∧ bound X c (q ^ 11) 1 < 1 / 2 ^ 120 ∧
    ∀ (h : D.Sound) (α : Type) (E : Prog D.setting.Call (Call.Ans _) α), c.Bound E →
      statDist ((real X).law E) (((picker κ).world h X (sampler tools)).law E) < 1 / 2 ^ 120 := by
  have calls : c.calls (design κ).setting = c.hashes + 4062 * c.steps :=
    congrArg (c.hashes + · * c.steps) (by decide : 2 + (Fintype.card (Fin 9) + 1) * SeedEngine.parts 28 = 4062)
  have cap : c.Capped (profile κ) := ⟨by omega, names, tests, salts, (by decide : 10 ≤ 2 ^ 32)⟩
  exact ⟨cap, SeedEngine.Proof.whole_paired (paired κ) (rings κ) cap, fun h α E b =>
    Proof.atSize _ _ h _ (design_ok κ) _ (serves κ) _ (paired κ) (rings κ) α E c b cap _ (.inr rfl)⟩

theorem node_le (b rid) : (program (order κ b rid)).nodeChance ≤ 1 / 2 ^ 240 := by
  have card : Fintype.card (design κ).setting.Rg ≤ 3 := by
    let code : SeedEngine.Ring3 Bool Empty → Option Bool | .two => none | .odd m => some m | .more r => r.elim
    refine (Fintype.card_le_of_injective code fun a c h => ?_).trans_eq (by decide)
    rcases a with _ | _ | ⟨⟨⟩⟩ <;> rcases c with _ | _ | ⟨⟨⟩⟩ <;> simp_all [code]
  unfold SeedEngine.Setting.Program.nodeChance
  refine (sum_le_card_nsmul _ _ (((9 : ℕ) : ℝ≥0∞) * (15 / (q ^ 11 : ℕ))) fun c _ => ?_).trans ?_
  · rw [show ((program (order κ b rid)).blocks c).length = 9 from List.length_replicate]
    gcongr
    exact least κ c (mem_univ _)
  · rw [card_univ, nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 card) _).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_pow,
      ENNReal.toReal_one]
    norm_num
/-- The honest environment for the first request, with any known streams and salts of corrupt holders. -/
def plan (known : (design κ).setting.Table) (salt : Fin 9 → Digest) : (design κ).setting.Plan where
  prog := program (order κ false 0)
  known := known
  lasting _ _ := none
  priv _ := ()
  salt := salt
  name ν := (ν, none)
  source _ c := (0, ((address (order κ false 0) c).map (·.tag)).getD (.gate 0))
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := (Fintype.equivFin (design κ).setting.Msg m : ℕ)
  lead := (0 : Fin 9)
theorem plan_fits (known salt) : (plan κ known salt).Fits (profile κ) where
  parse _ _ := rfl
  fresh := no_reads κ 0
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := by
    have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
        some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
    dsimp only [profile, plan]
    exact key m
/-- **The counts of lines suffice.** The first request has the counts of the row for 32 attempts. Under uniform openings, all new parts
and all 32 attempts of either request give output but for a chance of `7 · 2⁻⁷⁰`. -/
theorem gives (b : Bool) : let G := (design κ).batch
    (G.lines (request false) = 47601 ∧ ∀ s, G.digits (request false) (.low, s) = 976 ∧ G.digits (request false) (.kept, s) = 655 ∧
      G.digits (request false) (.fresh, s) = 584) ∧ made (request b) .low = 32 ∧
    (openings G (request b)).toOuterMeasure {o | ¬ ∀ P, ∀ i < made (request b) P, o.Gives G 0 (request b) P i} ≤ 7 / 2 ^ 70 := by
  intro G
  refine ⟨⟨by simp [G, request], fun _ =>
    ⟨(by decide : (1112 * (26 * 32) + 999) / 1000 + 50 = 976), (by decide : (1112 * (17 * 32) + 999) / 1000 + 50 = 655),
      (by decide : (1112 * (15 * 32) + 999) / 1000 + 50 = 584)⟩⟩, rfl, ?_⟩
  have sound : G.Sound := ExactSeeds.Witness.onCodes_sound 4 (by decide : 2 ≤ 3) (by decide) ..
  have h := (ExactSeeds.Proof.roundsOutput 9 G ⟨κ.A, 0, request b, 0, fun _ _ => none, 0⟩ 32 sound
    (show Names 0 (request b) 32 by cases b <;> intro k <;> cases k <;> decide) ⟨?_, fun u => ?_⟩).1
  · refine le_trans (MeasureTheory.measure_mono (t := {o : Opened | ¬ o.UpTo G 0 (request b) 32})
      fun o ho up => ho fun P i hi => up P i (lt_min ?_ hi)) h
    exact hi.trans_le (by cases b <;> cases P <;> decide)
  · refine .inr ⟨(1151, 456), by simp, ?_⟩
    cases b <;> simp [G, request]
  · refine .inr ⟨(1112, 50), by simp, ?_⟩
    have : min 32 (made (request b) u.1) = made (request b) u.1 := min_eq_right (by cases b <;> cases u.1 <;> decide)
    change 1112 * ((ExactSeeds.Witness.layouts u.1).slots * min 32 (made (request b) u.1)) + 1000 * 50 ≤
      1000 * ((1112 * ((ExactSeeds.Witness.layouts u.1).slots * made (request b) u.1) + 999) / 1000 + 50)
    rw [this]
    omega
/-- **An honest batch passes inside the bound, and gives output.** The honest environment for 32 attempts on new parts keeps to counts
within the caps. All holders outside the corrupt set get a result whose public values say that all parts and attempts give output,
but for a chance of `2⁻⁶⁷`, on the engine and over the preparation. The counts put tests at 5,557,158 for this batch, so by them the
cap of `2⁸⁰` tests holds `2⁵⁷` batches, fewer than `2⁶⁴` signatures take. `Witness.Tests` counts 18. -/
theorem outputs_met (known salt) (h : (design κ).Sound) : let p := plan κ known salt; let X := profile κ; let π := picker κ
    let fails (x : (design κ).setting.Dg × (design κ).setting.Replies × ((design κ).setting.H → Option (design κ).setting.Result)) :=
      ind (¬ ∀ j, p.Honest j → ∃ out ∈ x.2.2 j, ∀ P, ∀ i < 32, π.reading.gives p.prog out.shown P i)
    p.Fits X ∧ (∀ j, p.Honest j ↔ j ∉ κ.C) ∧ (counted p).Bound (p.run X) ∧ (counted p).Capped X ∧ (counted p).steps ≤ 2 ^ 23 ∧
    mean ((real X).law (p.run X)) fails ≤ 1 / 2 ^ 67 ∧ mean ((π.world h X (sampler tools)).law (p.run X)) fails ≤ 1 / 2 ^ 67 := by
  intro p X π fails
  have one : 1 ≤ q ^ 11 := Nat.one_le_pow _ _ (by decide)
  have small : (counted p).steps ≤ 2 ^ 23 := by
    have las : Fintype.card ((s : (design κ).setting.S) × (design κ).setting.Las s) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim⟩
    have nine : Fintype.card (design κ).setting.H = 9 := Fintype.card_fin 9
    have parts : SeedEngine.parts (design κ).setting.deep = 406 := (by decide : SeedEngine.parts 28 = 406)
    simp only [counted, las, nine, parts, show p.prog.last = 151 from last_eq κ false 0]
    decide
  obtain ⟨cap, lt, -⟩ := bound_small κ (counted p) (small.trans (by norm_num)) (small.trans (by norm_num))
    (small.trans (by norm_num)) (small.trans (by norm_num)) (by decide : 1 ≤ 2 ^ 64)
  have req : π.reading.req p.prog = request false := congrArg (Option.elim · _ Order.r) (get_order κ false 0 fun _ => rfl)
  obtain ⟨real, ideal⟩ := Proof.outputs _ _ h _ (design_ok κ) _ (serves κ) _ one (least κ) p (plan_fits ..) rfl
    fun g => ∀ P, ∀ i < 32, g P i
  rw [req] at real ideal
  have short : mean (openings (design κ).batch (request false))
      (fun o => ind (¬ ∀ P, ∀ i < 32, o.Gives (design κ).batch 0 (request false) P i)) ≤ 7 / 2 ^ 70 := by
    refine le_trans (le_of_eq ?_) (gives κ false).2.2
    rw [← mean_ind]
    refine congrArg (mean _) (funext fun o => congrArg (fun x => ind (¬ x)) (propext (forall_congr' fun P => ?_)))
    cases P <;> rfl
  have two := add_le_add (node_le κ false 0) short
  have sum : (1 : ℝ≥0∞) / 2 ^ 240 + 7 / 2 ^ 70 + .ofReal (1 / 2 ^ 120) ≤ 1 / 2 ^ 67 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num
  exact ⟨plan_fits .., fun j => and_iff_right (mem_univ _),
    (Proof.passes _ _ h _ (design_ok κ) _ (serves κ) _ one (least κ) p (plan_fits ..) rfl).1, cap, small,
    real.trans (two.trans (le_self_add.trans sum)),
    (ideal _ (.inr rfl)).trans ((add_le_add two (ENNReal.ofReal_le_ofReal lt.le)).trans sum)⟩
end ExactSeeds.Prep.Witness.Full
