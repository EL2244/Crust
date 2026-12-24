import ExactSeeds.Prep.Statement.Dealers
import ExactSeeds.Prep.Witness.Levels
import ExactSeeds.Prep.Witness.Frame
import ExactSeeds.Witness.BatchDealing
import SeedEngine.Witness.ProgramPaired
import SeedEngine.Witness.ProgramPlainOk
/-! # A design among nine holders with four corrupt

The setting has the moduli `q` and 1021 at the sizes of the engine's figures, the code is the circulant one among nine holders, and
the sortings are those of the design. A first request makes two kept parts, a fresh part and two gates, and runs one attempt. A
second request carries the other kept part into an attempt with a new fresh part. The straight-line program is the table of
indicators, with more than `2^37,306,369` places in 37,306,440 rounds, where the design has 92 to 155 rounds. The check takes
18,653,185 levels of eight, which follow the logarithm of the number of rows. -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Function Batch Lines Design
open Common (Mat q)
open SeedEngine (Setting Sets)
open SeedEngine.Witness (Sizes Digest)
open scoped BigOperators

/-- The columns of the code. -/
abbrev Cols := Option (Fin 1) × ZMod 9
/-- A bound on the number of rows. -/
@[irreducible] def levels : ℕ := Nat.card (Place 4096 Cols (Proof.Table.Cell 4096 Cols)) + 2936
/-- The number of bits that dealers may enter. -/
theorem card_in : Fintype.card (In 4096 Cols) = 18653184 := by
  have : Fintype.card Stock = 11 := (Fintype.card_congr (proxy_equiv% Stock)).symm.trans (by decide)
  simp only [Fintype.card_prod, Fintype.card_fin, this]
  decide
/-- The number of levels. -/
@[irreducible] def few : ℕ := 18653184 + 1
theorem few_eq : few = 18653184 + 1 := by unfold few; rfl
theorem few_room : few ≤ levels ∧ levels < 8 ^ few := by
  rw [few_eq]
  unfold levels
  exact room 4096 Cols 18653184 2936 card_in (by decide) (by decide) (by decide)
/-- A corrupt set within a set of four, and a matrix. -/
structure Key where (C : Finset (Fin 9)) (plus : Sets (Fin 9) 4) (within : C ⊆ plus.1) (A : Mat)
variable (κ : Key)
@[reducible] def Key.sizes : Sizes := ⟨9, 4, by decide, by decide, by decide, κ.C, κ.plus, κ.within⟩
/-- The setting with trees of 25 layers. A name holds the salts, and for the second request the name and the last digest of the
first batch. -/
@[reducible] def Key.base : Setting :=
  { SeedEngine.Witness.Paired.G κ.sizes with
    deep := 25, top := few, Name := (Fin 9 → Digest) × Option (Digest × Digest), A := Fin levels, B := Unit
    left := inferInstance, right := inferInstance }
/-- The design before its straight-line program. A kept part takes 1,010 lines, a fresh part 700, and a slot two for each digit. -/
@[reducible] def Key.bare : Design 9 where
  base := κ.base
  chosen := ⟨κ.plus⟩
  large := true
  small := false
  toQ := ZMod.ringEquivCongr rfl
  toP := ZMod.ringEquivCongr rfl
  A := κ.A
  M := 9
  k := 3
  n := 4096
  ι := Cols
  Node := Empty
  E := code9.E
  chain := ExactSeeds.Witness.chain9
  takes := ExactSeeds.Witness.firstPart 9 1
  lay := ExactSeeds.Witness.layouts
  lines r := 1010 * r.kept + 700 * r.fresh
  digits r u := 2 * ((ExactSeeds.Witness.layouts u.1).slots * made r u.1)
  times := Proof.Table.schedule 0
  round := Empty.elim
  prods _ := Empty.elim
  lin _ := Empty.elim
  opens _ _ := ⟨0, 0⟩
  gives _ _ := ⟨0, 0⟩
@[reducible] def Key.design : Design 9 := Proof.Table.tabled κ.bare
instance : κ.design.setting.Chosen := ⟨κ.plus⟩
instance : (SeedEngine.Witness.Paired.G κ.sizes).Chosen := ⟨κ.plus⟩

theorem Key.setting_ok : κ.design.setting.Ok :=
  let h := SeedEngine.Witness.Paired.ok κ.sizes
  ⟨h.one, h.within, h.field, h.char, h.order, h.pointE, h.slotE, h.pointQ, h.slotQ, h.free, h.sizes⟩
theorem Key.paired : κ.design.setting.Paired 256 :=
  let h := SeedEngine.Witness.Paired.paired κ.sizes
  ⟨h.two, h.odd, h.star, h.digest, h.mac⟩
/-- **The premises on a design can be met.** -/
theorem Key.design_ok : κ.design.Ok where
  setting := κ.setting_ok
  rows i := (ExactSeeds.Witness.chain9_forms i).1
  unit _ := @ExactSeeds.Witness.circulant_part 9 1 _ _ _ _ _ (_)
  most := ⟨(by decide : 2 ≤ 3), (by decide : 3 ≤ 6), fun i => ⟨(ExactSeeds.Witness.chain9_forms i).2.1.trans_lt (by decide : 4 < 2 ^ 3),
    (ExactSeeds.Witness.chain9_forms i).2.2⟩⟩
  cover := ExactSeeds.Witness.layouts_cover
  times := (Proof.Table.schedule_ok _).1
  computes := Proof.Table.tabled_computes _

theorem Key.roomy : Roomy κ.design := by
  have nums : Fintype.card κ.design.setting.Num = 827392 :=
    (card_num _).trans (by decide : 11 * (4096 * Fintype.card Cols) + 4096 * 4 = 827392)
  have rows : Fintype.card κ.design.setting.Line ≤ levels := by
    unfold levels
    exact (SeedEngine.Witness.card_line _).trans (Nat.add_le_add Nat.card_eq_fintype_card.ge
      (by decide : Fintype.card Empty + (2 + Fintype.card (Fin 9) * (SeedEngine.parts 25 + 1)) ≤ 2936))
  refine ⟨κ.setting_ok, (by decide : 2 * 4 + 1 ≤ Fintype.card (Fin 9)), Proof.Table.schedule_ok _, Proof.Table.tabled_round _, fun _ x => ?_,
    nums.trans_le (by decide), ?_, rows.trans_lt few_room.2, rows.trans_eq (Fintype.card_fin _).symm⟩
  · change (Proof.Table.Cell.prods x).length ≤ 1
    unfold Proof.Table.Cell.prods
    split
    exacts [le_rfl, Nat.zero_le _]
  · rw [card_leaf, nums]
    let m := SeedEngine.Witness.both.modulus
    exact (by decide : 827392 * 23 + (∑ b : Bool, (m b).sums * (m b).nbits + ∑ b : Bool, (m b).sums * (m b).kbits) ≤ 2 ^ 25)

/-! ## Orders and a profile -/

/-- The first request, and the second, which carries kept part 1 of another batch. -/
def request : Bool → BatchReq 9
  | false => ⟨univ, none, 2, 1, 2, [((0, 0), (0, 0))]⟩
  | true => ⟨univ, none, 0, 1, 1, [((1, 1), (0, 0))]⟩
/-- Holder `i` deals entry `i` of each vector, holders 0 to 3 lead each place of a gate, and holder 4 is the further sender. -/
def Key.order (second : Bool) (rid : Digest) : κ.design.Order :=
  framed κ.roomy ⟨request second, fun d => d.2, fun _ => Fin.castLEEmb (by decide : 4 ≤ 9), fun _ => (4 : Fin 9), fun _ => rid,
    frame κ.roomy fun _ _ => False⟩
/-- Each name gives a request. A carried wire comes from the output that its address names. -/
def Key.profile : κ.design.setting.Profile where
  parse x := let y := κ.order x.2.isSome ((x.2.map Prod.fst).getD 0)
    some ⟨program y, x.1, fun _ c => ((x.2.map Prod.snd).getD 0, ((address y c).map (·.tag)).getD (.gate 0))⟩
  read _ _ i := if h : i < Fintype.card κ.design.setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := univ
  width := 10

theorem request_fits (b : Bool) : let r := request b
    (1010 * r.kept + 700 * r.fresh + 9 ≤ 4096 ∧ 1536 * r.attempts.length + 9 ≤ 4096 ∧ 1536 * r.gates ≤ 4096) ∧
    ∀ P, let J := (ExactSeeds.Witness.layouts P).slots
      2 * (J * made r P) + 9 ≤ 4096 ∧ J * made r P + 9 ≤ 4096 ∧ made r P ≤ 4096 := by
  cases b <;> exact ⟨by decide, fun P => by cases P <;> decide⟩
/-- **The premises on an order can be met.** -/
theorem Key.order_ok (b : Bool) (rid : Digest) : (κ.order b rid).Ok where
  hides := ExactSeeds.Proof.rank9
  fits := by
    obtain ⟨⟨h₁, h₂, h₃⟩, h⟩ := request_fits b
    refine ⟨fun s => ?_, h₃, fun P => (h P).2.2⟩
    cases s
    exacts [h₁, h₂, (h _).1, (h _).2.1]
  once k := by cases b <;> cases k <;> first | exact List.nodup_singleton _ | exact List.nodup_nil
theorem Key.shape (b : Bool) (rid : Digest) : (program (κ.order b rid)).Shape κ.profile := by
  refine framed_shape κ.roomy (fun p hp => ?_) (fun _ d => (d.2.trans_eq (rfl : 4 = (4 : Fin 9).val)).ne ∘ congrArg Fin.val) rfl rfl
  cases b <;> cases List.mem_singleton.1 hp <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- **The premises of the claim on the engine can be met,** among nine holders, for each matrix and each corrupt set within a set
of four, at the sizes with two moduli and with `k = q¹¹`. -/
theorem realized_met : let D := κ.design; let X := κ.profile
    D.Ok ∧ 2 ≤ X.width ∧ X.used.Nonempty ∧ X.rowed ⊆ X.used ∧
    (∀ x z, X.parse x = some z → #z.fields ≤ X.width ∧
      ∃ y : D.Order, y.Ok ∧ z.prog = program y ∧ (program y).Shape X ∧ (program y).Separates) ∧
    (∀ c ∈ X.used, q ^ 11 ≤ SeedEngine.residues (D.setting.ring c).Λ) ∧
    D.setting.Paired 256 ∧ D.setting.Rings 256 X.used ∧ Fintype.card D.base.H = 9 ∧ D.base.f = 4 ∧ D.base.corrupt = κ.C ∧
    D.A = κ.A ∧ D.batch.slots = design := by
  have rings : κ.design.setting.Rings 256 κ.profile.used := ⟨.inl rfl, fun r => r.elim⟩
  refine ⟨κ.design_ok, (by decide : 2 ≤ 10), ⟨.two, mem_univ _⟩, Subset.rfl, fun x z h => ?_,
    SeedEngine.Proof.least_paired κ.paired rings, κ.paired, rings, Fintype.card_fin 9, rfl, rfl, rfl, rfl⟩
  cases h
  exact ⟨(SeedEngine.Witness.Pair.card_fields (S := κ.design.setting) _ _ fun _ _ => rfl).trans_eq
    (congrArg (· + 1) (Fintype.card_fin 9)), _, κ.order_ok _ _, rfl, κ.shape _ _, framed_separates _ _⟩
theorem Key.address_second (rid : Digest) {t : Fin 1280} (ht : t.val < 768) : address (κ.order true rid) (0, t) =
    some ⟨rid, .part false 1 ⟨t % 768, Nat.mod_lt _ (by decide)⟩, (0 : Fin 1), ∅⟩ := by
  simp only [address, ht, if_true, decide_eq_false ht.not_ge]
  rfl
theorem Key.reads_second (rid : Digest) {t : Fin 1280} (ht : t.val < 768) : (program (κ.order true rid)).reads .large (0, t) =
    some ⟨rid, .part false 1 ⟨t % 768, Nat.mod_lt _ (by decide)⟩, (0 : Fin 1), ∅⟩ :=
  (if_pos ⟨rfl, Nat.one_pos, by rw [if_pos ht]; exact Nat.one_ne_zero⟩).trans (κ.address_second rid ht)
/-- **What the profile holds.** Each list of salts names a program with an attempt, two new kept parts, a new fresh part and two
gates. With the name of its batch, it also names a program that carries the 768 coefficients of the second kept part, at the
addresses that the first program gives them. -/
theorem profile_holds (salt : Fin 9 → Digest) (rid g : Digest) : ∃ z z' y y', κ.profile.parse (salt, none) = some z ∧
    κ.profile.parse (salt, some (rid, g)) = some z' ∧ z.prog = program y ∧ z'.prog = program y' ∧
    (y.r.attempts = [((0, 0), (0, 0))] ∧ y.r.kept = 2 ∧ y.r.fresh = 1 ∧ y.r.gates = 2) ∧ z.prog.Linked ∧ z'.prog.Linked ∧
    ∀ t : Fin 1280, t.val < 768 → ∃ a u, z'.prog.reads .large (0, t) = some a ∧ z'.source .large (0, t) = (g, a.tag) ∧
      z.prog.out .large a.tag = some u ∧ u.tag.map (fun b => ⟨rid, b, u.wire.slot, u.knows⟩) = some a := by
  have linked (b rid) : (program (κ.order b rid)).Linked :=
    ⟨(0 : Fin 9), mem_filter.2 ⟨mem_univ _, .inr (0, 0), if_pos (by cases b <;> decide : 0 < 1536 * (request b).gates)⟩⟩
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, linked _ _, linked _ _, fun t ht => ?_⟩
  have e := κ.address_second rid ht
  refine ⟨_, _, κ.reads_second rid ht, Prod.ext rfl
    (congrArg (fun a : Option κ.design.setting.Address => ((a.map Setting.Address.tag).getD (Out.gate 0) : Out 4096)) e), 
    congrArg (Option.map _) (if_pos (by decide : 1 < 2)),
    congrArg (fun s => some (⟨rid, _, s, ∅⟩ : κ.design.setting.Address)) (Subsingleton.elim (α := Fin 1) _ _)⟩
open ExactSeeds.Proof.Batch ExactSeeds.Witness in
/-- With enough lines there is a run with true ties in which all parts are filled. -/
theorem all_fill {N : ℕ} {G : Batch.Program N} (hG : G.Sound) (k : G.k = 8191) (A : Mat) (r : BatchReq N)
    (lines : 768 * r.kept + 512 * r.fresh ≤ G.lines r) (digits : ∀ u, (G.lay u.1).slots * made r u.1 ≤ G.digits r u) :
    ∃ x : Run G, x.A = A ∧ x.b = 0 ∧ x.r = r ∧ (∀ F, x.True F) ∧ ∀ P, ∀ i < made r P, x.opened.Fills G r P i := by
  let s : Start G := ⟨A, 0, r, 0, fun _ _ => none, fun _ _ _ => 0⟩
  let ξ : Residues := ⟨fun _ => 1048576, 0, fun _ _ => 100, 0, 0, 0⟩
  obtain ⟨T, hT⟩ := exists_true hG s ξ
  refine ⟨⟨s, ξ, T⟩, rfl, rfl, rfl, hT, fun P i hi => ?_⟩
  rw [opened_eq hG hT]
  have top (l) (hl : l < G.lines r) : (openedBy s ξ).top l ≠ 0 := by
    show topOf G r ξ.nonce l ≠ 0
    rw [topOf, if_pos hl, k]
    show window 8191 1048576 ≠ 0
    decide +kernel
  have digit (u l) (hl : l < G.digits r u) : (openedBy s ξ).digit u l ≠ none := by
    show shownOf G r ξ.digit u l ≠ none
    rw [shownOf, if_pos hl]
    show Lines.shown u.bits ((100 : Fp).val + 3) ≠ none
    rw [Lines.shown, if_neg (by decide +kernel)]
    exact Option.some_ne_none _
  refine ⟨hi, fun e j hj => ?_, fun h t ht => ?_⟩
  · rw [digitAt, if_pos ⟨hi, hj⟩, pick_all (digit _) ((Nat.add_lt_add_left hj _).trans_le
      ((Nat.mul_succ ..).symm.le.trans ((Nat.mul_le_mul_left _ hi).trans (digits (P, e)))))]
    exact Option.some_ne_none _
  · have : first r P i + t < G.lines r := by
      cases P <;> simp only [first, made, Part.width, Part.height, reduceCtorEq, if_true, if_false, ne_eq, not_true] at * <;> omega
    rw [lineAt, if_pos ⟨hi, ht⟩, pick_all top this]
    exact Option.some_ne_none _
/-- **The lines suffice.** For each of the two requests there is a run with true ties in which all new parts and the attempt give
output. -/
theorem request_gives (b : Bool) : ∃ x : Run κ.design.batch, x.A = κ.A ∧ x.b = 0 ∧ x.r = request b ∧ (∀ F, x.True F) ∧
    ∀ P, ∀ i < made (request b) P, x.opened.Gives κ.design.batch 0 (request b) P i := by
  obtain ⟨x, h₁, h₂, h₃, h₄, fills⟩ := all_fill (G := κ.design.batch)
    (ExactSeeds.Witness.onCodes_sound 4 (by decide : 2 ≤ 3) (by decide) ..) rfl κ.A (request b)
    (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 768 ≤ 1010)) (Nat.mul_le_mul_right _ (by decide : 512 ≤ 700)))
    fun _ => Nat.le_mul_of_pos_left _ two_pos
  refine ⟨x, h₁, h₂, h₃, h₄, fun P i hi => ⟨fills P i hi, fun e => ?_⟩⟩
  subst e
  cases b <;> cases Nat.lt_one_iff.1 hi
  exacts [⟨fun _ => fills .kept 0 (by decide : 0 < 2), fun _ => fills .fresh 0 Nat.one_pos⟩,
    ⟨nofun, fun _ => fills .fresh 0 Nat.one_pos⟩]
end ExactSeeds.Prep.Witness
