import ExactSeeds.Prep.Witness.MixedMet
/-! # Designs on each circulant code, on the written program

This is `Witness.MixedBase` and `Witness.MixedOrder`, whose headers list the limits, for each circulant code among 9 to 25 holders. Trees have 20 layers, the check has nine levels,
and weights come from two vectors of `2¹⁵` entries. The bounds on sizes are those of the largest code. -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Function Batch Lines Design
open Common (Mat q)
open SeedEngine (Setting Sets)
open SeedEngine.Witness (Sizes Digest)
open ExactSeeds.Witness (layouts)
open Full (most)
open Tight (sumBits)
open Mixed (Mix)
open scoped BigOperators

/-- A circulant code among `m + 1` holders that hides from `f`, with `t + 1` columns for each holder, its chains of adders, and bounds on their size. -/
structure Row where
  (m f k t : ℕ) (s : ZMod (m + 1)) (l : List (ZMod (m + 1) × ℤ)) (r : Fin t → ZMod (m + 1))
  chain : ZMod (m + 1) → Chain (Option (Fin t) × ZMod (m + 1))
  sizes : 1 ≤ f ∧ 2 * f ≤ m ∧ 8 ≤ m ∧ m ≤ 24 ∧ t ≤ 2 ∧ 2 ≤ k ∧ k ≤ 5
  forms : ∀ i, (chain i).row = (circulant s l r).E i ∧ (chain i).most 23 / 2 ^ 23 < 2 ^ k ∧ ((chain i).most 10 + 1023 + 1) / 2 ^ 10 ≤ 19 ∧
    Wiring.terms (chain i) ≤ 33
  hides : (circulant s l r).Hides q f ∧ (circulant s l r).Hides 1021 f
  adders : ∑ s, (most s + m) / (m + 1) * Sizes.carries chain s.width ≤ 12487000
  keyAdders : (630 + m) / (m + 1) * Sizes.carries chain 23 + (3150 + m) / (m + 1) * Sizes.carries chain 10 ≤ 270250
  leaves : ∑ s, (most s + m) / (m + 1) * (t + 1) * s.width ≤ 510000
namespace Row
variable (R : Row)
/-- The number of holders. -/
abbrev N : ℕ := R.m + 1
/-- The columns of the code. -/
abbrev Cols := Option (Fin R.t) × ZMod R.N
theorem card_cols : Fintype.card R.Cols ≤ 75 := by
  have := R.sizes
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, ZMod.card]
  exact (Nat.mul_le_mul (show _ ≤ 3 by omega) (show R.m + 1 ≤ 25 by omega)).trans_eq rfl
/-- A corrupt set within a set of `f`, and a matrix. -/
structure Key where (C : Finset (Fin R.N)) (plus : Sets (Fin R.N) R.f) (within : C ⊆ plus.1) (A : Mat)
/-- A name holds the salts, the numbers of new kept parts and of gates, and for each carried part the name of its batch, its index and
the last digest of its batch. -/
abbrev Input := (Fin R.N → Digest) × ℕ × ℕ × List ((Digest × ℕ) × Digest)
theorem many : 2 * R.f + 1 ≤ R.N := Nat.succ_le_succ R.sizes.2.1
theorem few : R.N ≤ 25 := Nat.succ_le_succ R.sizes.2.2.2.1
variable {R} (κ : R.Key)
@[reducible] def Key.sizes : Sizes := ⟨R.N, R.f, R.sizes.1, R.many, R.few.trans (by decide), κ.C, κ.plus, κ.within⟩
@[reducible] def base : Setting :=
  { SeedEngine.Witness.Short.G κ.sizes with
    deep := 20, top := 9, Name := R.Input, A := Fin (2 ^ 15), B := Fin (2 ^ 15), left := inferInstance, right := inferInstance }
instance : (base κ).Chosen := ⟨κ.plus⟩
instance : (SeedEngine.Witness.Short.G κ.sizes).Chosen := ⟨κ.plus⟩
theorem base_ok : (base κ).Ok :=
  let h := SeedEngine.Witness.Short.ok κ.sizes
  ⟨h.one, h.within, h.field, h.char, h.order, h.pointE, h.slotE, h.pointQ, h.slotQ, h.free, h.sizes⟩
theorem base_paired : (base κ).Paired 256 :=
  let h := SeedEngine.Witness.Short.paired κ.sizes
  ⟨h.two, h.odd, h.star, h.digest, h.mac⟩
theorem base_forms : ∀ m, ((base κ).modulus m).bits < 23 → m = false ∧ ((base κ).modulus false).bits = 10 := by
  intro m h
  cases m
  exacts [⟨rfl, rfl⟩, absurd h (Nat.lt_irrefl 23)]
theorem base_sums : sumBits (base κ) = 1414 := by
  let m := SeedEngine.Witness.Short.pair.modulus
  exact (by decide : ∑ b : Bool, (m b).sums * ((m b).nbits + (m b).kbits) = 1414)
theorem base_three : Fintype.card (base κ).Rg ≤ 3 := by
  let code : SeedEngine.Ring3 Bool Empty → Option Bool | .two => none | .odd m => some m | .more r => r.elim
  refine (Fintype.card_le_of_injective code fun a c h => ?_).trans_eq (by decide)
  rcases a with _ | _ | ⟨⟨⟩⟩ <;> rcases c with _ | _ | ⟨⟨⟩⟩ <;> simp_all [code]
theorem base_pairs : Fintype.card (base κ).A * Fintype.card (base κ).B = 2 ^ 15 * 2 ^ 15 :=
  congrArg₂ (· * ·) (Fintype.card_fin _) (Fintype.card_fin _)

/-- The design before its straight-line program. -/
@[reducible] def bare : Design R.N where
  base := base κ
  chosen := ⟨κ.plus⟩
  large := true
  small := false
  toQ := ZMod.ringEquivCongr rfl
  toP := ZMod.ringEquivCongr rfl
  A := κ.A
  M := R.N
  k := R.k
  n := 49177
  ι := R.Cols
  Node := Empty
  E := (circulant R.s R.l R.r).E
  chain := R.chain
  takes := ExactSeeds.Witness.firstPart R.N R.t
  lay := layouts
  lines r := if r.kept ≤ 32 ∧ r.fresh ≤ 32 then (1151 * (768 * r.kept + 512 * r.fresh) + 999) / 1000 + 456 else 2 ^ 16
  digits r u := (1112 * ((layouts u.1).slots * made r u.1) + 999) / 1000 + 50
  times := Proof.Table.schedule 0
  round := Empty.elim
  prods _ := Empty.elim
  lin _ := Empty.elim
  opens _ _ := ⟨0, 0⟩
  gives _ _ := ⟨0, 0⟩
theorem narrow : (bare κ).Narrow := ⟨R.sizes.2.2.2.2.2.1, R.sizes.2.2.2.2.2.2.trans (by decide), fun i => ⟨(R.forms i).2.1, (R.forms i).2.2.1⟩⟩
theorem within : (bare κ).Within most := fun r h s => by
  have a : (if r.kept ≤ 32 ∧ r.fresh ≤ 32 then (1151 * (768 * r.kept + 512 * r.fresh) + 999) / 1000 + 456 else 2 ^ 16) ≤ 49177 :=
    h .nonce
  have b : 1536 * r.attempts.length ≤ 49177 := h .round
  have c : r.kept ≤ 32 ∧ r.fresh ≤ 32 := by
    by_contra c
    rw [if_neg c] at a
    omega
  have d (P) : made r P ≤ 32 := by cases P <;> simp only [made] <;> omega
  cases s with
  | nonce => exact (if_pos c).trans_le (by simp only [most]; omega)
  | round => exact show 1536 * r.attempts.length ≤ 49152 by omega
  | digit u => exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (d _))) _)) _
  | mask P => exact Nat.mul_le_mul_left _ (d _)
variable (R) in
/-- The plan. It reads no matrix and no set of holders, and its counts of lines are written out. -/
def plan : Plan R.N where
  G := ⟨8191, folded, rounded R.k, layouts, R.f,
    fun r => if r.kept ≤ 32 ∧ r.fresh ≤ 32 then (1151 * (768 * r.kept + 512 * r.fresh) + 999) / 1000 + 456 else 2 ^ 16,
    fun r u => (1112 * ((layouts u.1).slots * made r u.1) + 999) / 1000 + 50⟩
  M := R.N
  k := R.k
  n := 49177
  ι := R.Cols
  chain l := R.chain l
  T := Sizes.schedule R.k 28
  lines := most
  parts _ := 32
theorem rounds_eq : (bare κ).sortRounds = 28 := Gates.sortRounds_eq ⟨rfl, rfl, rfl⟩
theorem parts_eq (P : Part) : (bare κ).parts most P = 32 := by
  cases P <;> simp [parts, most, layouts, Part.width, Part.height, Sorter.lowLayout, Sorter.keptLayout, Sorter.freshLayout]
theorem plan_eq : (bare κ).plan most = R.plan := by
  rw [plan, ← rounds_eq κ, ← funext (parts_eq κ)]
  exact congrArg (fun i => @Plan.mk R.N _ _ _ _ R.Cols i _ _ _ _) (Subsingleton.elim ..)
@[reducible] def design : Design R.N := (bare κ).written most
instance : (design κ).setting.Chosen := ⟨κ.plus⟩
theorem times_eq : (design κ).times = Sizes.schedule R.k 28 := congrArg (Sizes.schedule R.k) (rounds_eq κ)

theorem whole : (bare κ).Whole most := by
  refine ⟨within κ, by rw [parts_eq]; exact le_rfl, fun r h P => ?_⟩
  have a : 1536 * r.attempts.length ≤ 49152 := within κ r h .round
  have b : 17 * r.kept ≤ 17 * 32 := within κ r h (.mask .kept)
  have c : 15 * r.fresh ≤ 15 * 32 := within κ r h (.mask .fresh)
  rw [parts_eq]
  cases P <;> simp only [made] <;> omega
theorem thin : (bare κ).Thin 33 152 11221 := ⟨fun i => (R.forms i).2.2.2, by decide, by decide, (by decide : ∀ P, let T := layouts P
  19 * T.block ≤ 152 ∧ 3 * Wiring.spread T + 13 ≤ 152 ∧ (2 * T.size + 24) * Wiring.spread T + 3 * 33 + 106 ≤ 11221)⟩
theorem size_le : (bare κ).size most ≤ (16758558, 44369214) := by
  have a := R.adders
  have rest : most .nonce • (20, 20) + ∑ u, most (.digit u) • (15, 15) + (32 • (76562, 652279) + (32 • (14625, 195991) + 32 • (10472, 116222))) =
    ((4271558, 31882214) : ℕ × ℕ) := by decide +kernel
  rw [Gates.size_eq _ ⟨rfl, rfl, rfl⟩, parts_eq, parts_eq, parts_eq, add_assoc, add_assoc, ← add_assoc (most .nonce • _), rest]
  constructor <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_eq_mul] <;>
    exact (Nat.add_le_add_right a _).trans (by decide)
theorem built : let D := design κ
    (D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth ∧ ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth) ∧ D.Computes ∧
      (Fintype.card D.Node ≤ 16758558 ∧ ∀ r, ∑ x, (D.prods r x).length ≤ 44369214) ∧ R.plan.run.2.length ≤ 16758558 :=
  let ⟨a, b, c, _, e⟩ := Wired.written R.N (bare κ) most 33 152 11221 (narrow κ) (whole κ) (thin κ)
  ⟨a, b, ⟨c.1.trans (size_le κ).1, fun r => (c.2 r).trans (size_le κ).2⟩, plan_eq κ ▸ e.1.trans (size_le κ).1⟩
theorem setting_ok : (design κ).setting.Ok := Tight.setting_ok (base_ok κ)
theorem paired : (design κ).setting.Paired 256 := Tight.setting_paired (base_paired κ)
theorem design_ok : (design κ).Ok :=
  ⟨setting_ok κ, fun i => (R.forms i).1, fun _ => @ExactSeeds.Witness.circulant_part R.N R.t _ _ _ _ _ (_), narrow κ,
    ExactSeeds.Witness.layouts_cover, (built κ).1.1, (built κ).2.1⟩
theorem places_le : @Fintype.card _ (design κ).setting.places ≤ 972562730 :=
  (Tight.card_place (D := design κ)).trans_le ((Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 49177 R.card_cols)) (built κ).2.2.1.1) _).trans
      (by decide : 253 * (49177 * 75) + 16758558 + 461 * 49177 ≤ 972562730))
theorem holders : Fintype.card (Fin R.N) ≤ 25 := (Fintype.card_fin _).trans_le R.few
theorem fit : Tight.Fit (design κ) :=
  ⟨setting_ok κ, R.many.trans_eq (Fintype.card_fin _).symm, ⟨(built κ).1.1, (built κ).1.2.1⟩, (built κ).1.2.2,
    ((SeedEngine.Witness.card_line _).trans ((Nat.add_le_add (places_le κ) (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ holders) _) _)).trans (by decide +kernel : 972562730 +
        (Fintype.card Empty + (2 + 25 * (SeedEngine.parts 20 + 1))) ≤ 2 ^ 15 * 2 ^ 15))).trans_eq (base_pairs κ).symm, base_forms κ⟩

/-! ## Requests, orders and the profile -/

variable (R) in
/-- The request of a mix, among these holders. -/
def request (x : Mix) : BatchReq R.N := ⟨univ, none, x.new, x.size, x.gates, x.request.attempts⟩
section Request
variable (R) {x : Mix}
theorem length_eq (x : Mix) : (request R x).attempts.length = x.size := x.length_eq
theorem attempt {a : ℕ} (h : a < x.size) : (request R x).attempts.getD a default = (x.part a, (0, a)) := Mix.attempt h
theorem made_le (h : x.Valid) (P : Part) : made (request R x) P ≤ 32 := by have := Mix.made_le h P; cases P <;> exact this
theorem once (h : x.Valid) (k) : (Protocol.partsOf (request R x) k).Nodup := by have := Mix.once h k; cases k <;> exact this
end Request

variable (x : Mix)
/-- Holder `i` deals entry `i` of each vector, the first `f` holders lead each place of a gate, and the next one is the further sender. -/
def plain : (design κ).Order :=
  ⟨request R x, fun d => d.2, fun _ => Fin.castLEEmb (show R.f ≤ R.N by have := R.many; omega),
    fun _ => (⟨R.f, by have := R.many; omega⟩ : Fin R.N), fun n => x.names.getD (n - 1) 0, (fit κ).blank⟩
def order : (design κ).Order := (fit κ).framed (plain κ x)
/-- The mix that an input names. -/
def mix (i : R.Input) : Mix := ⟨i.2.1, i.2.2.1, i.2.2.2.map Prod.fst⟩
/-- An input gives a request if its mix is valid. A carried wire comes from the output that its address names, under the last digest
that the input gives for this part. -/
def profile : (design κ).setting.Profile where
  parse i := let x := mix i
    if x.Valid then some ⟨program (order κ x), i.1, fun _ c =>
      ((i.2.2.2.getD (c.1 - x.new) 0).2, ((address (order κ x) c).map (·.tag)).getD (.gate 0))⟩ else none
  read _ _ i := if h : i < Fintype.card (design κ).setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := univ
  width := 58
variable {κ} in
theorem parsed {i z} (h : (profile κ).parse i = some z) : (mix i).Valid ∧ z = ⟨program (order κ (mix i)), i.1, fun _ c =>
    ((i.2.2.2.getD (c.1 - (mix i).new) 0).2, ((address (order κ (mix i)) c).map (·.tag)).getD (.gate 0))⟩ :=
  let ⟨a, b⟩ := Option.ite_none_right_eq_some.1 h; ⟨a, (Option.some.inj b).symm⟩
variable {x} (h : x.Valid)
include h
theorem order_ok : (order κ x).Ok where
  hides := R.hides
  fits := by
    have n := R.few
    have a := made_le R h
    have c (P) : (layouts P).slots * made (request R x) P ≤ 26 * 32 := Nat.mul_le_mul (by cases P <;> decide) (a P)
    refine ⟨fun s => ?_, (Nat.mul_le_mul_left 1536 h.2.1).trans (by decide : 1536 * 32 ≤ 49177),
      fun P => (a P).trans (by decide : 32 ≤ 49177)⟩
    cases s with
    | nonce =>
      have k : (order κ x).r.kept ≤ 32 ∧ (order κ x).r.fresh ≤ 32 := ⟨a .kept, a .fresh⟩
      exact (Nat.add_le_add_right (if_pos k).le R.N).trans (show _ ≤ 49177 by omega)
    | round =>
      have : (request R x).attempts.length ≤ 32 := a .low
      exact show 1536 * (request R x).attempts.length + R.N ≤ 49177 by omega
    | digit u =>
      have := c u.1
      exact show (1112 * ((layouts u.1).slots * made (request R x) u.1) + 999) / 1000 + 50 + R.N ≤ 49177 by omega
    | mask P =>
      have := c P
      exact show (layouts P).slots * made (request R x) P + R.N ≤ 49177 by omega
  once := once R h
theorem near : Near (plain κ x) := fun p hp => by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
  have := List.mem_range.1 ha
  have := h.1
  have := Mix.part_lt h (List.mem_range.1 ha)
  exact ⟨show (x.part a).2 < 49177 by omega, show a < 49177 by omega⟩
theorem shape : (program (order κ x)).Shape (profile κ) := by
  have hb := within κ _ fun s => (Nat.le_add_right ..).trans ((order_ok κ h).fits.1 s)
  have few (j : Fin R.N) : #{d | (plain κ x).dealer d = j} ≤ R.t + 1 :=
    (card_le_card_of_injOn (t := univ) Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) fun a ha b hb e =>
      Prod.ext e ((mem_filter.1 (mem_coe.1 ha)).2.trans (mem_filter.1 (mem_coe.1 hb)).2.symm)).trans_eq (by simp)
  obtain ⟨-, f, lo, hi, t, -⟩ := R.sizes
  refine (fit κ).framed_shape (near κ h) (fun _ d => d.2.ne ∘ congrArg Fin.val) rfl rfl
    (fun j => (numbers_le (plain κ x) (order_ok κ h).fits.1 (few j)).trans ((Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.div_le_div_left (show 9 ≤ R.m + 1 by omega) (by decide)) (show R.t + 1 ≤ 3 by omega)))
      (Nat.mul_le_mul_left _ (show R.f ≤ 12 by omega))).trans (by decide : 11 * (49177 / 9 * 3) + 49177 * 12 ≤ 2 ^ 20)))
    (fun j => ?_) (by decide : 0 < 9) ((Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ holders) _)
      ((built κ).2.2.1.2 _)).trans_lt (by decide : 384 * 49177 + 25 * SeedEngine.parts 20 + 44369214 < 8 ^ 9))
  have a := Tight.leaves_le (plain κ x) hb (few j)
  have g : (plain κ x).r.gates ≤ 32 := h.2.1
  have b : ∑ s, (most s + (design κ).M - 1) / (design κ).M * (R.t + 1) * s.width ≤ 510000 := R.leaves
  rw [show sumBits (design κ).base = 1414 from base_sums κ] at a
  exact a.trans (show _ ≤ 2 ^ 20 by omega)
omit h
/-- Each holder has a number. -/
theorem deals (j : Fin R.N) : ∃ l, owner (plain κ x) l = some j :=
  ⟨.inl (.digit (.low, false), (0 : Fin 49177), (none, j)), if_pos (show R.N * 0 < (1112 * _ + 999) / 1000 + 50 by omega)⟩
variable (x)
theorem separates : (program (order κ x)).Separates := (fit κ).framed_separates _
theorem last_le : (program (order κ x)).last ≤ 153 := by
  have k := R.sizes.2.2.2.2.2.2
  rw [order, (fit κ).framed_last _ (by decide : 0 < 9), times_eq]
  show 110 + R.k + 28 + 9 + 1 ≤ 153
  omega
end Row
end ExactSeeds.Prep.Witness
