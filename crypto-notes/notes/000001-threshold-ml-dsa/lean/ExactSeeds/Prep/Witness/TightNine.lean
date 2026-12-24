import ExactSeeds.Prep.Witness.Tight
import ExactSeeds.Prep.Witness.Full
import SeedEngine.Witness.ProgramShort
import SeedEngine.Statement.Honest
/-! # The smaller frame among nine holders

Counts of leaves and rows, and a setting with trees of 20 layers, nine levels, two vectors of `2¹⁴` weights and quotients of 31 bits
modulo 1021. -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Tight
open Classical Finset Function Batch Lines Design
open Common (q)
open SeedEngine (Setting)
open scoped BigOperators ENNReal

section Counts
variable {N : ℕ} {D : Design N}
/-- The bits of all sums of the link. -/
def sumBits (G : Setting) : ℕ := ∑ m, (G.modulus m).sums * ((G.modulus m).nbits + (G.modulus m).kbits)
/-- The leaves of a dealer with at most `c` columns in each group, for at most `b s` lines in stock `s`. -/
theorem leaves_le (y : D.Order) {b : Stock → ℕ} (hb : ∀ s, D.count y.r s ≤ b s) {c : ℕ} {j} (few : #{d | y.dealer d = j} ≤ c) :
    #{l | own y j l} ≤ ∑ s, (b s + D.M - 1) / D.M * c * s.width + 1536 * y.r.gates * 10 + sumBits D.base := by
  let cols (s : Stock) : Finset D.setting.Leaf := ((univ.filter fun g : Fin D.n => g.val < (b s + D.M - 1) / D.M) ×ˢ
    (univ.filter fun d => y.dealer d = j) ×ˢ univ.filter fun i : Fin 23 => i.val < s.width).image fun x => .num (.inl (s, x.1, x.2.1)) x.2.2
  let led : Finset (Fin D.n × Fin D.base.f) := {x | x.1 < 1536 * y.r.gates ∧ y.leader x.1 x.2 = j}
  let gates : Finset D.setting.Leaf := (led ×ˢ univ.filter fun i : Fin 23 => i.val < 10).image fun x => .num (.inr x.1) x.2
  let sums : Finset D.setting.Leaf := univ.biUnion fun t : D.setting.Sums => univ.image (.nu t) ∪ univ.image (.quot t)
  refine (card_le_card (t := univ.biUnion cols ∪ gates ∪ sums) fun l hl => ?_).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add (card_biUnion_le.trans (sum_le_sum fun s _ => card_image_le.trans ?_))
      (card_image_le.trans ?_))) (card_biUnion_le.trans ?_)))
  · replace hl := (mem_filter.1 hl).2
    rcases l with ⟨l, i⟩ | ⟨t, i⟩ | ⟨t, i⟩
    · obtain ⟨e, w⟩ := hl
      replace e : owner y l = some j := (mem_filter.1 e).2
      replace w : i.val < l.elim (·.1.width) fun _ => 10 := by_contra fun c => w (if_neg c)
      refine mem_union_left _ ?_
      rcases l with ⟨s, g, d⟩ | x <;> simp only [owner] at e <;> split_ifs at e with u
      · have lt : g.val < (b s + D.M - 1) / D.M := by
          have lt : D.M * g.val < b s := lt_of_lt_of_le u (hb s)
          have pos := NeZero.pos D.M
          rw [Nat.lt_div_iff_mul_lt pos, mul_comm]
          omega
        exact mem_union_left _ (mem_biUnion.2 ⟨s, mem_univ _, mem_image.2 ⟨(g, d, i), by simpa [lt, Option.some.inj e] using w, rfl⟩⟩)
      · exact mem_union_right _ (mem_image.2 ⟨(x, i), by simpa [led, u, Option.some.inj e] using w, rfl⟩)
    all_goals exact mem_union_right _ (mem_biUnion.2 ⟨t, mem_univ _, by simp⟩)
  · simp only [card_product, Fin.card_filter_val_lt, mul_assoc]
    gcongr <;> exact min_le_right ..
  · rw [card_product, Fin.card_filter_val_lt]
    refine Nat.mul_le_mul ?_ (min_le_right ..)
    refine (card_le_card_of_injOn (t := univ.filter fun l : Fin D.n => l.val < 1536 * y.r.gates) Prod.fst
      (fun x hx => by simpa using (mem_filter.1 hx).2.1) fun x hx x' hx' e => Prod.ext e ?_).trans
      (Fin.card_filter_val_lt.trans_le (min_le_right ..))
    exact (y.leader x.1).injective ((mem_filter.1 hx).2.2.trans (e ▸ (mem_filter.1 hx').2.2).symm)
  · refine (sum_le_sum fun t _ => (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)).trans_eq ?_
    simp only [card_univ, Fintype.card_fin, Fintype.sum_sigma, sum_const, smul_eq_mul, sumBits]
theorem card_place : @Fintype.card _ D.setting.places = 253 * (D.n * Fintype.card D.ι) + Fintype.card D.Node + 461 * D.n := by
  have a : Fintype.card Part = 3 := by decide
  change Fintype.card (Place D.n D.ι D.Node) = _
  rw [Fintype.card_congr (proxy_equiv% Place D.n D.ι D.Node).symm]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Full.card_stock,
    Fintype.card_congr (proxy_equiv% Opening D.n).symm, sum_const, card_univ, smul_eq_mul, a, Fintype.card_bool]
  ring
/-- Two vectors of `2¹⁴` entries give each row a pair of its own. -/
theorem lines_le (n : D.n = 49161) (cols : Fintype.card D.ι = 18) (nodes : Fintype.card D.Node ≤ 11446700)
    (nine : Fintype.card D.base.H = 9) (deep : D.base.deep = 20) : Fintype.card D.setting.Line ≤ 2 ^ 14 * 2 ^ 14 := by
  have a := SeedEngine.Witness.card_line D.setting
  rw [card_place, n, cols] at a
  change _ ≤ _ + (Fintype.card Empty + (2 + Fintype.card D.base.H * (SeedEngine.parts D.base.deep + 1))) at a
  rw [nine, deep, show SeedEngine.parts 20 = 210 by decide, Fintype.card_empty] at a
  exact a.trans ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left nodes _) _) _).trans (by norm_num))
/-- Among nine holders with two columns each, trees of 20 layers hold the leaves of batches of up to 32 attempts and 32 gates. -/
theorem leaves_nine (y : D.Order) (nine : D.M = 9) (hb : ∀ s, D.count y.r s ≤ Full.most s) (gates : y.r.gates ≤ 32) {j}
    (few : #{d | y.dealer d = j} ≤ 2) (sums : sumBits D.base ≤ 1414) : #{l | own y j l} ≤ 2 ^ 20 := by
  have a := leaves_le y hb few
  rw [nine, show ∑ s, (Full.most s + 9 - 1) / 9 * 2 * s.width = 508586 by rw [Gates.sum_stock]; decide +kernel] at a
  omega
/-- **The frame serves batches of up to 32 attempts and 32 gates among nine holders,** with trees of 20 layers and nine levels. -/
theorem shape_nine (R : Fit D) {y : D.Order} (near : Near y) (apart : ∀ l d, y.leader l d ≠ y.further l) {X : D.setting.Profile}
    (used : X.used = univ) (rowed : X.rowed = univ) (sizes : D.n = 49161 ∧ D.M = 9 ∧ D.base.f = 4 ∧ Fintype.card D.base.H = 9)
    (room : D.base.deep = 20 ∧ D.base.top = 9 ∧ sumBits D.base ≤ 1414) (hb : ∀ s, D.count y.r s ≤ Full.most s)
    (gates : y.r.gates ≤ 32) (few : ∀ j, #{d | y.dealer d = j} ≤ 2) (products : ∑ x, (D.prods y.r x).length ≤ 39057356) :
    (program (R.framed y)).Shape X := by
  obtain ⟨n, M, f, nine⟩ := sizes
  obtain ⟨deep, top, sums⟩ := room
  have most (s) : Full.most s ≤ 49152 := by
    rcases s with _ | _ | ⟨_ | _ | _, _⟩ | _ | _ | _ <;> first | omega | decide +kernel +revert
  refine R.framed_shape near apart used rowed (fun j => (numbers_le y (fun s => ?_) (few j)).trans ?_)
    (fun j => deep ▸ leaves_nine y M hb gates (few j) sums) (by omega) ?_
  · have := (hb s).trans (most s)
    omega
  · rw [n, M, f]
    decide
  · refine (Nat.add_le_add_left products _).trans_lt ?_
    rw [n, nine, deep, top]
    decide
theorem setting_ok (h : D.base.Ok) : D.setting.Ok :=
  ⟨h.one, h.within, h.field, h.char, h.order, h.pointE, h.slotE, h.pointQ, h.slotQ, h.free, h.sizes⟩
theorem setting_paired {l} (h : D.base.Paired l) : D.setting.Paired l := ⟨h.two, h.odd, h.star, h.digest, h.mac⟩
/-- With three rings of at least `q¹¹` residues and nine levels, a coin seldom meets a node. -/
theorem node_le (R : Fit D) (y : D.Order) (three : Fintype.card D.setting.Rg ≤ 3) (top : D.base.top = 9)
    (least : ∀ c, q ^ 11 ≤ SeedEngine.residues (D.setting.ring c).Λ) : (program (R.framed y)).nodeChance ≤ 1 / 2 ^ 240 := by
  unfold SeedEngine.Setting.Program.nodeChance
  refine (sum_le_card_nsmul _ _ (((9 : ℕ) : ℝ≥0∞) * (15 / (q ^ 11 : ℕ))) fun c _ => ?_).trans ?_
  · rw [R.framed_blocks, top]
    gcongr
    exact least c
  · rw [card_univ, nsmul_eq_mul]
    refine (mul_le_mul_left (Nat.cast_le.2 three) _).trans ?_
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_pow,
      ENNReal.toReal_one]
    norm_num
end Counts

variable (κ : Key) (Name : Type)
/-- The setting, for any type of inputs for names. -/
@[reducible] def base : Setting :=
  { SeedEngine.Witness.Short.G κ.sizes with
    deep := 20, top := 9, Name := Name, A := Fin (2 ^ 14), B := Fin (2 ^ 14), left := inferInstance, right := inferInstance }
instance : (base κ Name).Chosen := ⟨κ.plus⟩
instance : (SeedEngine.Witness.Short.G κ.sizes).Chosen := ⟨κ.plus⟩
theorem base_ok : (base κ Name).Ok :=
  let h := SeedEngine.Witness.Short.ok κ.sizes
  ⟨h.one, h.within, h.field, h.char, h.order, h.pointE, h.slotE, h.pointQ, h.slotQ, h.free, h.sizes⟩
theorem base_paired : (base κ Name).Paired 256 :=
  let h := SeedEngine.Witness.Short.paired κ.sizes
  ⟨h.two, h.odd, h.star, h.digest, h.mac⟩
theorem base_short : (base κ Name).modulus true = .large 9 ∧ (base κ Name).modulus false = .short 20 := ⟨rfl, rfl⟩
theorem base_forms : ∀ m, ((base κ Name).modulus m).bits < 23 → m = false ∧ ((base κ Name).modulus false).bits = 10 := by
  intro m h
  cases m
  exacts [⟨rfl, rfl⟩, absurd h (Nat.lt_irrefl 23)]
theorem base_sums : sumBits (base κ Name) = 1414 := by
  let m := SeedEngine.Witness.Short.pair.modulus
  exact (by decide : ∑ b : Bool, (m b).sums * ((m b).nbits + (m b).kbits) = 1414)
theorem base_three : Fintype.card (base κ Name).Rg ≤ 3 := by
  let code : SeedEngine.Ring3 Bool Empty → Option Bool | .two => none | .odd m => some m | .more r => r.elim
  refine (Fintype.card_le_of_injective code fun a c h => ?_).trans_eq (by decide)
  rcases a with _ | _ | ⟨⟨⟩⟩ <;> rcases c with _ | _ | ⟨⟨⟩⟩ <;> simp_all [code]
theorem base_pairs : Fintype.card (base κ Name).A * Fintype.card (base κ Name).B = 2 ^ 14 * 2 ^ 14 :=
  congrArg₂ (· * ·) (Fintype.card_fin _) (Fintype.card_fin _)

/-! ## The premises can be met -/

/-- The design of `Witness.Full` on this setting, before its straight-line program. -/
@[reducible] def bare : Design 9 :=
  { Full.bare κ with
    base := base κ Name, chosen := ⟨κ.plus⟩, large := true, small := false
    toQ := ZMod.ringEquivCongr rfl, toP := ZMod.ringEquivCongr rfl
    prods := fun _ => Empty.elim, lin := fun _ => Empty.elim, opens := fun _ _ => ⟨0, 0⟩, gives := fun _ _ => ⟨0, 0⟩ }
/-- **Each program of the stated size fits.** Take any straight-line program in 141 rounds with at most 11,446,700 nodes and 39,057,356
products. Let holder `i` deal entry `i` of each vector. Then the design meets the premises of the frame, with quotients of 31 bits modulo
1021, and each order within the counts of lines for 32 attempts has the sizes and layouts that the engine asks for, rows that
separate, trees of 20 layers and 151 rounds before Verdict. -/
theorem fits (Node : Type) [Fintype Node] (round : Node → ℕ) (prods lin opens gives) (rounds : ∀ x, 1 ≤ round x ∧ round x ≤ 141)
    (nodes : Fintype.card Node ≤ 11446700) (products : ∀ r, ∑ x, (prods r x).length ≤ 39057356) :
    let D : Design 9 := { bare κ Name with
      times := Sizes.schedule 3 28, Node := Node, nodes := inferInstance, round := round, prods := prods, lin := lin, opens := opens
      gives := gives }
    D.setting.Paired 256 ∧ D.base.modulus D.small = .short 20 ∧ Fintype.card D.base.A = 2 ^ 14 ∧ Fintype.card D.base.B = 2 ^ 14 ∧
    ∃ R : Fit D, ∀ y : D.Order, (∀ d, y.dealer d = d.2) → Near y → (∀ l d, y.leader l d ≠ y.further l) →
      (∀ s, D.count y.r s ≤ Full.most s) → y.r.gates ≤ 32 → ∀ X : D.setting.Profile, X.used = univ → X.rowed = univ →
      let P := program (R.framed y)
      P.Shape X ∧ P.Separates ∧ (∀ j, P.layers j = 20) ∧ P.last = 151 ∧ P.under = under y := by
  intro D
  have R : Fit D := ⟨setting_ok (base_ok κ Name), (by decide : 2 * 4 + 1 ≤ Fintype.card (Fin 9)),
    ⟨Full.times_ok, (by decide : 49 + 4 ≤ 141)⟩, rounds,
    (lines_le rfl (by decide : Fintype.card Cols = 18) nodes (Fintype.card_fin 9) rfl).trans_eq (base_pairs κ Name).symm,
    base_forms κ Name⟩
  refine ⟨setting_paired (base_paired κ Name), rfl, Fintype.card_fin _, Fintype.card_fin _, R,
    fun y deal near apart hb gates X used rowed => ⟨?_, R.framed_separates y, fun _ => rfl, R.framed_last y (by decide : 0 < 9), rfl⟩⟩
  refine shape_nine R near apart used rowed ⟨rfl, rfl, rfl, Fintype.card_fin 9⟩ ⟨rfl, rfl, (base_sums κ Name).le⟩ hb gates
    (fun j => ?_) (products _)
  simp only [deal]
  convert Full.columns j using 2
  congr
end ExactSeeds.Prep.Witness.Tight
