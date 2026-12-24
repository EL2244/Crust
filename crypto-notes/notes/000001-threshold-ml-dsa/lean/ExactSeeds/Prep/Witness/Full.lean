import ExactSeeds.Prep.Witness.Nine
import ExactSeeds.Prep.Witness.Room
import ExactSeeds.Prep.Witness.Carries
import ExactSeeds.Prep.Proof.GatesTop
/-! # A design among nine holders for batches of 32 attempts, on circuits of small size

The code and the sortings are those of the design among nine holders. The stocks of lines have the counts under which all parts give
output but for a small chance. The circuit is chosen among all programs of the stated size, after the matrix and the corrupt set. Its
wiring is not written, and the work for it has no bound.

**The profile holds two requests only.** The first makes 32 kept parts, 32 fresh parts and 32 gates, and runs 32 attempts. The second
carries all 32 kept parts of one other batch. The batch that section 8 of proofs/yedoma.md prices mixes new and carried parts,
and is no instance.

**The frame is larger than that of the design.** Each row has a weight of its own, from a vector of `2³⁰` entries in each answer of
the chain, where the design takes products from two short vectors. Trees have 28 layers and the check has nine levels, where the
script of the design counts 20 and eight. In the count of Table 4 a batch has 154 rounds, against 153 there. Ties modulo 1021 take the
long form, with quotients of 43 bits. `Witness.MixedMet` has the written program, mixed batches and a smaller frame. -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Full
open Classical Finset Function Batch Lines Design
open Common (Mat q)
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)
open ExactSeeds.Witness (layouts chain9 chain9_forms)
open scoped BigOperators

variable (κ : Key)
/-- The setting with trees of 28 layers and nine levels of eight. -/
@[reducible] def base : Setting :=
  { SeedEngine.Witness.Paired.G κ.sizes with
    deep := 28, top := 9, Name := (Fin 9 → Digest) × Option (Digest × Digest), A := Fin (2 ^ 30), B := Unit
    left := inferInstance, right := inferInstance }
/-- The design before its straight-line program. A request for more than 32 parts of a kind does not fit. -/
@[reducible] def bare : Design 9 :=
  { κ.bare with
    base := base κ, chosen := ⟨κ.plus⟩, large := true, small := false
    toQ := ZMod.ringEquivCongr rfl, toP := ZMod.ringEquivCongr rfl
    n := 49161
    lines := fun r => if r.kept ≤ 32 ∧ r.fresh ≤ 32 then (1151 * (768 * r.kept + 512 * r.fresh) + 999) / 1000 + 456 else 2 ^ 16
    digits := fun r u => (1112 * ((layouts u.1).slots * made r u.1) + 999) / 1000 + 50
    prods := fun _ => Empty.elim, lin := fun _ => Empty.elim, opens := fun _ _ => ⟨0, 0⟩, gives := fun _ _ => ⟨0, 0⟩ }
/-- The most lines in each stock. -/
def most : Stock → ℕ
  | .nonce => 47601
  | .round => 49152
  | .digit u => (1112 * ((layouts u.1).slots * 32) + 999) / 1000 + 50
  | .mask P => (layouts P).slots * 32
theorem narrow : (bare κ).Narrow := ⟨(by decide : 2 ≤ 3), (by decide : 3 ≤ 6), fun i =>
  ⟨(chain9_forms i).2.1.trans_lt (by decide : 4 < 2 ^ 3), (chain9_forms i).2.2⟩⟩
theorem within : (bare κ).Within most := fun r h s => by
  have a : (if r.kept ≤ 32 ∧ r.fresh ≤ 32 then (1151 * (768 * r.kept + 512 * r.fresh) + 999) / 1000 + 456 else 2 ^ 16) ≤ 49161 :=
    h .nonce
  have b : 1536 * r.attempts.length ≤ 49161 := h .round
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
theorem built : (bare κ).Built (Sizes.schedule 3 28) (11446700, 39057356) := by
  have h := Gates.sized 9 (bare κ) most (narrow κ) (within κ)
  have p (P) : (bare κ).parts most P = 32 := by cases P <;> simp [parts, most, layouts, Part.width, Part.height, Sorter.lowLayout,
    Sorter.keptLayout, Sorter.freshLayout]
  rw [Gates.sortRounds_eq ⟨rfl, rfl, rfl⟩, Gates.size_eq _ ⟨rfl, rfl, rfl⟩, Gates.sum_stock, p, p, p] at h
  simp only [Stock.width, carries9_large, carries9_small] at h
  exact Gates.built_mono h (by decide +kernel)
/-- A straight-line program with its claims. -/
structure Circuit where
  Node : Type
  nodes : Fintype Node
  round : Node → ℕ
  prods : BatchReq 9 → Node → List (Lin (In 49161 Cols ⊕ Node) × Lin (In 49161 Cols ⊕ Node))
  lin : BatchReq 9 → Node → Lin (In 49161 Cols ⊕ Node)
  opens : BatchReq 9 → Opening 49161 → Lin (In 49161 Cols ⊕ Node)
  gives : BatchReq 9 → Out 49161 → Lin (In 49161 Cols ⊕ Node)
  rounds : ∀ x, 1 ≤ round x ∧ round x ≤ 141
  computes : Computes { bare κ with
    times := Sizes.schedule 3 28, Node := Node, nodes := nodes, round := round, prods := prods, lin := lin, opens := opens
    gives := gives }
  small : Fintype.card Node ≤ 11446700 ∧ ∀ r, ∑ x, (prods r x).length ≤ 39057356
attribute [instance] Circuit.nodes
@[irreducible] def circuit : Circuit κ := Classical.choice <| by
  obtain ⟨Node, i, round, prods, lin, opens, gives, -, -, a, b, c⟩ := built κ
  exact ⟨⟨Node, i, round, prods, lin, opens, gives, a, b, c⟩⟩
@[reducible] def design : Design 9 :=
  { bare κ with
    times := Sizes.schedule 3 28, Node := (circuit κ).Node, nodes := (circuit κ).nodes, round := (circuit κ).round
    prods := (circuit κ).prods, lin := (circuit κ).lin, opens := (circuit κ).opens, gives := (circuit κ).gives }
instance : (design κ).setting.Chosen := ⟨κ.plus⟩

theorem setting_ok : (design κ).setting.Ok :=
  let h := SeedEngine.Witness.Paired.ok κ.sizes
  ⟨h.one, h.within, h.field, h.char, h.order, h.pointE, h.slotE, h.pointQ, h.slotQ, h.free, h.sizes⟩
theorem paired : (design κ).setting.Paired 256 :=
  let h := SeedEngine.Witness.Paired.paired κ.sizes
  ⟨h.two, h.odd, h.star, h.digest, h.mac⟩
theorem times_ok : (Sizes.schedule 3 28).Ok := ⟨fun F => by cases F <;> decide, by decide⟩
theorem design_ok : (design κ).Ok :=
  ⟨setting_ok κ, κ.design_ok.rows, fun _ => @ExactSeeds.Witness.circulant_part 9 1 _ _ _ _ _ (_), narrow κ,
    ExactSeeds.Witness.layouts_cover, times_ok, (circuit κ).computes⟩
theorem card_stock : Fintype.card Stock = 11 := (Fintype.card_congr (proxy_equiv% Stock)).symm.trans (by decide)
theorem places_le : @Fintype.card _ (design κ).setting.places ≤ 2 ^ 28 := by
  have a : Fintype.card Part = 3 := by decide
  have b := (circuit κ).small.1
  change Fintype.card (Place 49161 Cols (circuit κ).Node) ≤ _
  rw [Fintype.card_congr (proxy_equiv% Place 49161 Cols (circuit κ).Node).symm]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, card_stock,
    Fintype.card_congr (proxy_equiv% Opening 49161).symm, sum_const, card_univ, smul_eq_mul, a, Fintype.card_bool,
    Fintype.card_option, ZMod.card]
  omega
theorem lines_le : Fintype.card (design κ).setting.Line ≤ 2 ^ 29 := (SeedEngine.Witness.card_line _).trans
  ((Nat.add_le_add (places_le κ) (by decide : Fintype.card Empty + (2 + Fintype.card (Fin 9) * (SeedEngine.parts 28 + 1)) ≤ 2 ^ 28)))
theorem room : Room (design κ) := by
  refine ⟨setting_ok κ, (by decide : 2 * 4 + 1 ≤ Fintype.card (Fin 9)), ⟨times_ok, (by decide : 49 + 4 ≤ 141)⟩, (circuit κ).rounds, ?_,
    (lines_le κ).trans ((by decide : 2 ^ 29 ≤ 2 ^ 30).trans_eq (Fintype.card_fin _).symm)⟩
  rw [card_leaf, (card_num _).trans (by decide : 11 * (49161 * Fintype.card Cols) + 49161 * 4 = 9930522)]
  let m := SeedEngine.Witness.both.modulus
  exact (by decide : 9930522 * 23 + (∑ b : Bool, (m b).sums * (m b).nbits + ∑ b : Bool, (m b).sums * (m b).kbits) ≤ 2 ^ 28)

/-! ## Orders and a profile -/

/-- The first request, and the second, which carries the kept parts of another batch. -/
def request (second : Bool) : BatchReq 9 :=
  ⟨univ, none, if second then 0 else 32, 32, 32, (List.range 32).map fun i => ((if second then 1 else 0, i), (0, i))⟩
/-- Holder `i` deals entry `i` of each vector, holders 0 to 3 lead each place of a gate, and holder 4 is the further sender. -/
def plain (second : Bool) (rid : Digest) : (design κ).Order :=
  ⟨request second, fun d => d.2, fun _ => Fin.castLEEmb (by decide : 4 ≤ 9), fun _ => (4 : Fin 9), fun _ => rid,
    (room κ).frame fun _ _ => False⟩
def order (second : Bool) (rid : Digest) : (design κ).Order := (room κ).framed (plain κ second rid)
/-- Each name gives a request. A carried wire comes from the output that its address names. -/
def profile : (design κ).setting.Profile where
  parse x := let y := order κ x.2.isSome ((x.2.map Prod.fst).getD 0)
    some ⟨program y, x.1, fun _ c => ((x.2.map Prod.snd).getD 0, ((address y c).map (·.tag)).getD (.gate 0))⟩
  read _ _ i := if h : i < Fintype.card (design κ).setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := univ
  width := 10
theorem order_ok (b : Bool) (rid : Digest) : (order κ b rid).Ok where
  hides := ExactSeeds.Proof.rank9
  fits := by
    have a (P) : made (request b) P ≤ 32 := by cases b <;> cases P <;> decide
    have c (P) : (layouts P).slots * made (request b) P ≤ 26 * 32 := Nat.mul_le_mul (by cases P <;> decide) (a P)
    refine ⟨fun s => ?_, (by decide : 1536 * 32 ≤ 49161), fun P => (a P).trans (by decide : 32 ≤ 49161)⟩
    cases s with
    | nonce =>
      have k : (order κ b rid).r.kept ≤ 32 ∧ (order κ b rid).r.fresh ≤ 32 := ⟨a .kept, a .fresh⟩
      exact (Nat.add_le_add_right (if_pos k).le 9).trans (show _ ≤ 49161 by omega)
    | round => exact (by decide : 1536 * 32 + 9 ≤ 49161)
    | digit u =>
      have := c u.1
      exact show (1112 * ((layouts u.1).slots * made (request b) u.1) + 999) / 1000 + 50 + 9 ≤ 49161 by omega
    | mask P =>
      have := c P
      exact show (layouts P).slots * made (request b) P + 9 ≤ 49161 by omega
  once k := by
    change (Protocol.partsOf (request b) k).Nodup
    cases b <;> cases k <;> decide
theorem columns : ∀ j : ZMod 9, #{d : Cols | d.2 = j} ≤ 2 := by decide
theorem shape (b : Bool) (rid : Digest) : (program (order κ b rid)).Shape (profile κ) := by
  refine (room κ).framed_shape (fun p hp => ?_) (fun _ d => (d.2.trans_eq (rfl : 4 = (4 : Fin 9).val)).ne ∘ congrArg Fin.val) rfl rfl
    (fun j => (numbers_le (plain κ b rid) (order_ok κ b rid).fits.1 (c := 2) (by convert columns j using 2; congr)).trans
      (show 11 * (49161 / 9 * 2) + 49161 * 4 ≤ 2 ^ 20 by decide))
    (by decide : 0 < 9) ((Nat.add_le_add_left ((circuit κ).small.2 _) _).trans_lt
      (by decide : 384 * 49161 + Fintype.card (Fin 9) * SeedEngine.parts 28 + 39057356 < 8 ^ 9))
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have := List.mem_range.1 hi
  exact ⟨show i < 49161 by omega, show i < 49161 by omega⟩
theorem separates (b : Bool) (rid : Digest) : (program (order κ b rid)).Separates := Room.framed_separates _ _
theorem linked (b : Bool) (rid : Digest) : (program (order κ b rid)).Linked :=
  ⟨(0 : Fin 9), mem_filter.2 ⟨mem_univ _, .inr (⟨0, Nat.succ_pos _⟩, 0), by
    rw [owner, if_pos (show 0 < 1536 * (order κ b rid).r.gates from (by decide : 0 < 1536 * 32))]
    rfl⟩⟩
theorem last_eq (b : Bool) (rid : Digest) : (program (order κ b rid)).last = 151 := by
  have : (program (order κ b rid)).height = 9 := sup_const (univ_nonempty_iff.2 ⟨.two⟩) 9
  rw [Setting.Program.last_eq_closing rfl, Setting.Program.closing, this]
  rfl
end ExactSeeds.Prep.Witness.Full
