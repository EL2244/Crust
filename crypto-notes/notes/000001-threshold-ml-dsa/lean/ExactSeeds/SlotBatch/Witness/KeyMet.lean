import ExactSeeds.SlotBatch.Witness.KeyFrame
import ExactSeeds.SlotBatch.Witness.Base
import ExactSeeds.SlotBatch.Proof.Prep.KeyHonest
import ExactSeeds.Prep.Witness.Carries
import ExactSeeds.Prep.Proof.KeyGatesTop
import ExactSeeds.Proof.LinesRankCycle
import ExactSeeds.Witness.LinesHidden
/-! # Key generation among 25 holders, with eight corrupt and nine slots

The code is the circulant one among 25 holders, with 126 groups of lines. The straight-line program is chosen among all programs of the
stated size, and its wiring is not written. Places go to the nine slots in turn, so gates read bits from other slots, and all kept and
open places travel in bundles. The check does not fold. The key goes out in any given slots. Ties modulo 1021 take quotients of 43 bits. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Wide
open Classical Finset Function KeyBatch Lines Key.Design Framed
open Common (Mat Rho q mean ind)
open SeedEngine (Setting)
open SeedEngine.Setting (Call Counts real bound)
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key (schedule)
open ExactSeeds.Witness (chain25 chain25_forms)
open SlotBatch.Witness
open scoped BigOperators ENNReal

/-- The columns of the code. -/
abbrev Cols := Option (Fin 1) × ZMod 25
variable (κ : Eight) (expandA : Rho → Mat) (again : Bool)
/-- The setting, with trees of 19 layers, no level, and bundles for 71 rounds. An input is a list of salts. -/
abbrev ground : Setting := base κ.wide 19 0 71 (2 ^ 20) (Fin 25 → SeedEngine.Witness.Digest)
/-- The design before its rounds and its straight-line program. -/
@[reducible] def bare : ExactSeeds.Prep.Key.Design where
  base := ground κ
  chosen := ⟨κ.plus⟩
  large := true
  small := false
  toQ := ZMod.ringEquivCongr rfl
  toP := ZMod.ringEquivCongr rfl
  expandA := expandA
  c := 6308
  g := 630
  M := 25
  n := 126
  ι := Cols
  Node := Empty
  E := code25.E
  chain := chain25
  takes := ExactSeeds.Witness.firstPart 25 1
  times := ⟨0, 0, 0, 0, 0, 0⟩
  round := Empty.elim
  prods := Empty.elim
  lin := Empty.elim
  opens _ := ⟨0, 0⟩
theorem most (i : ZMod 25) : ((chain25 i).most 10 + 15) / 2 ^ 10 ≤ 19 :=
  (Nat.div_le_div_right (Nat.add_le_add_left (by decide : 15 ≤ 1024) _)).trans (chain25_forms i).2.2
theorem size_bare : (bare κ expandA).size = 312550 := by
  obtain ⟨-, -, -, ⟨a, b⟩, -⟩ := ExactSeeds.Prep.Witness.codes_carries
  have : ∑ F, ((bare κ expandA).count F + 25 - 1) / 25 * ExactSeeds.Prep.Sizes.carries chain25 (width F) =
      26 * ExactSeeds.Prep.Sizes.carries chain25 23 + 126 * ExactSeeds.Prep.Sizes.carries chain25 10 :=
    (sum_pair (a := KeyBatch.Family.wide) (b := .small) (by decide)).trans (by simp [ExactSeeds.Prep.Key.Design.count, width])
  exact (congrArg (· + 20 * 630 + 29 * (630 * 5)) this).trans (by rw [a, b])
/-- A straight-line program with its claims. -/
structure Circuit where
  Node : Type
  nodes : Fintype Node
  round : Node → ℕ
  prods : Node → List (Lin 6308 630 (In 126 Cols ⊕ Node) × Lin 6308 630 (In 126 Cols ⊕ Node))
  lin : Node → Lin 6308 630 (In 126 Cols ⊕ Node)
  opens : Opening 630 → Lin 6308 630 (In 126 Cols ⊕ Node)
  times : schedule.Ok ∧ schedule.tied + 4 ≤ schedule.depth
  rounds : ∀ x, 1 ≤ round x ∧ round x ≤ schedule.depth
  computes : ExactSeeds.Prep.Key.Design.Computes { bare κ expandA with
    times := schedule, Node := Node, nodes := nodes, round := round, prods := prods, lin := lin, opens := opens }
  small : Fintype.card Node ≤ 312550 ∧ ∑ x, (prods x).length ≤ 312550
attribute [instance] Circuit.nodes
@[irreducible] def circuit : Circuit κ expandA := Classical.choice <| by
  obtain ⟨Node, i, round, prods, lin, opens, times, late, rounds, computes, small⟩ :=
    ExactSeeds.Prep.Key.Gated.sized (bare κ expandA) most
  rw [size_bare] at small
  exact ⟨⟨Node, i, round, prods, lin, opens, ⟨times, late⟩, rounds, computes, small⟩⟩
/-- The design with its rounds and its straight-line program. -/
@[reducible] def design : Design :=
  { bare κ expandA with
    times := schedule, Node := (circuit κ expandA).Node, nodes := (circuit κ expandA).nodes, round := (circuit κ expandA).round
    prods := (circuit κ expandA).prods, lin := (circuit κ expandA).lin, opens := (circuit κ expandA).opens, again := again }
theorem design_ok : (design κ expandA again).Ok :=
  letI : (ground κ).Chosen := ⟨κ.plus⟩
  let s := base_ok κ.wide 19 0 71 (2 ^ 20) (Fin 25 → SeedEngine.Witness.Digest)
  { setting := @Setting.Ok.mk _ (_) s.one s.within s.field s.char s.order s.pointE s.slotE s.pointQ s.slotQ s.free s.sizes
    rows i := (chain25_forms i).1
    unit F := by cases F <;> exact @ExactSeeds.Witness.circulant_part 25 1 _ _ _ _ _ (_)
    most i := ⟨(chain25_forms i).2.1.trans_le (by decide : 8 ≤ 126), most i⟩
    fits := (by decide : 630 * 5 ≤ 25 * 126), times := (circuit κ expandA).times.1, computes := (circuit κ expandA).computes }
theorem paired : (design κ expandA again).setting.Paired 256 :=
  let p := base_paired κ.wide 19 0 71 (2 ^ 20) (Fin 25 → SeedEngine.Witness.Digest)
  ⟨p.two, p.odd, p.star, p.digest, p.mac⟩

/-! ## Bundles and room -/

/-- The ring of the messages of a kind. -/
@[reducible] def carried : Ring → Option Bool | .bit => none | .large => some true | .small => some false
/-- Eight bits share a slot of a bundle, and a residue has a slot of its own. -/
def lanes : Lanes (design κ expandA again).setting where
  lanes | .bit => 8 | _ => 1
  pos s := by cases s <;> exact Nat.succ_pos _
  name s := bundleName 71 (2 ^ 20) (carried s)
  apart {s _ _ s' _ _ _} h h' := by
    obtain ⟨a, b, c⟩ := bundleName_some h
    obtain ⟨a', b', c'⟩ := bundleName_some h'
    refine ⟨?_, b.symm.trans b', c.symm.trans c'⟩
    have := a.symm.trans a'
    cases s <;> cases s' <;> first | rfl | cases this
  way
    | .bit, b, c => wayBits κ.wide 19 0 71 _ _ b.1 c
    | .large, b, _ => wayResidue κ.wide 19 0 71 _ _ true b.1
    | .small, b, _ => wayResidue κ.wide 19 0 71 _ _ false b.1
  back
    | .bit, b, c => backBits κ.wide b.1 c
    | .large, b, _ => backResidue κ.wide true b.1
    | .small, b, _ => backResidue κ.wide false b.1
  reads s r i b h c hc c' hc' v := by
    obtain ⟨t, b⟩ := b
    obtain rfl : t = carried s := (bundleName_some h).1
    cases s
    · exact back_wayBits κ.wide 19 0 71 _ _ hc hc' v
    all_goals
      rw [if_pos ((Nat.lt_one_iff.1 hc).trans (Nat.lt_one_iff.1 hc').symm)]
      rfl
theorem places_le : @Fintype.card _ (design κ expandA again).setting.places ≤ 654520 := by
  have a := card_place (c := 6308) (g := 630) (n := 126) (ι := Cols) (Node := (circuit κ expandA).Node)
  have b := (circuit κ expandA).small.1
  have c : Fintype.card (In 126 Cols) = 289800 := by
    have : Fintype.card Family = 2 := rfl
    simp only [Fintype.card_prod, Fintype.card_fin, this, Fintype.card_option, ZMod.card]
  rw [c] at a
  exact a.trans (by omega)
theorem roomy : Roomy (design κ expandA again) (lanes κ expandA again) := by
  have nums : Fintype.card (design κ expandA again).setting.Num = 12600 :=
    (card_num _).trans (by decide : 2 * (126 * Fintype.card Cols) = 12600)
  have places := places_le κ expandA again
  have rows : Fintype.card (design κ expandA again).setting.Line ≤ 659297 := by
    refine (SeedEngine.Witness.card_line _).trans ?_
    have b : Fintype.card (design κ expandA again).setting.Claim = 0 := Fintype.card_empty
    have c : Fintype.card (Fin 25) * (SeedEngine.parts 19 + 1) = 4775 := by decide
    change @Fintype.card _ (design κ expandA again).setting.places + (Fintype.card (design κ expandA again).setting.Claim +
      (2 + Fintype.card (Fin 25) * (SeedEngine.parts 19 + 1))) ≤ _
    omega
  refine ⟨(design_ok ..).setting, (by decide : 2 * 8 + 1 ≤ Fintype.card (Fin 25)), (circuit κ expandA).times,
    (circuit κ expandA).rounds, nums.trans_le (by decide), ?_,
    (if_pos rfl).mpr (by decide : 3 * 8 + 1 ≤ Fintype.card (Fin 25)),
    rows.trans (le_of_le_of_eq (by norm_num) (Fintype.card_fin (2 ^ 32)).symm), fun P all => SeedEngine.Witness.spare_25 _ P rfl
      (Fintype.card_fin 9) (Fintype.card_fin 25) all (Iio (12 : Fin 25)) mem_covers,
    fun s r hr i hi => bundleName_ne (Nat.lt_succ_of_le hr) (hi.trans_le (places.trans (by decide)))⟩
  rw [card_leaf, nums]
  let a := SeedEngine.Witness.both.modulus
  exact (by decide : 12600 * 23 + (∑ b : Bool, (a b).sums * (a b).nbits + ∑ b : Bool, (a b).sums * (a b).kbits) ≤ 2 ^ 19)

/-! ## The order and the profile -/

variable (holds : Ring → Fin 2816 → Fin 9 → Prop)
/-- Places go to the slots in turn, and so do the groups of lines with their numbers and ties. -/
def slots : (design κ expandA again).Slots where
  place p := Fin.ofNat 9 (@Fintype.equivFin _ (design κ expandA again).setting.places p)
  number x := Fin.ofNat 9 x.2.1
  tie x := Fin.ofNat 9 x.2.1
  holds := holds
/-- The order in which each holder deals two columns of each group. -/
def order : (design κ expandA again).Order := framed (roomy κ expandA again) (fun d => d.2) (slots κ expandA again holds)
/-- Numbers write the messages. -/
@[irreducible] def coding (α : Type) [Finite α] : {x : (ℕ → Option α) × (α → ℕ) // ∀ m, x.1 (x.2 m) = some m} :=
  let e := (nonempty_encodable α).some
  ⟨(e.decode, e.encode), e.encodek⟩
/-- Each list of salts names the program of this order. -/
def profile : (design κ expandA again).setting.Profile :=
  { parse x := some ⟨program (order κ expandA again holds), x, fun _ c => c.elim⟩
    read _ _ := (coding (design κ expandA again).setting.Msg).1.1
    used := univ, rowed := univ, width := 25 }
/-- The picker that knows this order. -/
def picker : (design κ expandA again).Picker where
  get P := if P = program (order κ expandA again holds) then some (order κ expandA again holds) else none
  ok P y e := by
    split_ifs at e with a
    cases e
    exact ⟨a.symm, ExactSeeds.Proof.rank25.1⟩
theorem picker_get : (picker κ expandA again holds).get (program (order κ expandA again holds)) = some (order κ expandA again holds) :=
  if_pos rfl
theorem shape : (program (order κ expandA again holds)).Shape (profile κ expandA again holds) :=
  framed_shape _ _ _ rfl rfl fun m => by cases m <;> exact Nat.lt_irrefl 23
theorem separates : (program (order κ expandA again holds)).Separates := framed_separates _ _ _
theorem fields_le (x) : #(Setting.Request.fields ⟨program (order κ expandA again holds), x, fun _ c => c.elim⟩) ≤ 25 :=
  (SeedEngine.Witness.Exact.fields_le (G := (design κ expandA again).setting) _ fun _ c => c.elim).trans_eq (Fintype.card_fin 25)
theorem serves : (picker κ expandA again holds).Serves (profile κ expandA again holds) :=
  ⟨(by decide : 2 ≤ 25), ⟨.two, mem_univ _⟩, Subset.rfl, fun x z e => by
    cases e
    exact ⟨fields_le .., (picker_get ..).trans_ne nofun, shape .., separates κ expandA again holds⟩⟩
theorem rings : (design κ expandA again).setting.Rings 256 (profile κ expandA again holds).used := ⟨.inl rfl, fun r => r.elim⟩
/-- A run has at most 70 rounds before Verdict. -/
theorem last_le : (program (order κ expandA again holds)).last ≤ 70 := framed_last (roomy κ expandA again) _ _
theorem span_eq : (program (order κ expandA again holds)).span = (program (order κ expandA again holds)).depth := by
  unfold Setting.Program.span
  rw [show (program (order κ expandA again holds)).tail = 0 from rfl]
  exact Nat.add_zero _
/-- The key goes out in the given slots. -/
theorem out_ne {s} (hs : s ≠ .bit) {x t} (h : holds s x t) : (program (order κ expandA again holds)).out s (x, t) ≠ none := by
  have e : (program (order κ expandA again holds)).out s (x, t) = Option.map _ (if holds s x t then Option.map _
    (out (order κ expandA again holds) s x) else none) := rfl
  rw [e, if_pos h]
  cases s
  exacts [absurd rfl hs, nofun, nofun]
/-- Control: the key has no output in a slot that is not given. -/
theorem out_none {s x t} (h : ¬ holds s x t) : (program (order κ expandA again holds)).out s (x, t) = none :=
  congrArg (Option.map _) (if_neg h)
/-- The program has dealers, so it runs the link. -/
theorem linked : (program (order κ expandA again holds)).Linked :=
  ⟨(0 : Fin 25), mem_filter.2 ⟨mem_univ _, (.wide, 0, none, 0), (by decide : 25 * 0 < 630), rfl⟩⟩
theorem turns_le {α : Type} [Fintype α] {n : ℕ} (h : Fintype.card α ≤ 9 * n) (s : Fin 9) :
    #{p : α | Fin.ofNat 9 (Fintype.equivFin α p) = s} ≤ n := by
  refine (card_le_card_of_injOn (t := range n) (fun p => (Fintype.equivFin α p).val / 9) (fun p _ => ?_)
    fun p hp p' hp' e => ?_).trans_eq (card_range _)
  · exact mem_coe.2 (mem_range.2 (Nat.div_lt_of_lt_mul ((Fintype.equivFin α p).2.trans_le h)))
  · have a := congrArg Fin.val ((mem_filter.1 (mem_coe.1 hp)).2.trans (mem_filter.1 (mem_coe.1 hp')).2.symm)
    change _ % 9 = _ % 9 at a
    exact (Fintype.equivFin α).injective (Fin.ext (by dsimp only at e; omega))
/-- Each slot holds a ninth of the places, rounded up. -/
theorem slot_le (s : Fin 9) : #{p | (program (order κ expandA again holds)).maskSlot p = s} ≤ 72725 := by
  have := @turns_le _ (design κ expandA again).setting.places 72725 ((places_le κ expandA again).trans (by norm_num)) s
  convert this
  rfl
/-- With no fold no coin can meet a node. -/
theorem node_le : (program (order κ expandA again holds)).nodeChance ≤ 1 / 2 ^ 220 :=
  (sum_eq_zero fun c _ => by rw [show ((program (order κ expandA again holds)).blocks c).length = 0 from rfl]; simp).trans_le
    zero_le
/-- The honest run. -/
def plan : (design κ expandA again).setting.Plan where
  prog := program (order κ expandA again holds)
  known := Classical.arbitrary _
  lasting _ l := l.elim
  priv _ := ()
  salt := Classical.arbitrary _
  name := id
  source _ c := c.elim
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ _ := 0
  write _ := (coding (design κ expandA again).setting.Msg).1.2
  lead := (0 : Fin 25)
  back := (lanes κ expandA again).value (first (roomy κ expandA again) (fun d => d.2) (slots κ expandA again holds))
theorem plan_fits : (plan κ expandA again holds).Fits (profile κ expandA again holds) :=
  ⟨fun _ _ => rfl, fun _ c => c.elim, fun _ _ => trivial, fun _ l => l.elim, fun _ l => l.elim,
    fun _ m _ _ _ => (coding (design κ expandA again).setting.Msg).2 m,
    fun _ _ h τ => framed_back (roomy κ expandA again) _ _ h τ⟩

/-- **Key generation on nine slots meets the premises.** Take any function in place of ExpandA, any corrupt set within a set of eight among 25
holders, either way to give out the key, and any slots for it. Then a design on the circuits of `Prep.keySized` meets the premises of the
claims on the engine at the sizes with two moduli. All holders prepare, all kept and open places are packed, each slot holds at most
72,725 places, the check does not fold, and a run has at most 70 rounds before Verdict. An honest run gives no key with chance at most `2⁻⁶⁸`. -/
theorem met : ∃ (D : Design) (e : Fin 9 ≃ D.base.σ) (π : D.Picker) (X : D.setting.Profile) (p : D.setting.Plan),
    D.Ok ∧ π.Serves X ∧ D.expandA = expandA ∧ D.again = again ∧ D.c = 6308 ∧ D.g = 630 ∧ Fintype.card D.base.H = 25 ∧ D.base.f = 8 ∧
    #D.base.corrupt = #κ.C ∧ D.setting.Paired 256 ∧ D.setting.Rings 256 X.used ∧ X.width = 25 ∧
    (∀ x z, X.parse x = some z → z.prog = p.prog) ∧ p.prog.preparers = univ ∧ p.prog.targets = univ ∧ p.prog.last ≤ 70 ∧ (∀ c, ¬ p.prog.Folds c) ∧
    (∀ x, p.prog.Checked x → p.prog.bundle x ≠ none) ∧ (∀ s, #{x | p.prog.maskSlot x = s} ≤ 72725) ∧
    (∀ s ≠ .bit, ∀ x t, holds s x t → p.prog.out s (x, e t) ≠ none) ∧ p.Fits X ∧ misses X p (real X) ≤ 1 / 2 ^ 68 := by
  refine ⟨design κ expandA again, .refl _, picker κ expandA again holds, profile κ expandA again holds, plan κ expandA again holds,
    design_ok .., serves .., rfl, rfl, rfl, rfl, Fintype.card_fin 25, rfl, rfl, paired .., rings .., rfl, fun x z e => by cases e; rfl,
    rfl, rfl, last_le .., fun _ f => f rfl, fun _ => framed_packed _ _ _, fun s => by convert slot_le κ expandA again holds s; rfl,
    fun s hs x t => out_ne κ expandA again holds hs,
    plan_fits .., ((Proof.keyPasses _ _ _ (design_ok ..) (serves ..) _ (plan_fits ..)).2 rfl rfl).trans
      ((add_le_add_left (node_le κ expandA again holds) _).trans ?_)⟩
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_pow, ENNReal.toReal_one]
  norm_num
end ExactSeeds.SlotBatch.Prep.Key.Wide
