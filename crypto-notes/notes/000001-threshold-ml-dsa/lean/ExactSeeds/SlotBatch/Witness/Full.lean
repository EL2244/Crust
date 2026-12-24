import ExactSeeds.SlotBatch.Witness.Base
import ExactSeeds.SlotBatch.Witness.Shape
import ExactSeeds.SlotBatch.Witness.Spots
import ExactSeeds.SlotBatch.Proof.Prep.GatesTop
import ExactSeeds.Prep.Witness.Carries
import ExactSeeds.Witness.Dealings
import ExactSeeds.Witness.Batch
import SeedEngine.Witness.ProgramPlainOk
/-! # A design among 25 holders on nine slots, for batches of 36 attempts

Eight holders are corrupt, the code is the circulant one among 25, and the sortings are those of the design. Part `i` of each kind has its
bits in slot `i % 9`, and its test slot `j` has its wires modulo `p` in slot `(i + j) % 9`. Each slot has a stock of nonce lines, and each pair of
slots has one stock of digit lines for all uses, with a margin for drops. The check does not fold. The circuits are shown to
exist, are counted gate by gate and keep to slots. Their wiring is not written.
Dealers of columns do not turn, all 25 holders send each place, and ties modulo 1021 take quotients of 43 bits. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Full
open Classical Finset Function Batch Lines Prep Prep.Design
open Common (Mat q)
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)
open ExactSeeds.Witness (layouts chain25 chain25_forms)
open ExactSeeds.Prep.Sizes (schedule carries)
open scoped BigOperators

/-- The columns of the code. -/
abbrev Cols := Option (Fin 1) × ZMod 25
/-- The lines of a stock that stay together in a slot: those of one attempt, or of one part. -/
def block : Stock → ℕ | .round => 1536 | .mask P => (layouts P).slots | _ => 1
instance (s : Stock) : NeZero (block s) := ⟨by rcases s with _ | _ | _ | _ | _ | _ <;> first | decide | exact one_ne_zero⟩
/-- The digit lines for each pair of slots. All lie in one stock. -/
def paired (u : Use) : ℕ := if u = (.low, false) then 95 else 0
variable (κ : Eight) (A : Mat)
/-- The setting with trees of 30 layers and no level. A name holds the salts, and for a request that carries parts the name
and the last digest of their batch. -/
@[reducible] def setting : Setting := base κ.wide 30 0 143 (2 ^ 30) ((Fin 25 → Digest) × Option (Digest × Digest))
instance : (setting κ).Chosen := ⟨κ.plus⟩
/-- The design before its straight-line program. A request for more than 36 parts of a kind does not fit. -/
@[reducible] def bare : Design 25 where
  base := setting κ
  chosen := ⟨κ.plus⟩
  large := true
  small := false
  toQ := ZMod.ringEquivCongr rfl
  toP := ZMod.ringEquivCongr rfl
  A := A
  M := 25
  k := 4
  n := 55575
  ι := Cols
  Node := Empty
  E := code25.E
  chain := chain25
  takes := ExactSeeds.Witness.firstPart 25 1
  lay := layouts
  lines r := if r.kept ≤ 36 ∧ r.fresh ≤ 36 then (if r.kept = 0 then 9 * 2550 else 9 * 6175) else 2 ^ 16
  digits r u := 81 * if r.kept = 0 then min 74 (paired u) else paired u
  fill r := Proof.Batch.stocks (coefficients r) (fun x => slot x.2.1) fun l => slot (spot (block .nonce) l / 25)
  seat r := Proof.Batch.stocks (seats r fun P => (layouts P).slots) (fun x => (slot x.2.1, slot (x.2.1 + x.2.2)))
    fun m => (slot (spot (block (.digit (joint m).1)) (joint m).2 / 25), slot ((joint m).2 / 9))
  spot _ s := spot (block s)
  times := schedule 4 28
  round := Empty.elim
  keeps _ _ := True
  prods _ := Empty.elim
  lin _ := Empty.elim
  opens _ _ := ⟨0, 0⟩
  gives _ _ := ⟨0, 0⟩
/-- The rule for slots. The bits of `w₁` go round the slots, and `x`, gates and `y` give each slot a range of places. -/
@[reducible] def rule : (bare κ A).Pattern :=
  ⟨fun _ _ i => slot i, fun _ _ i j => slot (i + j), fun _ _ g => slot g, fun _ _ l => slot (l / 9),
    some fun k e => slot (4 * k + e), some (fun k => slot (9 * k / 1536), fun i => slot (9 * i / 1280))⟩
theorem drops : (rule κ A).Drops := ⟨fun _ => rfl, fun _ => rfl, fun _ l _ => slot_spot (J := 1536) l, fun _ P l _ =>
  slot_spot (J := block (.mask P)) l⟩
/-- The most lines in each stock, and the most groups of a stock in a slot. -/
def most : Stock → ℕ | .nonce => 9 * 6175 | .round => 1536 * 36 | .digit u => 81 * paired u | .mask P => (layouts P).slots * 36
def groups : Stock → ℕ | .nonce => 247 | .round => 246 | .digit u => if u = (.low, false) then 35 else 0 | .mask P => if P = .low then 5 else 3
/-- The blocks of a stock in a slot. -/
def blocks : Stock → ℕ | .nonce => 6175 | .digit u => 9 * paired u | _ => 4
theorem most_le (s : Stock) : most s ≤ block s * (9 * blocks s) ∧ block s * blocks s ≤ 25 * groups s ∧ groups s ≤ 247 := by
  rcases s with _ | _ | ⟨_ | _ | _, _ | _⟩ | _ | _ | _ <;> simp [most, block, blocks, groups, paired] <;> decide
theorem narrow : (bare κ A).Narrow := ⟨(by decide : 2 ≤ 4), (by decide : 4 ≤ 6), fun i =>
  ⟨(chain25_forms i).2.1.trans_lt (by decide : 8 < 2 ^ 4), (chain25_forms i).2.2⟩⟩
theorem count_le {r : BatchReq 25} (h : ∀ P, made r P ≤ 36) (s : Stock) : (bare κ A).count r s ≤ most s := by
  cases s with
  | nonce => exact (if_pos ⟨h .kept, h .fresh⟩).trans_le (by split_ifs <;> decide)
  | round => exact Nat.mul_le_mul_left _ (h .low)
  | digit u => exact Nat.mul_le_mul_left _ (by split_ifs; exacts [min_le_right .., le_rfl])
  | mask P => exact Nat.mul_le_mul_left _ (h P)
theorem within : (bare κ A).Within most := fun r h => count_le κ A fun P => by
  have a : (if r.kept ≤ 36 ∧ r.fresh ≤ 36 then (if r.kept = 0 then 9 * 2550 else 9 * 6175) else 2 ^ 16) ≤ 55575 := (h .nonce).1
  have b : 1536 * r.attempts.length ≤ 55575 := (h .round).1
  have c : r.kept ≤ 36 ∧ r.fresh ≤ 36 := by
    by_contra c
    rw [if_neg c] at a
    omega
  cases P <;> simp only [made] <;> omega
theorem fits {r : BatchReq 25} (h : ∀ P, made r P ≤ 36) : (bare κ A).Fits r := fun s => by
  obtain ⟨a, b, c⟩ := most_le s
  refine ⟨(count_le κ A h s).trans ?_, fun l hl => (spot_lt (hl.trans_le ((count_le κ A h s).trans a)) b).trans_le
    (show _ ≤ 55575 by omega)⟩
  rcases s with _ | _ | ⟨_ | _ | _, _ | _⟩ | _ | _ | _ <;> simp [most, paired] <;> decide
theorem size_le (r s) : (rule κ A).size most r s ≤ (1803711, 5279619) := by
  have line (c l) : (rule κ A).line r c l = slot (l / block c) := slot_spot l
  have g (c) : #((Gates.mine most (rule κ A) r s c).image fun l => (bare κ A).spot r c l / (bare κ A).M) ≤ groups c := by
    convert groups_le (most_le c).1 (most_le c).2.1 s <;> rfl
  have n : #(Gates.mine most (rule κ A) r s .nonce) ≤ 6175 := by
    simp only [Gates.mine, line, block, Nat.div_one]
    exact (card_slot 6175 s).le
  have d (u : Use) : #(Gates.mine most (rule κ A) r s (.digit u)) ≤ 9 * paired u := by
    simp only [Gates.mine, line, block, Nat.div_one, most, show 81 = 9 * 9 from rfl, mul_assoc]
    exact (card_slot _ s).le
  have p (P) : #(Gates.parts most (rule κ A) r s P) ≤ 4 := by
    rw [Gates.parts, show most (.mask P) / ((bare κ A).lay P).slots = 9 * 4 from Nat.mul_div_cancel_left _ (layouts P).pos]
    convert (card_slot 4 s).le <;> rfl
  rw [Gates.size_eq _ _ _ _ ⟨rfl, rfl, rfl⟩]
  refine le_trans (b := ∑ c : Stock, groups c • (carries chain25 c.width, carries chain25 c.width) + 6175 • (20, 20) +
    ∑ u : Use, (9 * paired u) • (15, 15) + (4 • (76562, 658423) + (4 • (14625, 195991) + 4 • (10472, 116222)))) ?_ ?_
  · have le {a b : ℕ} (h : a ≤ b) (x : ℕ × ℕ) : a • x ≤ b • x := nsmul_le_nsmul_left zero_le h
    exact add_le_add (add_le_add (add_le_add (sum_le_sum fun c _ => le (g c) _) (le n _)) (sum_le_sum fun u _ => le (d u) _))
      (add_le_add (le (p _) _) (add_le_add (le (p _) _) (le (p _) _)))
  · obtain ⟨-, -, -, ⟨a, b⟩, -⟩ := ExactSeeds.Prep.Witness.codes_carries
    rw [ExactSeeds.Prep.Gates.sum_stock]
    simp only [Stock.width, a, b]
    decide +kernel
/-- A straight-line program with the slots of its nodes and its claims. -/
structure Circuit where
  Node : Type
  nodes : Fintype Node
  round : Node → ℕ
  prods : BatchReq 25 → Node → List (Lin (In 55575 Cols ⊕ Node) × Lin (In 55575 Cols ⊕ Node))
  lin : BatchReq 25 → Node → Lin (In 55575 Cols ⊕ Node)
  opens : BatchReq 25 → Opening 55575 → Lin (In 55575 Cols ⊕ Node)
  gives : BatchReq 25 → Out 55575 → Lin (In 55575 Cols ⊕ Node)
  node : Node → Fin 9
  rounds : ∀ x, 1 ≤ round x ∧ round x ≤ 142
  computes : Computes { bare κ A with
    Node := Node, nodes := nodes, round := round, keeps := fun _ _ => True, prods := prods, lin := lin, opens := opens
    gives := gives }
  keeps : Pattern.Keeps (D := { bare κ A with
    Node := Node, nodes := nodes, round := round, keeps := fun _ _ => True, prods := prods, lin := lin, opens := opens
    gives := gives })
    ⟨(rule κ A).part, (rule κ A).test, (rule κ A).group, (rule κ A).digit, (rule κ A).top, (rule κ A).spread⟩ fun _ => node
  small : ∀ s, #{x | node x = s} ≤ 1803711 ∧ ∀ r, ∑ x with node x = s, (prods r x).length ≤ 5279619
attribute [instance] Circuit.nodes
@[irreducible] def circuit : Circuit κ A := Classical.choice <| by
  have h := Gates.sized 25 (bare κ A) (rule κ A) most ⟨∅, none, 0, 0, 0, []⟩ (narrow κ A) (within κ A) (drops κ A)
    fun _ _ => ⟨rfl, rfl, rfl⟩
  rw [Gates.sortRounds_eq ⟨rfl, rfl, rfl⟩] at h
  obtain ⟨Node, i, round, prods, lin, opens, gives, node, -, -, a, b, c, d⟩ := h
  exact ⟨⟨Node, i, round, prods, lin, opens, gives, node, a, b, c, fun s =>
    ⟨by convert (d s).1.trans (size_le κ A _ s).1 <;> rfl, fun r => by convert ((d s).2 r).trans (size_le κ A _ s).2 <;> rfl⟩⟩⟩
@[reducible] def design : Design 25 :=
  { bare κ A with
    Node := (circuit κ A).Node, nodes := (circuit κ A).nodes, round := (circuit κ A).round, keeps := fun _ _ => True
    prods := (circuit κ A).prods, lin := (circuit κ A).lin, opens := (circuit κ A).opens, gives := (circuit κ A).gives }
@[reducible] def pattern : (design κ A).Pattern :=
  ⟨(rule κ A).part, (rule κ A).test, (rule κ A).group, (rule κ A).digit, (rule κ A).top, (rule κ A).spread⟩
instance : (design κ A).setting.Chosen := ⟨κ.plus⟩

theorem setting_ok : (design κ A).setting.Ok :=
  let h : (setting κ).Ok := base_ok κ.wide ..
  ⟨h.one, h.within, h.field, h.char, h.order, h.pointE, h.slotE, h.pointQ, h.slotQ, h.free, h.sizes⟩
theorem setting_paired : (design κ A).setting.Paired 256 :=
  let h : (setting κ).Paired 256 := base_paired κ.wide ..
  ⟨h.two, h.odd, h.star, h.digest, h.mac⟩
theorem times_ok : (schedule 4 28).Ok := ⟨fun F => by cases F <;> decide, by decide⟩
theorem design_ok : (design κ A).Ok :=
  ⟨setting_ok κ A, fun i => (chain25_forms i).1, fun _ => @ExactSeeds.Witness.circulant_part 25 1 _ _ _ _ _ (_), narrow κ A,
    ExactSeeds.Witness.layouts_cover, times_ok, (circuit κ A).computes⟩
theorem nodes_le : Fintype.card (circuit κ A).Node ≤ 9 * 1803711 := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := (circuit κ A).node) (t := univ) fun _ _ => mem_univ _]
  exact (sum_le_card_nsmul _ _ _ fun s _ => ((circuit κ A).small s).1).trans (by simp)
theorem prods_le (r) : ∑ x, ((circuit κ A).prods r x).length ≤ 9 * 5279619 := by
  rw [← sum_fiberwise univ (circuit κ A).node]
  exact (sum_le_card_nsmul _ _ _ fun s _ => ((circuit κ A).small s).2 r).trans (by simp)
theorem places_le : @Fintype.card _ (design κ A).setting.places ≤ 2 ^ 30 := by
  have a : Fintype.card Part = 3 := by decide
  have b := nodes_le κ A
  change Fintype.card (Place 55575 Cols (circuit κ A).Node) ≤ _
  rw [Fintype.card_congr (proxy_equiv% ExactSeeds.Prep.Place 55575 Cols (circuit κ A).Node).symm]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, card_stock,
    Fintype.card_congr (proxy_equiv% ExactSeeds.Prep.Opening 55575).symm, sum_const, card_univ, smul_eq_mul, a, Fintype.card_bool,
    Fintype.card_option, ZMod.card]
  omega
/-- The ring of the messages of a kind. -/
def code : Ring → Option Bool | .bit => none | .large => some true | .small => some false
theorem code_injective : Injective code := fun s s' h => by cases s <;> cases s' <;> first | rfl | cases h
/-- Eight bits or one residue share a slot of a bundle. -/
def lanes : Lanes (design κ A).setting :=
  { lanes := fun | .bit => 8 | _ => 1
    pos := fun | .bit => Nat.succ_pos _ | .large | .small => Nat.one_pos
    name := fun s => bundleName 143 (2 ^ 30) (code s)
    apart := fun h h' =>
      let ⟨a, b, c⟩ := bundleName_some h; let ⟨a', b', c'⟩ := bundleName_some h'
      ⟨code_injective (a.symm.trans a'), b.symm.trans b', c.symm.trans c'⟩
    way := fun
      | .bit, b, c => wayBits κ.wide _ _ _ _ _ b.1 c
      | .large, b, _ => wayResidue κ.wide _ _ _ _ _ true b.1
      | .small, b, _ => wayResidue κ.wide _ _ _ _ _ false b.1
    back := fun
      | .bit, b, c => backBits κ.wide b.1 c
      | .large, b, _ => backResidue κ.wide true b.1
      | .small, b, _ => backResidue κ.wide false b.1
    reads := by
      rintro s r i ⟨t, b⟩ h c hc c' hc' v
      obtain rfl : t = code s := (bundleName_some h).1
      cases s
      · exact back_wayBits κ.wide _ _ _ _ _ hc hc' v
      all_goals exact (if_pos ((Nat.lt_one_iff.1 hc).trans (Nat.lt_one_iff.1 hc').symm)).symm }
def room : Room (design κ A) where
  ok := setting_ok κ A
  many := (by decide : 2 * 8 + 1 ≤ Fintype.card (Fin 25))
  spare P h := SeedEngine.Witness.spare_25 _ P rfl (Fintype.card_fin 9) (Fintype.card_fin 25) h (Iio (12 : Fin 25)) mem_covers
  times := ⟨times_ok, (by decide : 49 + 4 ≤ 142)⟩
  rounds := (circuit κ A).rounds
  leaves := by
    rw [card_leaf, (card_num _).trans (by decide : 11 * (55575 * Fintype.card Cols) + 55575 * 8 = 31010850)]
    let m := SeedEngine.Witness.both.modulus
    exact (by decide : 31010850 * 23 + (∑ b : Bool, (m b).sums * (m b).nbits + ∑ b : Bool, (m b).sums * (m b).kbits) ≤ 2 ^ 30)
  pairs := (SeedEngine.Witness.card_line _).trans ((Nat.add_le_add (places_le κ A)
    (by decide : Fintype.card Empty + (2 + Fintype.card (Fin 25) * (SeedEngine.parts 30 + 1)) ≤ 2 ^ 30)).trans
      ((by decide : 2 ^ 30 + 2 ^ 30 ≤ 2 ^ 32).trans_eq (Fintype.card_fin _).symm))
  lanes := lanes κ A
  names _ _ hr _ hi := bundleName_ne (Nat.lt_succ_of_le hr) (hi.trans_le (places_le κ A))
end ExactSeeds.SlotBatch.Witness.Full
