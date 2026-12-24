import ExactSeeds.SlotBatch.Witness.Orders
import ExactSeeds.Specified.Witness.Streams
import ExactSeeds.Specified.Witness.Without
/-! # Batches of 36 attempts among 25 holders on nine slots, with coins from streams

This is the design of `SlotBatch.Witness.Full` with the orders of `SlotBatch.Witness.Orders`, whose headers list their limits. Answers of the hash now hold
pages, and programs read their coins there. A third request makes gates only, and its program leaves out the ring of the modulus 1021. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness
open Classical Finset Function Batch Lines Prep Prep.Design SlotBatch.Witness
open Common (Mat q)
open SeedEngine (Setting)
open SeedEngine.Witness (Digest)
open ExactSeeds.Witness (layouts chain25 chain25_forms)
open ExactSeeds.Prep.Sizes (schedule carries)
open SlotBatch.Witness.Full (Cols block paired most most_le times_ok code code_injective request holder made_le attempt columns)
open ExactSeeds.Joined.Specified.Witness (Tail Codes twoCode oddCode residueCode odd_le number_read without shape_without)
open ExactSeeds.Joined.Witness.Blocks (card_rings card_sums)
open scoped BigOperators

/-- The program of an order with another way to read coins. -/
theorem program_reread {N : ℕ} {D : Design N} (K : Codes D.setting) (y : D.Order) :
    program { y with frame := K.reread y.frame } = K.reread (program y) := rfl

/-- The same, without the ring of a modulus. -/
theorem program_without {N : ℕ} {D : Design N} (K : Codes D.setting) (y : D.Order) (m) :
    program { y with frame := without (K.reread y.frame) m } = { without (program y) m with coins := K.coins, expand := K.expand } := rfl
/-- **The order keeps the rules without the ring of the small modulus,** if it has no line modulo 1021 and the check does not fold. -/
theorem framed_without {N : ℕ} {D : Design N} (R : Room D) {y : D.Order} (two : D.large ≠ D.small)
    (none : ∀ s, D.mod s = D.small → D.count y.r s = 0) {X : D.setting.Profile} (h : (program (R.framed y)).Shape X) (used : X.used = univ)
    (flat : D.base.top = 0) (many : 3 * D.base.f + 1 ≤ Fintype.card D.base.H) : (without (program (R.framed y)) D.small).Shape X := by
  have unused (c : Col D.n D.ι) (e : D.mod c.1 = D.small) : ¬ D.Used y.r c := fun ⟨l, u, _⟩ => by
    rw [none _ e] at u
    exact Nat.not_lt_zero _ u
  refine shape_without h used rfl (fun c => c.elim) (fun p c => ?_) (fun j _ l hl ι e k => if_neg fun a => ?_) ?_
    fun c _ o W v s => (if_neg fun f => f (List.length_eq_zero_iff.1 (Nat.le_zero.1 ((h.blocks c).1.trans flat.le)))).mpr many
  · have small : p.ring ≠ .small := by
      rintro e
      cases p <;> try cases e
      exact Nat.not_lt_zero _ (((checked_iff _ _).1 c).1.trans_eq (none (.mask _) rfl))
    change ∃ c, _ ∧ (Room.ways R p.ring c).isSome
    generalize p.ring = s at small
    cases s
    exacts [⟨.two, nofun, rfl⟩, ⟨.odd D.large, fun e => two (SeedEngine.Ring3.odd.inj e), congrArg Option.isSome (dif_pos rfl)⟩,
      absurd rfl small]
  · have m := ι.2.2.trans k
    rw [a] at m
    rcases l with c | x
    · exact unused c m (by by_contra u; simpa [owner, Room.framed, u] using (mem_filter.1 hl).2)
    · exact two m
  · rintro ⟨_, c | l, rfl⟩ k o w e
    · have : side (R.framed y) ⟨_, .inl c, rfl⟩ = .public' D.base.base 0 := if_neg (unused c k)
      change (program (R.framed y)).wire (inSlot _ (side (R.framed y) ⟨_, .inl c, rfl⟩)) o w e = 0
      rw [this]
      exact SeedEngine.Proof.Plain.wire_public _ o w e _ 0
    · exact absurd k two

namespace Batches
variable (κ : Eight) (A : Mat)
/-- The setting with trees of 30 layers, no level, and pages in the answers of the hash. A name holds the salts, and for a request that carries parts the name
and the last digest of their batch. -/
@[reducible] def setting : Setting :=
  { base κ.wide 30 0 143 (2 ^ 30) ((Fin 25 → Digest) × Option (Option (Digest × Digest))) with
    Tail := Tail, tail := inferInstance, tail' := inferInstance }
instance : (setting κ).Chosen := ⟨κ.plus⟩
instance : (base κ.wide 30 0 143 (2 ^ 30) ((Fin 25 → Digest) × Option (Option (Digest × Digest)))).Chosen := ⟨κ.plus⟩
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
  digits r u := 81 * if r.fresh = 0 then 0 else if r.kept = 0 then min 74 (paired u) else paired u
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
theorem narrow : (bare κ A).Narrow := ⟨(by decide : 2 ≤ 4), (by decide : 4 ≤ 6), fun i =>
  ⟨(chain25_forms i).2.1.trans_lt (by decide : 8 < 2 ^ 4), (chain25_forms i).2.2⟩⟩
theorem count_le {r : BatchReq 25} (h : ∀ P, made r P ≤ 36) (s : Stock) : (bare κ A).count r s ≤ most s := by
  cases s with
  | nonce => exact (if_pos ⟨h .kept, h .fresh⟩).trans_le (by split_ifs <;> decide)
  | round => exact Nat.mul_le_mul_left _ (h .low)
  | digit u => exact Nat.mul_le_mul_left _ (by split_ifs; exacts [Nat.zero_le _, min_le_right .., le_rfl])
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
theorem size_le (r s) : (rule κ A).size most r s ≤ (1803711, 5279619) := Full.size_le κ A r s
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
  let h : (base κ.wide 30 0 143 (2 ^ 30) ((Fin 25 → Digest) × Option (Option (Digest × Digest)))).Ok := base_ok κ.wide ..
  ⟨h.one, h.within, h.field, h.char, h.order, h.pointE, h.slotE, h.pointQ, h.slotQ, h.free, h.sizes⟩
theorem setting_paired : (design κ A).setting.Paired 256 :=
  let h : (base κ.wide 30 0 143 (2 ^ 30) ((Fin 25 → Digest) × Option (Option (Digest × Digest)))).Paired 256 := base_paired κ.wide ..
  ⟨h.two, h.odd, h.star, h.digest, h.mac⟩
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
/-- Eight bits or one residue share a slot of a bundle. -/
def lanes : Lanes (design κ A).setting :=
  { lanes := fun | .bit => 8 | _ => 1
    pos := fun | .bit => Nat.succ_pos _ | .large | .small => Nat.one_pos
    name := fun s => bundleName 143 (2 ^ 30) (code s)
    apart := fun h h' =>
      let ⟨a, b, c⟩ := bundleName_some h; let ⟨a', b', c'⟩ := bundleName_some h'
      ⟨code_injective (a.symm.trans a'), b.symm.trans b', c.symm.trans c'⟩
    way := fun
      | .bit, b, c => wayBits κ.wide 30 0 143 (2 ^ 30) Unit b.1 c
      | .large, b, _ => wayResidue κ.wide 30 0 143 (2 ^ 30) Unit true b.1
      | .small, b, _ => wayResidue κ.wide 30 0 143 (2 ^ 30) Unit false b.1
    back := fun
      | .bit, b, c => backBits κ.wide b.1 c
      | .large, b, _ => backResidue κ.wide true b.1
      | .small, b, _ => backResidue κ.wide false b.1
    reads := by
      rintro s r i ⟨t, b⟩ h c hc c' hc' v
      obtain rfl : t = code s := (bundleName_some h).1
      cases s
      · exact back_wayBits κ.wide 30 0 143 (2 ^ 30) Unit hc hc' v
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
theorem ties_le (m) : Fintype.card ((design κ A).setting.Tie m) ≤ 2 ^ 32 := by
  refine (Fintype.card_subtype_le _).trans ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_stock, Fintype.card_option, ZMod.card]
  norm_num
/-- The entries of coins. -/
def codes : Codes (design κ A).setting where
  ring | .two => twoCode | .odd m => oddCode m | .more r => r.elim
  res := residueCode
  star := .one .exponent (.refl _)
  home m := cond m 0 1
  join := .refl _
  entries := ⟨fun | .two => (by decide : Fintype.card Unit ≤ 26) | .odd m => odd_le m | .more r => r.elim, fun _ => Fintype.card_unit.le,
    Fintype.card_unit.le⟩
  sizes := ⟨card_rings, (Fintype.card_fin _).le, Fintype.card_unit.le, card_sums, ties_le κ A⟩

/-! ## Orders and a profile -/

variable (lever : Bool)
/-- The slots of Table 1. Each output goes out in one slot. The bits of `w₁` go out spread too, and so do the parts of nonces under lever (b). -/
def slots (r : BatchReq 25) (turn : ℕ) : (design κ A).Slots where
  place
    | .enter x => slot x.1.2.1
    | .node x => (circuit κ A).node x
    | .opens x => (pattern κ A).opening r x
    | .diff l => slot (l / 1536 + turn)
    | .power (P, _) l _ => slot (l / (layouts P).slots + l % (layouts P).slots)
    | .sum l => slot (9 * (l % 1536) / 1536)
  carried a := slot (a + turn)
  number := Sum.elim (fun c => slot c.2.1) fun x => slot (9 * (x.1 % 1536) / 1536)
  tie := Sum.elim (fun c => slot c.2.1) fun l => slot (9 * (l % 1536) / 1536)
  holds
    | .part fresh i t, s => s = slot (i + turn) ∨ lever ∧ s = slot (9 * (if fresh then 768 + t.val else t.val) / 1280)
    | .gate l, s => s = slot (9 * (l % 1536) / 1536)
    | .scaled l, s => lever ∧ s = slot (9 * (l % 1536) / 1536)
    | .w1 l e, s => s = slot (l / 1536) ∨ s = slot (4 * (l % 1536) + e)
    | .vector (P, _) l _, s | .zeta P l, s => s = slot (l / (layouts P).slots + l % (layouts P).slots)
    | .table P l .., s | .lam P l, s => s = slot (l / (layouts P).slots)
/-- The rule for slots, which spreads `x` and `y` under lever (b) only. -/
@[reducible] def ruled : (design κ A).Pattern := { pattern κ A with spread := if lever then (pattern κ A).spread else none }
/-- Holder `i` deals entry `i` of each vector, and the leaders and the further sender of a gate turn from place to place. -/
def plain (second : Bool) (rid : Digest) (turn : ℕ) : (design κ A).Order where
  r := request second
  dealer d := d.2
  leader l := ⟨fun d => holder (l + d), fun a b h => Fin.ext (by
    have : a.val < 8 := a.2
    have : b.val < 8 := b.2
    have := congrArg Fin.val h
    simp only [holder] at this
    omega)⟩
  further l := holder (l + 8)
  source _ := rid
  frame := (room κ A).blank
  slots := slots κ A lever (request second) turn
def framed (second : Bool) (rid : Digest) (turn : ℕ) : (design κ A).Order := (room κ A).framed (plain κ A lever second rid turn)
/-- The frame names the rings of Verdict and reads its coins from the stream. -/
def order (second : Bool) (rid : Digest) (turn : ℕ) : (design κ A).Order :=
  { framed κ A lever second rid turn with frame := (codes κ A).reread (framed κ A lever second rid turn).frame }
theorem program_order (b rid turn) : program (order κ A lever b rid turn) = (codes κ A).reread (program (framed κ A lever b rid turn)) :=
  program_reread _ _
/-- A request for 36 gates only. -/
def bareGates : (design κ A).Order :=
  { plain κ A lever false 0 0 with r := ⟨univ, none, 0, 0, 36, []⟩, slots := slots κ A lever ⟨univ, none, 0, 0, 36, []⟩ 0 }
/-- Its frame also leaves out the ring of the modulus 1021. -/
def gates : (design κ A).Order :=
  { (room κ A).framed (bareGates κ A lever) with frame := without ((codes κ A).reread ((room κ A).framed (bareGates κ A lever)).frame) false }
theorem program_gates : program (gates κ A lever) = { without (program ((room κ A).framed (bareGates κ A lever))) false with
    coins := (codes κ A).coins, expand := (codes κ A).expand } := program_without _ _ _
/-- The order that a name asks for. -/
def asked : Option (Option (Digest × Digest)) → (design κ A).Order
  | none => gates κ A lever
  | some x => order κ A lever x.isSome ((x.map Prod.fst).getD 0) 0
/-- The output that a carried wire comes from: the part that its address names, in the slot of its attempt. -/
def origin (y : (design κ A).Order) (c : Fin 55575 × Fin 1280) : Out 55575 × Fin 9 :=
  (((address y c).map (·.tag)).getD (.gate ⟨0, Nat.succ_pos _⟩), y.slots.carried c.1)
/-- Each name gives a request. -/
def profile : (design κ A).setting.Profile where
  parse x := let y := asked κ A lever x.2
    some ⟨program y, x.1, fun _ c => ((x.2.join.map Prod.snd).getD 0, origin κ A y c)⟩
  read _ _ i := if h : i < Fintype.card (design κ A).setting.Msg then some ((Fintype.equivFin _).symm ⟨i, h⟩) else none
  used := univ
  rowed := univ
  width := 26

variable (b : Bool) (rid : Digest) (turn : ℕ)
theorem order_ok : (order κ A lever b rid turn).Ok where
  hides := ExactSeeds.Proof.rank25.1
  fits := ⟨fits κ A (made_le b), (by decide : 1536 * 36 ≤ 55575), fun P => (made_le b P).trans (by decide : 36 ≤ 55575),
    (by decide : 0 < 55575)⟩
  once k := by
    change (Protocol.partsOf (request b) k).Nodup
    cases b <;> cases k <;> decide
theorem apart (l d) : (plain κ A lever b rid turn).leader l d ≠ (plain κ A lever b rid turn).further l := fun h => by
  have : d.val < 8 := d.2
  have : (l.val + d.val) % 25 = (l.val + 8) % 25 := congrArg Fin.val h
  omega
/-- **The orders keep to Table 1.** -/
theorem table : (framed κ A lever b rid turn).Table (ruled κ A lever) (circuit κ A).node where
  entered _ := ⟨rfl, rfl⟩
  bits := ⟨fun _ => rfl, fun _ => rfl⟩
  residues a p hp := by
    obtain ⟨-, rfl⟩ := attempt b hp
    refine ⟨fun l e => congrArg (fun n => slot (n + turn)) e, fun fresh i t e => .inl (congrArg (fun n => slot (n + turn)) ?_)⟩
    cases fresh <;> exact (Prod.mk.inj e).2
  ahead _ _ := ⟨_, fun _ => .inl rfl⟩
  digits _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  masks _ _ := ⟨⟨_, rfl⟩, rfl, fun _ _ => rfl⟩
  tops _ _ := ⟨.inl rfl, fun _ h => Option.some.inj h ▸ .inr rfl⟩
  gates _ := ⟨rfl, rfl⟩
  spread _ h :=
    let ⟨l, e⟩ := Option.ite_none_right_eq_some.1 h
    Option.some.inj e ▸ ⟨fun _ => ⟨⟨l, rfl⟩, rfl⟩, fun _ _ _ => .inr ⟨l, rfl⟩⟩
  packed := (room κ A).framed_packed _ (apart κ A lever b rid turn)
theorem shape : (program (order κ A lever b rid turn)).Shape (profile κ A lever) := by
  rw [program_order]
  refine (codes κ A).shape ?_ rfl
  refine (room κ A).framed_shape Prep.Proof.inSlots (table κ A lever b rid turn) (fun p hp => ?_) (apart κ A lever b rid turn) rfl rfl
    (fun j => (numbers_le (plain κ A lever b rid turn) (order_ok κ A lever b rid turn).fits.1 (c := 2)
      (by convert columns j using 2; congr)).trans (show 11 * ((55575 / 25 + 1) * 2) + 55575 * 8 ≤ 2 ^ 20 by decide))
    ((if_pos rfl).mpr (by decide : 3 * 8 + 1 ≤ Fintype.card (Fin 25)))
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have := List.mem_range.1 hi
  exact ⟨show i < 55575 by omega, show i < 55575 by omega⟩
theorem gates_table : ((room κ A).framed (bareGates κ A lever)).Table (ruled κ A lever) (circuit κ A).node where
  entered _ := ⟨rfl, rfl⟩
  bits := ⟨fun _ => rfl, fun _ => rfl⟩
  residues _ _ hp := nomatch hp
  ahead _ _ := ⟨_, fun _ => .inl rfl⟩
  digits _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  masks _ _ := ⟨⟨_, rfl⟩, rfl, fun _ _ => rfl⟩
  tops _ _ := ⟨.inl rfl, fun _ h => Option.some.inj h ▸ .inr rfl⟩
  gates _ := ⟨rfl, rfl⟩
  spread _ h :=
    let ⟨l, e⟩ := Option.ite_none_right_eq_some.1 h
    Option.some.inj e ▸ ⟨fun _ => ⟨⟨l, rfl⟩, rfl⟩, fun _ _ _ => .inr ⟨l, rfl⟩⟩
  packed := (room κ A).framed_packed _ (apart κ A lever false 0 0)
theorem gates_ok : (gates κ A lever).Ok where
  hides := ExactSeeds.Proof.rank25.1
  fits := ⟨fits κ A (r := ⟨univ, none, 0, 0, 36, []⟩) fun P => by cases P <;> exact Nat.zero_le _, (by decide : 1536 * 36 ≤ 55575),
    fun P => by cases P <;> exact Nat.zero_le _, (by decide : 0 < 55575)⟩
  once k := by cases k <;> exact List.nodup_nil
theorem gates_shape : (program (gates κ A lever)).Shape (profile κ A lever) := by
  have many : 3 * 8 + 1 ≤ Fintype.card (Fin 25) := by decide
  have h := framed_without (room κ A) (y := bareGates κ A lever) (X := profile κ A lever) nofun (fun s e => by
      rcases s with _ | _ | _ | (_ | _ | _) <;> first | rfl | cases e)
    ((room κ A).framed_shape Prep.Proof.inSlots (gates_table κ A lever) (fun _ h => absurd h List.not_mem_nil) (apart κ A lever false 0 0) rfl rfl
      (fun j => (numbers_le (bareGates κ A lever) (gates_ok κ A lever).fits.1 (c := 2) (by convert columns j using 2; congr)).trans
        (show 11 * ((55575 / 25 + 1) * 2) + 55575 * 8 ≤ 2 ^ 20 by decide)) ((if_pos rfl).mpr many)) rfl rfl many
  rw [program_gates]
  exact (codes κ A).shape_named h
theorem gates_separates : (program (gates κ A lever)).Separates :=
  SeedEngine.Proof.Plain.pairsSeparate _ _ (fun _ _ _ _ _ h => (Room.pairing (room κ A)).injective (congrArg Prod.fst h)) fun _ _ _ => isUnit_one
theorem gates_linked : (program (gates κ A lever)).Linked :=
  ⟨holder 0, mem_filter.2 ⟨mem_univ _, .inr (⟨0, Nat.succ_pos _⟩, (0 : Fin 8)), by
    rw [owner, if_pos (show 0 < 1536 * (gates κ A lever).r.gates from (by decide : 0 < 1536 * 36))]
    rfl⟩⟩
theorem separates : (program (order κ A lever b rid turn)).Separates :=
  program_order κ A lever b rid turn ▸ (codes κ A).separates (Room.framed_separates _ _)
theorem linked : (program (order κ A lever b rid turn)).Linked :=
  ⟨holder 0, mem_filter.2 ⟨mem_univ _, .inr (⟨0, Nat.succ_pos _⟩, (0 : Fin 8)), by
    rw [owner, if_pos (show 0 < 1536 * (order κ A lever b rid turn).r.gates from (by decide : 0 < 1536 * 36))]
    rfl⟩⟩
theorem last_eq : (program (order κ A lever b rid turn)).last = 142 := by
  have : (program (order κ A lever b rid turn)).height = 0 := sup_const (univ_nonempty_iff.2 ⟨.two⟩) 0
  rw [Setting.Program.last_eq_closing rfl, Setting.Program.closing, this]
  rfl
theorem gates_last : (program (gates κ A lever)).last ≤ 142 := by
  have h : (program (gates κ A lever)).height ≤ 0 := Finset.sup_le fun c _ => by
    show (if c = .odd false then [] else List.replicate 0 8).length ≤ _
    split_ifs <;> simp
  have d : (program (gates κ A lever)).depth = 142 := rfl
  rw [Setting.Program.last_eq_closing rfl, Setting.Program.closing, d]
  split_ifs <;> omega
theorem rounds_le (x) : (program (asked κ A lever x)).last ≤ 142 := by
  rcases x with _ | x
  exacts [gates_last .., (last_eq ..).le]

/-! ## The picker -/

/-- The order that a program names. It is the second one if the program carries its first coefficient, with the name in the address of
this coefficient, and the third one if the program leaves out a ring. -/
def read (P : (design κ A).setting.Program) : (design κ A).Order :=
  let a := P.reads .large (⟨0, Nat.succ_pos _⟩, 0)
  if P.rings = some univ then order κ A lever a.isSome ((a.map (·.rid)).getD 0) 0 else gates κ A lever
theorem read_cases (P) : (∃ b rid, read κ A lever P = order κ A lever b rid 0) ∨ read κ A lever P = gates κ A lever := by
  unfold read
  split_ifs
  exacts [.inl ⟨_, _, rfl⟩, .inr rfl]
def picker : (design κ A).Picker where
  get P := if program (read κ A lever P) = P then some (read κ A lever P) else none
  ok P y e := by
    split_ifs at e with h
    cases e
    refine ⟨?_, h⟩
    obtain ⟨_, _, e⟩ | e := read_cases κ A lever P <;> rw [e]
    exacts [order_ok .., gates_ok ..]
theorem no_reads (s c) : (program (order κ A lever false rid turn)).reads s c = none := by
  refine congrArg (Option.map _) (if_neg fun ⟨_, lt, ne⟩ => ne ?_)
  change (if _ then ((request false).attempts.getD c.1 default).1.1 else ((request false).attempts.getD c.1 default).2.1) = 0
  rw [List.getD_eq_getElem _ _ (show c.1.val < (request false).attempts.length from lt)]
  simp [request]
/-- What the second request carries: the kept part with the number of the attempt, from the slot of the attempt. -/
theorem reads_iff {s c a} : (program (order κ A lever true rid turn)).reads s c = some a ↔ s = .large ∧ c.1.val < 36 ∧
    ∃ h : c.2.val < 768, a = ⟨rid, .part false c.1 ⟨c.2, h⟩, slot (c.1 + turn), ∅⟩ := by
  obtain ⟨i, t⟩ := c
  have p (hi : i.val < 36) : (order κ A lever true rid turn).r.attempts.getD i default = ((1, i.val), (0, i.val)) := by
    rw [List.getD_eq_getElem _ _ (show i.val < (order κ A lever true rid turn).r.attempts.length from hi)]
    exact List.getElem_map _ |>.trans (by simp)
  have c : Carries (order κ A lever true rid turn) (i, t) ↔ i.val < 36 ∧ t.val < 768 := and_congr_right fun hi => by
    simp only [p hi]
    split_ifs with h <;> simp [h]
  have e (hi : i.val < 36) (ht : t.val < 768) : address (order κ A lever true rid turn) (i, t) =
      some ⟨rid, .part false i ⟨t, ht⟩, (0 : Fin 9), ∅⟩ := by
    simp only [address, p hi, ht, if_true, decide_eq_false ht.not_ge, Nat.mod_eq_of_lt ht]
    exact dif_pos i.2
  change Option.map _ (if _ then _ else none) = _ ↔ _
  split_ifs with h
  · obtain ⟨hi, ht⟩ := c.1 h.2
    rw [e hi ht]
    exact ⟨fun k => ⟨h.1, hi, ht, (Option.some.inj k).symm⟩, fun ⟨_, _, _, k⟩ => congrArg some k.symm⟩
  · exact ⟨nofun, fun ⟨x, y, z, _⟩ => (h ⟨x, c.2 ⟨y, z⟩⟩).elim⟩
theorem get_order (h : b = false → rid = 0) : (picker κ A lever).get (program (order κ A lever b rid 0)) = some (order κ A lever b rid 0) := by
  have : read κ A lever (program (order κ A lever b rid 0)) = order κ A lever b rid 0 := by
    have all (b rid) : (program (order κ A lever b rid 0)).rings = some univ := rfl
    cases b
    · simp only [read, no_reads, h rfl, all, if_true]
      rfl
    · simp only [read, all, if_true, (reads_iff κ A lever rid 0 (c := (⟨0, Nat.succ_pos _⟩, 0))).2 ⟨rfl, Nat.succ_pos _, Nat.succ_pos _, rfl⟩]
      rfl
  exact (if_pos (congrArg program this)).trans (congrArg some this)
theorem gates_rings : (program (gates κ A lever)).rings = some (univ.erase (.odd false)) := rfl
theorem get_gates : (picker κ A lever).get (program (gates κ A lever)) = some (gates κ A lever) := by
  have : read κ A lever (program (gates κ A lever)) = gates κ A lever := if_neg fun e =>
    notMem_erase _ _ ((Option.some.inj ((gates_rings κ A lever).symm.trans e)).symm ▸ mem_univ (SeedEngine.Ring3.odd false))
  exact (if_pos (congrArg program this)).trans (congrArg some this)
theorem asked_good (x) : let P := program (asked κ A lever x)
    (picker κ A lever).get P = some (asked κ A lever x) ∧ P.Shape (profile κ A lever) ∧ P.Separates ∧ P.Linked ∧ P.targets = P.preparers := by
  rcases x with _ | x
  exacts [⟨get_gates .., gates_shape .., gates_separates _ _ _, gates_linked .., rfl⟩,
    ⟨get_order κ A lever _ _ (by cases x <;> simp), shape .., separates _ _ _ _ _ _, linked .., rfl⟩]
theorem rings : (design κ A).setting.Rings 256 (profile κ A lever).used := ⟨.inl rfl, fun r => r.elim⟩
theorem serves : (picker κ A lever).Serves (profile κ A lever) := by
  refine ⟨(by decide : 2 ≤ 26), ⟨.two, mem_univ _⟩, Subset.rfl, fun x z h => ?_⟩
  cases h
  obtain ⟨a, b, c, -⟩ := asked_good κ A lever x.2
  exact ⟨(SeedEngine.Witness.Pair.card_fields (S := (design κ A).setting) _ _ fun _ _ => rfl).trans_eq
    (congrArg (· + 1) (Fintype.card_fin 25)), a.trans_ne (Option.some_ne_none _), b, c⟩
theorem least : ∀ c ∈ (profile κ A lever).used, q ^ 11 ≤ SeedEngine.residues ((design κ A).setting.ring c).Λ :=
  SeedEngine.Proof.least_paired (setting_paired κ A) (rings κ A lever)
theorem wide : (codes κ A).Wide :=
  ⟨fun _ => nofun, fun m _ => by cases m <;> exact nofun, by rintro (_ | (_ | _) | ⟨⟨⟩⟩) _ <;> exact nofun⟩
theorem follows (x) : SeedEngine.Specified.Follows (codes κ A).courses (program (asked κ A lever x)) ∧
    (program (asked κ A lever x)).rings ≠ none := by
  rcases x with _ | x
  · exact ⟨(codes κ A).follows rfl rfl, (gates_rings κ A lever).trans_ne nofun⟩
  · rw [asked, program_order]
    exact (codes κ A).follows_reread _
theorem read_write (P r) (m : (design κ A).setting.Msg) :
    (profile κ A lever).read P r (Fintype.equivFin (design κ A).setting.Msg m : ℕ) = some m := by
  dsimp only [profile]
  exact number_read m
end Batches
end ExactSeeds.SlotBatch.Joined.Specified.Witness
