import ExactSeeds.SlotBatch.Statement.Table
import ExactSeeds.SlotBatch.Witness.Bundles
import ExactSeeds.Prep.Witness.Room
/-! # A frame with bundles for the orders of a design

All holders prepare and send, each kind of value is checked in its ring, each row has a weight of its own, trees and levels are as deep
as the setting allows (a setting with no level gives a check that does not fold), and all kept and open places stand in bundles that are
filled slot by slot. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness
open Classical Finset Function Batch Lines Prep Prep.Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Form)
open SeedEngine.Proof.Plain
open ExactSeeds.Prep.Witness (bitInto resInto entries_le_sum)
open scoped BigOperators

variable {N : ℕ} (D : Design N)
instance : Fintype D.setting.Leaf := Fintype.ofEquiv _ (SeedEngine.Proof.Game.Errors.leafEquiv (G := D.setting))
theorem card_stock : Fintype.card Stock = 11 := (Fintype.card_congr (proxy_equiv% ExactSeeds.Prep.Stock)).symm.trans (by decide)
theorem card_num : Fintype.card D.setting.Num = 11 * (D.n * Fintype.card D.ι) + D.n * D.base.f := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_stock]
theorem card_leaf : Fintype.card D.setting.Leaf = Fintype.card D.setting.Num * 23 +
    (∑ m, (D.base.modulus m).sums * (D.base.modulus m).nbits + ∑ m, (D.base.modulus m).sums * (D.base.modulus m).kbits) := by
  rw [← Fintype.card_congr (SeedEngine.Proof.Game.Errors.leafEquiv (G := D.setting)), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod]
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma, sum_const, card_univ, smul_eq_mul]
variable {D} in
/-- The numbers of a dealer with at most `c` columns in each group. -/
theorem numbers_le (y : D.Order) (fits : D.Fits y.r) {c : ℕ} {j} (few : #{d | y.dealer d = j} ≤ c) :
    #((program y).numbers j) ≤ 11 * ((D.n / D.M + 1) * c) + D.n * D.base.f := by
  refine (card_le_card (t := ((univ : Finset Stock) ×ˢ (univ.filter fun g : Fin D.n => g.val < D.n / D.M + 1) ×ˢ
    univ.filter fun d => y.dealer d = j).disjSum univ) fun l hl => ?_).trans ?_
  · rcases l with a | x
    · have e : owner y (.inl a) = some j := (mem_filter.1 hl).2
      simp only [owner] at e
      split_ifs at e with u
      obtain ⟨l, hl, u⟩ := u
      have lt : a.2.1.val ≤ D.n / D.M := u ▸ Nat.div_le_div_right ((fits a.1).2 l hl).le
      simpa [lt] using e
    · simp
  · simp only [card_disjSum, card_product, card_univ, card_stock, Fintype.card_prod, Fintype.card_fin, Fin.card_filter_val_lt]
    gcongr
    exact min_le_right ..
section Roles
variable {D} (y : D.Order) (p : Place D.n D.ι D.Node)
theorem role_eq : (program y).role p = roleIn (G := D.setting) (y.slots.place p) (role y p) := rfl
/-- The places that are kept or open. -/
def Active (r : BatchReq N) : Place D.n D.ι D.Node → Prop
  | .node x => D.keeps r x
  | .opens x => D.InUse r x
  | .diff l => l < D.count r .round
  | .power u l e => l < D.count r (.mask u.1) ∧ 2 ≤ e.val ∧ e.val < 2 ^ u.bits
  | _ => False
theorem checked_iff : (program y).Checked p ↔ Active y.r p := by
  have key : match role y p with | .kept .. | .opened .. => Active y.r p | _ => ¬ Active y.r p := by
    cases p <;> simp only [role] <;> (try split_ifs) <;> simp_all [Active]
  unfold Setting.Program.Checked Setting.Program.Opens
  rw [role_eq]
  generalize role y p = x at key
  cases x <;> simp_all [roleIn]
theorem known_inSlot {G : Setting} [G.Chosen] {P : G.Program} {j k} {w : G.Wire k} (h : P.Known j w) (s) : P.Known j (inSlot s w) := h
end Roles
/-- The setting has enough holders, spare parties, rounds in order, room for all leaves and for a weight for each row, and lanes. -/
structure Room where
  ok : D.setting.Ok
  many : 2 * D.base.f + 1 ≤ Fintype.card D.base.H
  spare : ∀ P : D.setting.Program, P.preparers = univ → P.Spare
  times : D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth
  rounds : ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth
  leaves : Fintype.card D.setting.Leaf ≤ 2 ^ D.base.deep
  pairs : Fintype.card D.setting.Line ≤ Fintype.card D.base.A
  lanes : Lanes D.setting
  names : ∀ s, ∀ r ≤ D.times.depth, ∀ i < Fintype.card D.setting.Place, lanes.name s r i ≠ none
namespace Room
variable {D} (R : Room D)
/-- Each kind is checked in one ring. -/
def ways : (s : Ring) → (c : D.setting.Rg) → Option ((D.kind s).Into (D.setting.ring c))
  | .bit, .two => some (bitInto (G := D.setting) R.ok)
  | .large, .odd m => if h : D.large = m then some (h ▸ resInto (G := D.setting) R.ok D.large) else none
  | .small, .odd m => if h : D.small = m then some (h ▸ resInto (G := D.setting) R.ok D.small) else none
  | _, _ => none
def position : D.setting.Leaf ↪ List.Vector Bool D.base.deep :=
  (Embedding.nonempty_of_card_le (by simpa using R.leaves)).some
def pairing : D.setting.Line ↪ D.base.A := (Embedding.nonempty_of_card_le R.pairs).some
/-- The leaves of a dealer that runs all sums. -/
def own (P : D.setting.Program) (j : D.base.H) : D.setting.Leaf → Prop
  | .num l i => P.Uses j (.num l i)
  | _ => True
/-- The parties, rings and levels of the frame. -/
def blank : D.setting.Program where
  preparers := univ
  targets := univ
  round := 0
  role _ := .idle
  mask := 0
  maskSlot _ := D.base.base
  depth := 1
  test _ _ := True
  allowed _ _ := True
  claim _ := none
  reads _ _ := none
  needs _ _ := False
  out _ _ := none
  early _ _ := ()
  late _ _ := ()
  dealers := ∅
  numbers _ := ∅
  weight := 0
  bit _ _ _ := .public' D.base.base 0
  factor := 0
  side _ := .public' D.base.base 0
  tied := 1
  layers _ := D.base.deep
  leafAt _ _ := none
  wide := univ
  narrow := univ
  into := ways R
  lines := univ.toList
  pair l := (pairing R l, none)
  scale _ := 1
  blocks _ := List.replicate D.base.top 8
  layout _ _ i := some i
/-- The frame for the leaves, places, rounds and slots of the program `P`. -/
def frame (P : D.setting.Program) : D.setting.Program :=
  { blank R with
    leafAt := fun j x => if h : ∃ l, own P j l ∧ (position R l).toList = x then some h.choose else none
    bundle := R.lanes.bundle P, pack := R.lanes.pack P }
/-- The order with the frame for its own program. -/
def framed (y : D.Order) : D.Order := { y with frame := frame R (program y) }

variable (y : D.Order)
theorem framed_uses : (program (framed R y)).Uses = own (program y) := by
  funext j l
  cases l <;> rfl
theorem framed_separates : (program (framed R y)).Separates :=
  pairsSeparate _ _ (fun _ _ _ _ _ h => (pairing R).injective (congrArg Prod.fst h)) fun _ _ _ => isUnit_one
theorem framed_checks (s : Ring) : (program (framed R y)).Checks s := by
  cases s
  exacts [⟨.two, rfl⟩, ⟨.odd D.large, congrArg Option.isSome (dif_pos rfl)⟩, ⟨.odd D.small, congrArg Option.isSome (dif_pos rfl)⟩]
include R in
theorem more : D.base.f + 1 ≤ #(univ : Finset D.base.H) := le_trans (by omega) R.many
theorem framed_panel {k} (φ : D.setting.Form k) : (program (framed R y)).Panel univ φ := ⟨Subset.rfl, R.more, fun _ => R.many⟩
theorem framed_checked : (program (framed R y)).Checked = (program y).Checked :=
  funext fun p => propext ((checked_iff _ p).trans (checked_iff y p).symm)
theorem framed_mates (p) : Lanes.mates (program (framed R y)) p = Lanes.mates (program y) p := Finset.ext fun x => by
  rw [Lanes.mem_mates, Lanes.mem_mates, framed_checked]
  rfl
/-- The products of a row. -/
def rowProducts : D.setting.Line → ℕ
  | .place (.node x) => (D.prods y.r x).length
  | .place (.power ..) | .layer .. => 1
  | _ => 0
theorem row_le (c o W v l) : ((program (framed R y)).row c o W v l).prods.length ≤ rowProducts y l := by
  cases l with
  | place p =>
    have key : match (program (framed R y)).role p with
        | .kept _ φ | .opened _ φ _ => φ.prods.length ≤ rowProducts y (.place p) | _ => True := by
      have flat : match role (framed R y) p with
          | .kept _ φ | .opened _ φ _ => φ.prods.length ≤ rowProducts y (.place p) | _ => True := by
        cases p <;> simp only [role] <;> (try split_ifs) <;> simp [rowProducts, framed]
      rw [role_eq]
      generalize role (framed R y) p = x at flat
      cases x <;> first | trivial | exact (List.length_map ..).trans_le flat
    simp only [Setting.Program.row]
    split <;> rename_i h _
    · rw [h] at key
      exact (List.length_map ..).trans_le key
    · rw [h] at key
      exact (List.length_map ..).trans_le key
    · exact Nat.zero_le _
  | claim a => exact a.elim
  | coin b => cases c <;> exact Nat.zero_le _
  | leaves j => cases c <;> exact Nat.zero_le _
  | layer j i =>
    cases c
    · simp only [Setting.Program.row, Setting.Program.linkRow]
      split_ifs
      exacts [le_rfl, Nat.zero_le _]
    all_goals exact Nat.zero_le _
theorem sum_rowProducts : ∑ l, rowProducts y l ≤
    384 * D.n + Fintype.card D.base.H * SeedEngine.parts D.base.deep + ∑ x, (D.prods y.r x).length := by
  let e : D.Node ⊕ (Use × Fin D.n × Fin 64) ⊕ D.base.H × Fin (SeedEngine.parts D.base.deep) → D.setting.Line
    | .inl x => .place (.node x)
    | .inr (.inl x) => .place (.power x.1 x.2.1 x.2.2)
    | .inr (.inr x) => .layer x.1 x.2
  have use : Fintype.card Use = 6 := by decide
  refine (sum_subset (subset_univ (univ.image e)) fun l _ hl => ?_).ge.trans
    ((sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans_eq ?_)
  · unfold rowProducts
    split
    exacts [(hl (mem_image.2 ⟨.inl _, mem_univ _, rfl⟩)).elim, (hl (mem_image.2 ⟨.inr (.inl (_, _, _)), mem_univ _, rfl⟩)).elim,
      (hl (mem_image.2 ⟨.inr (.inr (_, _)), mem_univ _, rfl⟩)).elim, rfl]
  · simp only [Fintype.sum_sum_type, e, rowProducts, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, use, smul_eq_mul]
    ring

/-- Senders and rounds of places. -/
theorem framed_rounds (apart : ∀ l d, y.leader l d ≠ y.further l) (p) : let P := program (framed R y)
    P.round p ≤ D.times.depth ∧ match P.role p with
    | .idle => P.round p = 0
    | .input .. | .note .. => 1 ≤ P.round p
    | .kept S _ | .opened S .. => 1 ≤ P.round p ∧ S = univ
    | .sum S .. => 1 ≤ P.round p ∧ D.base.f + 1 ≤ #S
    | .loose .. => False := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, -⟩ := R.times
  have a := h1 .nonce
  have b := h1 .round
  have c := h1 .digit
  suffices h : D.when y.r p ≤ D.times.depth ∧ match role (framed R y) p with
      | .idle => D.when y.r p = 0
      | .input .. | .note .. => 1 ≤ D.when y.r p
      | .kept S _ | .opened S .. => 1 ≤ D.when y.r p ∧ S = univ
      | .sum S .. => 1 ≤ D.when y.r p ∧ D.base.f + 1 ≤ #S
      | .loose .. => False by
    intro P
    rw [show P.role p = _ from role_eq _ p, show P.round p = D.when y.r p from rfl]
    generalize role (framed R y) p = x at h
    cases x <;> exact h
  cases p with
  | enter x =>
    have := h1 x.1.1.family
    by_cases e : D.Used y.r x.1 ∧ x.2.val < x.1.1.width
    · have s : D.since y.r (.inl x) = some _ := if_pos e
      have t : D.when y.r (.enter x) = D.times.enter x.1.1.family := congrArg (·.getD 0) s
      rw [show role (framed R y) (.enter x) = .input _ _ from if_neg (s ▸ nofun)]
      exact ⟨by omega, by omega⟩
    · have s : D.since y.r (.inl x) = none := if_neg e
      have t : D.when y.r (.enter x) = 0 := congrArg (·.getD 0) s
      rw [show role (framed R y) (.enter x) = .idle from if_pos s]
      exact ⟨by omega, t⟩
  | node x =>
    simp only [role, when, show (framed R y).r = y.r from rfl]
    split_ifs
    exacts [⟨(R.rounds x).2, (R.rounds x).1, rfl⟩, ⟨by omega, rfl⟩]
  | opens x =>
    have t : 1 ≤ D.times.opens x ∧ D.times.opens x ≤ D.times.depth := by
      cases x <;> simp only [Times.opens] <;> omega
    simp only [role, when, show (framed R y).r = y.r from rfl]
    split_ifs
    exacts [⟨t.2, t.1, rfl⟩, ⟨by omega, rfl⟩]
  | diff l =>
    simp only [role, when, show (framed R y).r = y.r from rfl]
    split_ifs
    exacts [⟨by omega, by omega, rfl⟩, ⟨by omega, rfl⟩]
  | power u l i =>
    simp only [role, when, show (framed R y).r = y.r from rfl]
    split_ifs
    exacts [⟨by omega, by omega, rfl⟩, ⟨by omega, rfl⟩]
  | sum l =>
    simp only [role, when, show (framed R y).r = y.r from rfl]
    split_ifs
    · refine ⟨by omega, by omega, ?_⟩
      change _ ≤ #(insert (y.further l) (univ.map (y.leader l)))
      rw [card_insert_of_notMem (by simpa using apart l)]
      simp
    · exact ⟨by omega, rfl⟩
/-- All kept and open places are packed. -/
theorem framed_packed (apart : ∀ l d, y.leader l d ≠ y.further l) (p) (h : (program (framed R y)).Checked p) :
    (framed R y).frame.bundle p ≠ none := by
  rw [framed_checked] at h
  exact (if_pos h).trans_ne (R.names _ _ (R.framed_rounds y apart p).1 _
    ((Nat.div_le_self ..).trans_lt ((Lanes.rank_lt h).trans_le (card_le_univ _))))
theorem framed_known {j l} (h : owner y l = some j) (i) :
    (program (framed R y)).Known j ((program (framed R y)).bit j l i) := by
  rcases l with c | x
  · refine known_inSlot (w := if i.val < c.1.width then Design.kept (.enter (c, i)) (some j) else .public' D.base.base 0) ?_ _
    split_ifs
    exacts [known_held .., known_public ..]
  · simp only [owner] at h
    split_ifs at h
    cases h
    exact known_inSlot (w := leaderBit (framed R y) x.1 x.2 i) (known_known ..) _
end Room
end ExactSeeds.SlotBatch.Witness
