import ExactSeeds.Prep.Statement.KeyProgram
import ExactSeeds.Prep.Witness.Room
/-! # A frame for the program of key generation

All holders prepare and send, each kind of value is checked in its ring, each row has a weight of its own, and trees and levels are
as deep as the setting allows. If the setting has room for all leaves, and its levels of eight hold all rows and products, each order
with this frame has the sizes and layouts that the engine asks for. The levels can be set after the straight-line program is fixed. -/
noncomputable section
namespace ExactSeeds.Prep.Key.Framed
open Classical Finset Function KeyBatch Lines Key.Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Form)
open SeedEngine.Proof.Plain
open Prep.Witness (fitted_idle fitted_input fitted_kept fitted_opened bitInto resInto entries_le_sum)
open scoped BigOperators

variable (D : Design)
instance : Fintype D.setting.Leaf := Fintype.ofEquiv _ (SeedEngine.Proof.Game.Errors.leafEquiv (G := D.setting))
theorem card_num : Fintype.card D.setting.Num = 2 * (D.n * Fintype.card D.ι) := by
  have : Fintype.card Family = 2 := rfl
  simp only [Fintype.card_prod, Fintype.card_fin, this]
theorem card_leaf : Fintype.card D.setting.Leaf = Fintype.card D.setting.Num * 23 +
    (∑ m, (D.base.modulus m).sums * (D.base.modulus m).nbits + ∑ m, (D.base.modulus m).sums * (D.base.modulus m).kbits) := by
  rw [← Fintype.card_congr (SeedEngine.Proof.Game.Errors.leafEquiv (G := D.setting)), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod]
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma, sum_const, card_univ, smul_eq_mul]
/-- The setting has enough holders, room for all numbers and leaves, levels that hold all rows and products, and a weight for each row. -/
structure Roomy : Prop where
  ok : D.setting.Ok
  many : 2 * D.base.f + 1 ≤ Fintype.card D.base.H
  times : D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth
  rounds : ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth
  nums : Fintype.card D.setting.Num ≤ 2 ^ 20
  leaves : Fintype.card D.setting.Leaf ≤ 2 ^ D.base.deep
  rows : Fintype.card D.setting.Line + ∑ x, (D.prods x).length < 8 ^ D.base.top
  pairs : Fintype.card D.setting.Line ≤ Fintype.card D.base.A
variable {D} (R : Roomy D)
/-- Each kind is checked in one ring. -/
def ways : (s : Ring) → (c : D.setting.Rg) → Option ((D.kind s).Into (D.setting.ring c))
  | .bit, .two => some (bitInto (G := D.setting) R.ok)
  | .large, .odd m => if h : D.large = m then some (h ▸ resInto (G := D.setting) R.ok D.large) else none
  | .small, .odd m => if h : D.small = m then some (h ▸ resInto (G := D.setting) R.ok D.small) else none
  | _, _ => none
def position : D.setting.Leaf ↪ List.Vector Bool D.base.deep :=
  (Embedding.nonempty_of_card_le (by simpa using R.leaves)).some
def pairing : D.setting.Line ↪ D.base.A := (Embedding.nonempty_of_card_le R.pairs).some
/-- The frame, for the leaves `uses` of each dealer. -/
def frame (uses : D.base.H → D.setting.Leaf → Prop) : D.setting.Program where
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
  leafAt j x := if h : ∃ l, uses j l ∧ (position R l).toList = x then some h.choose else none
  wide := univ
  narrow := univ
  into := ways R
  lines := univ.toList
  pair l := (pairing R l, none)
  scale _ := 1
  blocks _ := List.replicate D.base.top 8
  layout _ _ i := some i
theorem frame_leaf {uses j x l} (h : (frame R uses).leafAt j x = some l) : uses j l ∧ (position R l).toList = x := by
  simp only [frame] at h
  split_ifs at h with e
  exact Option.some.inj h ▸ e.choose_spec
/-- The order of some dealers, with the frame for its own leaves. -/
def framed (dealer : D.ι → D.base.H) : D.Order := ⟨dealer, frame R (program ⟨dealer, frame R fun _ _ => False⟩).Uses⟩

variable (dealer : D.ι → D.base.H)
theorem framed_uses : (program (framed R dealer)).Uses = (program ⟨dealer, frame R fun _ _ => False⟩).Uses := by
  funext j l
  cases l <;> rfl
theorem framed_separates : (program (framed R dealer)).Separates :=
  pairsSeparate _ _ (fun _ _ _ _ _ h => (pairing R).injective (congrArg Prod.fst h)) fun _ _ _ => isUnit_one
theorem framed_checks (s : Ring) : (program (framed R dealer)).Checks s := by
  cases s
  exacts [⟨.two, rfl⟩, ⟨.odd D.large, congrArg Option.isSome (dif_pos rfl)⟩, ⟨.odd D.small, congrArg Option.isSome (dif_pos rfl)⟩]
include R in
theorem Roomy.more : D.base.f + 1 ≤ #(univ : Finset D.base.H) := le_trans (by omega) R.many
theorem framed_panel {k} (φ : D.setting.Form k) : (program (framed R dealer)).Panel univ φ := ⟨Subset.rfl, R.more, fun _ => R.many⟩
/-- The products of a row. -/
def rowProducts : D.setting.Line → ℕ | .place (.node x) => (D.prods x).length | _ => 1
theorem row_le (y : D.Order) (c o W v l) : ((program y).row c o W v l).prods.length ≤ rowProducts l := by
  cases l with
  | place p =>
    have key : match role y p with | .kept _ φ | .opened _ φ _ => φ.prods.length ≤ rowProducts (D := D) (.place p) | _ => True := by
      cases p <;> simp only [role] <;> (try split_ifs) <;> simp [rowProducts]
    simp only [Setting.Program.row]
    split <;> rename_i h _
    · rw [show role y p = _ from h] at key
      exact (List.length_map ..).trans_le key
    · rw [show role y p = _ from h] at key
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
theorem sum_rowProducts : ∑ l, rowProducts (D := D) l ≤ Fintype.card D.setting.Line + ∑ x, (D.prods x).length := by
  let e : D.Node ↪ D.setting.Line := ⟨fun x => .place (.node x), fun _ _ h => Place.node.inj (Setting.Line.place.inj h)⟩
  rw [← sum_add_sum_compl (univ.map e), sum_map, add_comm]
  refine add_le_add ((sum_le_card_nsmul _ _ 1 fun l hl => ?_).trans (by simpa using card_le_univ _)) le_rfl
  unfold rowProducts
  split
  exacts [absurd (mem_map_of_mem e (mem_univ _)) (mem_compl.1 hl), le_rfl]

/-! ## Wires and places -/

/-- No wire is carried or lasting, so each wire is placed. -/
theorem placed (P : D.setting.Program) (b : Prop) {k} (w : D.setting.Wire k) : P.Placed b w :=
  ⟨fun _ c => c.elim, fun _ l => l.elim⟩
theorem all_placed (P : D.setting.Program) (b : Prop) {k} {φ : D.setting.Form k} (h : ∀ t ∈ φ.prods, t.1.slot = t.2.slot) :
    φ.All (P.Placed b) := ⟨fun t ht => ⟨placed .., placed .., h t ht⟩, fun _ _ => placed ..⟩
theorem slot_linear {k} {α : Type} [Fintype α] {w : α → D.setting.Wire k} (h : ∀ a, (w a).slot = D.base.base) (c z) :
    (linear w c z).slot = D.base.base := by
  unfold linear
  cases (univ : Finset α).toList with
  | nil => rfl
  | cons a l => exact h a
theorem slot_bit (y : D.Order) (ρ x) : (bitWire y ρ x).slot = D.base.base := slot_linear (fun a => by split <;> rfl) _ _
theorem framed_places (p) : (program (framed R dealer)).Fitted p ∧ (program (framed R dealer)).round p ≤ D.times.depth := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := R.times
  have a := h1 .wide
  have lin {p w how} (h : (program (framed R dealer)).role p = .opened univ ⟨[], w⟩ how) (t : 1 ≤ D.when p) :
      (program (framed R dealer)).Fitted p :=
    fitted_opened h t (framed_panel ..) (fun _ => all_placed _ _ nofun) (framed_checks ..)
  cases p with
  | enter x =>
    by_cases e : D.Used x.1 ∧ x.2.val < width x.1.1
    · have s : D.since (.inl x) = some _ := if_pos e
      have t : (program (framed R dealer)).round (.enter x) = D.times.enter x.1.1 := congrArg (·.getD 0) s
      exact ⟨fitted_input (if_neg (s ▸ nofun)) (t ▸ (h1 _).1) (mem_univ _), t ▸ (h1 _).2.1.trans h6⟩
    · have s : D.since (.inl x) = none := if_neg e
      have t : (program (framed R dealer)).round (.enter x) = 0 := congrArg (·.getD 0) s
      exact ⟨fitted_idle (if_pos s) t, t ▸ Nat.zero_le _⟩
  | node x =>
    refine ⟨fitted_kept rfl (R.rounds x).1 (framed_panel ..) (fun _ => all_placed _ _ fun t ht => ?_) (framed_checks ..),
      (R.rounds x).2⟩
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
    exact (slot_bit ..).trans (slot_bit ..).symm
  | opens x =>
    have t : 1 ≤ D.times.opens x ∧ D.times.opens x ≤ D.times.depth := by
      rcases x with ⟨i, k | k⟩ <;> simp only [Times.opens, Sum.elim_inl, Sum.elim_inr] <;> omega
    exact ⟨lin rfl t.1, t.2⟩
  | square l =>
    refine ⟨fitted_kept rfl le_rfl (framed_panel ..) (fun _ => all_placed _ _ fun t ht => ?_) (framed_checks ..),
      show 1 ≤ _ by omega⟩
    cases List.mem_singleton.1 ht
    rfl
  | cube l =>
    refine ⟨fitted_opened rfl one_le_two (framed_panel ..) (fun _ => all_placed _ _ fun t ht => ?_) (framed_checks ..),
      show 2 ≤ _ by omega⟩
    cases List.mem_singleton.1 ht
    rfl
  | diff j => exact ⟨lin rfl (show 1 ≤ D.times.diff by omega), show D.times.diff ≤ _ by omega⟩
  | seed i e => exact ⟨lin rfl (show 1 ≤ D.times.seed by omega), h5.le⟩
  | image k => exact ⟨lin rfl (Nat.succ_pos _), h5⟩
theorem framed_bit (j l i) : (program (framed R dealer)).Known j ((program (framed R dealer)).bit j l i) := by
  simp only [program]
  split_ifs
  exacts [known_held .., known_public ..]

/-- **An order with this frame has the sizes and layouts that the engine asks for,** in each profile with rows in all rings, if
both moduli have the long form. -/
theorem framed_shape {X : D.setting.Profile} (used : X.used = univ) (rowed : X.rowed = univ)
    (long : ∀ m, ¬ (D.base.modulus m).bits < 23 := by intro m; cases m <;> exact Nat.lt_irrefl 23) :
    (program (framed R dealer)).Shape X where
  short m h := absurd h (long m)
  preparers := ⟨Subset.rfl, R.many⟩
  places := framed_places R dealer
  depth := le_trans (by omega) R.times.2
  claims c := c.elim
  outputs s o u h := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨placed .., nofun⟩
  link _ := ⟨(R.times.1.1 .wide).1.trans (R.times.1.1 .wide).2.1, R.times.2, rowed ▸ mem_univ _, fun _ => used ▸ mem_univ _⟩
  dealers j _ := by
    have spec {x l} (h : (program (framed R dealer)).leafAt j x = some l) := frame_leaf R h
    rw [framed_uses]
    refine ⟨mem_univ _, (card_le_univ _).trans R.nums, le_rfl, fun l _ => ⟨?_, fun i => ⟨placed .., framed_bit R dealer j l i⟩⟩,
      fun x l h => (spec h).1, fun l h => ⟨(position R l).toList, ⟨(position R l).toList_length, ?_⟩, fun x hx => (spec hx.2).2.symm⟩⟩
    · refine (sum_le_sum (g := fun i : Fin 23 => 2 ^ i.val) fun i _ => ?_).trans_lt (by decide : ∑ i : Fin 23, 2 ^ i.val < 2 ^ 23)
      simp only [program]
      split_ifs
      exacts [le_rfl, Nat.zero_le _]
    · have e : ∃ l', (program ⟨dealer, frame R fun _ _ => False⟩).Uses j l' ∧ (position R l').toList = (position R l).toList :=
        ⟨l, h, rfl⟩
      exact (dif_pos e).trans (congrArg some ((position R).injective (List.Vector.toList_injective e.choose_spec.2)))
  sides _ := placed ..
  wide := ⟨Subset.rfl, R.many⟩
  narrow := ⟨Subset.rfl, R.more⟩
  rowed _ _ _ := rowed ▸ mem_univ _
  lines := ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
  blocks _ := ⟨List.length_replicate.le, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => rowed ▸ mem_univ _⟩
  folds c o W v s := by
    have le := entries_le_sum (program (framed R dealer)) c o W v s _ (row_le _ c o W v)
    rw [show (program (framed R dealer)).lines = univ.toList from rfl, sum_map_toList] at le
    have pos : 0 < D.base.top := Nat.pos_of_ne_zero fun e => (Fintype.card_pos_iff.2 ⟨.coin true⟩).ne'
      (Nat.lt_one_iff.1 ((Nat.le_add_right ..).trans_lt (R.rows.trans_eq (by rw [e, pow_zero]))))
    rw [if_pos (show (program (framed R dealer)).Folds c from fun e => pos.ne' (List.replicate_eq_nil_iff _ |>.1 e))]
    intro i hi
    refine ⟨i, ⟨?_, rfl⟩, fun m hm => Option.some.inj hm.2⟩
    exact (((hi.trans le).trans sum_rowProducts).trans_lt R.rows).trans_eq (List.prod_replicate ..).symm
/-- A run has one round for each level and one more after the rounds of the program. -/
theorem framed_last : (program (framed R dealer)).last ≤ D.times.depth + D.base.top + 1 := by
  have h : (program (framed R dealer)).height ≤ D.base.top := Finset.sup_le fun c _ => List.length_replicate.le
  have d : (program (framed R dealer)).depth = D.times.depth := rfl
  have t : (program (framed R dealer)).tail = 0 := rfl
  unfold Setting.Program.last Setting.Program.closing Setting.Program.span
  split_ifs <;> omega

/-! ## Room for rows -/

/-- The design with `top` levels and `a` weights for rows. -/
@[reducible] def widen (D : Design) (top a : ℕ) : Design :=
  { D with base := { D.base with top := top, A := Fin a, left := inferInstance }, chosen := ⟨D.base.plus⟩ }
theorem widen_eval (top a) : (widen D top a).eval = D.eval := by
  have since : (widen D top a).since = D.since := funext fun x => by cases x <;> rfl
  have before : (widen D top a).before = D.before := rfl
  funext o ρ v x
  rw [Design.eval, Design.eval, since, before]
theorem widen_through (top a o v ρ) : (widen D top a).through o v ρ = D.through o v ρ := by
  induction ρ with
  | zero => rfl
  | succ ρ ih => rw [through, through, ih, widen_eval]
theorem widen_ok (h : D.Ok) (top a : ℕ) : (widen D top a).Ok where
  setting := let s := h.setting
    @Setting.Ok.mk _ (_) s.one s.within s.field s.char s.order s.pointE s.slotE s.pointQ s.slotQ s.free s.sizes
  rows := h.rows
  unit F := by
    cases F
    exacts [h.unit .wide, h.unit .small]
  most := h.most
  fits := h.fits
  times := h.times
  computes ξ v := by
    intro x y
    rw [widen_through, widen_eval]
    rcases y with ⟨i, k | k⟩ <;> exact h.computes ξ v _
variable (D) in
/-- A bound on the number of rows: entered bits, nodes, the other places, and the rows of the link. -/
def rowBound : ℕ := Fintype.card (In D.n D.ι) + Fintype.card D.Node + (51 * D.g + 2 * D.c + 1794) +
  Fintype.card D.base.H * (SeedEngine.parts D.base.deep + 1)
theorem card_place {c g n : ℕ} {ι Node : Type} [Fintype ι] [Fintype Node] : Fintype.card (Place c g n ι Node) ≤
    Fintype.card (In n ι) + Fintype.card Node + (51 * g + 2 * c + 1792) := by
  rw [Fintype.card_congr (proxy_equiv% Place c g n ι Node).symm]
  simp
  omega
/-- **Levels of eight that hold all rows and products give room.** -/
theorem roomy (h : D.Ok) (many : 2 * D.base.f + 1 ≤ Fintype.card D.base.H) (late : D.times.tied + 4 ≤ D.times.depth)
    (rounds : ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth) (nums : Fintype.card D.setting.Num ≤ 2 ^ 20)
    (leaves : Fintype.card D.setting.Leaf ≤ 2 ^ D.base.deep) {top : ℕ} (room : rowBound D + ∑ x, (D.prods x).length < 8 ^ top) :
    Roomy (widen D top (rowBound D)) := by
  have rows : Fintype.card (widen D top (rowBound D)).setting.Line ≤ rowBound D := by
    refine (SeedEngine.Witness.card_line _).trans ?_
    have a : Fintype.card D.setting.Place ≤ _ := card_place (c := D.c) (g := D.g) (n := D.n) (ι := D.ι) (Node := D.Node)
    have b : Fintype.card D.setting.Claim = 0 := Fintype.card_empty
    change Fintype.card D.setting.Place + (Fintype.card D.setting.Claim +
      (2 + Fintype.card D.base.H * (SeedEngine.parts D.base.deep + 1))) ≤ _
    unfold rowBound
    omega
  exact ⟨(widen_ok h _ _).setting, many, ⟨h.times, late⟩, rounds, nums,
    ((card_leaf (widen D _ _)).trans (card_leaf D).symm).trans_le leaves, (Nat.add_le_add_right rows _).trans_lt room,
    rows.trans_eq (Fintype.card_fin _).symm⟩
end ExactSeeds.Prep.Key.Framed
