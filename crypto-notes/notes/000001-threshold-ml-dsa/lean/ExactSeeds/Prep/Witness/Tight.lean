import ExactSeeds.Prep.Witness.Room
/-! # A frame near the size of the design

All holders prepare and send, and each kind of value is checked in its ring. The weight of a row is a product of two entries, one from
each of two short vectors. The tree of a dealer holds the bits of its own numbers, and the sums of the moduli under which it has a
number. The modulus 1021 may take the long form or the short one. The positions of leaves, the pairs of rows and the order of rows
are numberings. They are chosen among all that are one to one, on types that hold the corrupt set, and are not written out. All places
that may open do open, whether the request uses them or not. -/
noncomputable section
namespace ExactSeeds.Prep.Witness.Tight
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Form)
open SeedEngine.Proof.Plain
open scoped BigOperators

variable {N : ℕ} (D : Design N)
/-- The setting has enough holders, rounds in order and a pair of entries for each row. A modulus for short numbers is the small one,
with ten bits. -/
structure Fit : Prop where
  ok : D.setting.Ok
  many : 2 * D.base.f + 1 ≤ Fintype.card D.base.H
  times : D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth
  rounds : ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth
  pairs : Fintype.card D.setting.Line ≤ Fintype.card D.base.A * Fintype.card D.base.B
  forms : ∀ m, (D.base.modulus m).bits < 23 → m = D.small ∧ (D.base.modulus D.small).bits = 10
variable {D}
/-- The dealer has a number in a tie of the modulus. -/
def under (y : D.Order) (j : D.base.H) (m : D.base.Mod) : Prop := ∃ l, owner y l = some j ∧ D.tieMod (l.map id Prod.fst) = m
/-- The leaves of a dealer. -/
def own (y : D.Order) (j : D.base.H) : D.setting.Leaf → Prop
  | .num l i => (program y).Uses j (.num l i)
  | .nu t _ | .quot t _ => under y j t.1
/-- Positions in a tree, distinct on the leaves `uses`. -/
def position (uses : D.setting.Leaf → Prop) : D.setting.Leaf → List Bool :=
  epsilon fun f => (∀ l, (f l).length = D.base.deep) ∧ Set.InjOn f {l | uses l}
theorem position_spec {uses : D.setting.Leaf → Prop} (h : #{l | uses l} ≤ 2 ^ D.base.deep) :
    (∀ l, (position uses l).length = D.base.deep) ∧ Set.InjOn (position uses) {l | uses l} := by
  refine epsilon_spec (p := fun f : D.setting.Leaf → List Bool => (∀ l, (f l).length = D.base.deep) ∧ Set.InjOn f {l | uses l}) ?_
  obtain ⟨e⟩ : Nonempty ({l // uses l} ↪ List.Vector Bool D.base.deep) :=
    Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using h)
  refine ⟨fun l => if h : uses l then (e ⟨l, h⟩).toList else List.replicate D.base.deep false, fun l => ?_, fun a ha b hb c => ?_⟩
  · dsimp only
    split_ifs <;> simp
  · simp only [dif_pos (show uses a from ha), dif_pos (show uses b from hb)] at c
    exact congrArg Subtype.val (e.injective (List.Vector.toList_injective c))

namespace Fit
variable (R : Fit D)
/-- Each kind is checked in one ring. -/
def ways : (s : Ring) → (c : D.setting.Rg) → Option ((D.kind s).Into (D.setting.ring c))
  | .bit, .two => some (bitInto (G := D.setting) R.ok)
  | .large, .odd m => if h : D.large = m then some (h ▸ resInto (G := D.setting) R.ok D.large) else none
  | .small, .odd m => if h : D.small = m then some (h ▸ resInto (G := D.setting) R.ok D.small) else none
  | _, _ => none
def pairing : D.setting.Line ↪ D.base.A × D.base.B :=
  (Embedding.nonempty_of_card_le (R.pairs.trans_eq (Fintype.card_prod ..).symm)).some
/-- The frame, for the leaves and the moduli of each dealer. -/
def frame (uses : D.base.H → D.setting.Leaf → Prop) (runs : D.base.H → D.base.Mod → Prop) : D.setting.Program where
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
  leafAt j x := if h : ∃ l, uses j l ∧ position (uses j) l = x then some h.choose else none
  wide := univ
  narrow := univ
  into := ways R
  lines := univ.toList
  pair l := ((pairing R l).1, some (pairing R l).2)
  scale _ := 1
  blocks _ := List.replicate D.base.top 8
  layout _ _ i := some i
  under := runs
/-- A frame with no leaves, for an order that gets its own frame by `framed`. -/
def blank : D.setting.Program := frame R (fun _ _ => False) fun _ _ => False
/-- The order with the frame for its own leaves and moduli. -/
def framed (y : D.Order) : D.Order := { y with frame := frame R (own y) (under y) }

variable (y : D.Order)
theorem framed_uses : (program (framed R y)).Uses = own y := by
  funext j l
  cases l <;> rfl
theorem framed_separates : (program (framed R y)).Separates :=
  pairsSeparate _ _ (fun _ _ _ _ _ h => (pairing R).injective
    (Prod.ext (Prod.mk.inj h).1 (Option.some.inj (Prod.mk.inj h).2))) fun _ _ _ => isUnit_one
theorem framed_checks (s : Ring) : (program (framed R y)).Checks s := by
  cases s
  exacts [⟨.two, rfl⟩, ⟨.odd D.large, congrArg Option.isSome (dif_pos rfl)⟩, ⟨.odd D.small, congrArg Option.isSome (dif_pos rfl)⟩]
include R in
theorem more : D.base.f + 1 ≤ #(univ : Finset D.base.H) := le_trans (by omega) R.many
theorem framed_panel {k} (φ : D.setting.Form k) : (program (framed R y)).Panel univ φ := ⟨Subset.rfl, R.more, fun _ => R.many⟩
/-- The rounds before Verdict. -/
theorem framed_last (pos : 0 < D.base.top) : (program (framed R y)).last = D.times.depth + D.base.top + 1 := by
  have : (program (framed R y)).height = D.base.top := (sup_const (univ_nonempty_iff.2 ⟨.two⟩) _).trans List.length_replicate
  rw [Setting.Program.last_eq_closing rfl, Setting.Program.closing, this, if_neg pos.ne']
  rfl
theorem framed_blocks (c) : ((program (framed R y)).blocks c).length = D.base.top := List.length_replicate
theorem framed_layers (j) : (program (framed R y)).layers j = D.base.deep := rfl
theorem framed_under (j m) : let P := program (framed R y); P.under j m ↔ ∃ l ∈ P.numbers j, D.tieMod (l.map id Prod.fst) = m :=
  exists_congr fun _ => and_congr_left fun _ => ⟨fun h => mem_filter.2 ⟨mem_univ _, h⟩, fun h => (mem_filter.1 h).2⟩
theorem row_le (c o W v l) : ((program (framed R y)).row c o W v l).prods.length ≤ Room.rowProducts y l := by
  cases l with
  | place p =>
    have key : match role (framed R y) p with
        | .kept _ φ | .opened _ φ _ => φ.prods.length ≤ Room.rowProducts y (.place p) | _ => True := by
      cases p <;> simp only [role] <;> (try split_ifs) <;> simp [Room.rowProducts, framed]
    simp only [Setting.Program.row]
    split <;> rename_i h _
    · rw [show role (framed R y) p = _ from h] at key
      exact (List.length_map ..).trans_le key
    · rw [show role (framed R y) p = _ from h] at key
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

variable {y} (near : Near y) (apart : ∀ l d, y.leader l d ≠ y.further l)
include near apart in
theorem framed_places (p) : (program (framed R y)).Fitted p ∧ (program (framed R y)).round p ≤ D.times.depth := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, -⟩ := R.times
  have near' : Near (framed R y) := near
  have a := h1 .nonce
  have b := h1 .round
  have c := h1 .digit
  cases p with
  | enter x =>
    by_cases e : D.Used y.r x.1 ∧ x.2.val < x.1.1.width
    · have s : D.since y.r (.inl x) = some _ := if_pos e
      have t : (program (framed R y)).round (.enter x) = D.times.enter x.1.1.family := congrArg (·.getD 0) s
      exact ⟨fitted_input (if_neg (s ▸ nofun)) (t ▸ (h1 _).1) (mem_univ _), t ▸ (h1 _).2.trans h10⟩
    · have s : D.since y.r (.inl x) = none := if_neg e
      have t : (program (framed R y)).round (.enter x) = 0 := congrArg (·.getD 0) s
      exact ⟨fitted_idle (if_pos s) t, t ▸ Nat.zero_le _⟩
  | node x =>
    refine ⟨fitted_kept rfl (R.rounds x).1 (framed_panel ..) (fun _ => ⟨fun t ht => ?_, fun w hw => ?_⟩) (framed_checks ..),
      (R.rounds x).2⟩
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht
      exact ⟨(fine_bit ..).1, (fine_bit ..).1,
        (fine_bit (P := y.frame) (b := True) ..).2.trans (fine_bit (P := y.frame) (b := True) ..).2.symm⟩
    · exact List.mem_singleton.1 hw ▸ (fine_bit ..).1
  | opens x =>
    have t : 1 ≤ D.times.opens x ∧ D.times.opens x ≤ D.times.depth := by
      cases x <;> simp only [Times.opens] <;> omega
    exact ⟨fitted_opened rfl t.1 (framed_panel ..) (fun _ => all_lin (fine_bit ..).1) (framed_checks ..), t.2⟩
  | diff l =>
    by_cases e : l < D.count y.r .round
    · have t : (program (framed R y)).round (.diff l) = D.times.diff := if_pos e
      exact ⟨fitted_opened (if_pos e) (by omega) (framed_panel ..) (fun _ => all_lin (near'.diff l).1) (framed_checks ..), by omega⟩
    · have t : (program (framed R y)).round (.diff l) = 0 := if_neg e
      exact ⟨fitted_idle (if_neg e) t, by omega⟩
  | power u l i =>
    by_cases e : l < D.digits y.r u ∧ 2 ≤ i.val
    · have t : (program (framed R y)).round (.power u l i) = D.times.high + i := if_pos e
      refine ⟨fitted_kept (if_pos e) (by omega) (framed_panel ..) (fun _ => ⟨fun t ht => ?_, nofun⟩) (framed_checks ..), by omega⟩
      cases List.mem_singleton.1 ht
      exact ⟨(fine_power ..).1, (fine_power ..).1,
        (fine_power (P := y.frame) (b := True) ..).2.trans (fine_power (P := y.frame) (b := True) ..).2.symm⟩
    · have t : (program (framed R y)).round (.power u l i) = 0 := if_neg e
      exact ⟨fitted_idle (if_neg e) t, by omega⟩
  | sum l =>
    by_cases e : l < 1536 * y.r.gates
    · have t : (program (framed R y)).round (.sum l) = D.times.sum := if_pos e
      refine ⟨fitted_sum (if_pos e) (by omega) (subset_univ _) (fun w hw => ?_) ?_, by omega⟩
      · exact List.mem_singleton.1 hw ▸ ((fine_drawn _).map _).1
      · change _ ≤ #(insert (y.further l) (univ.map (y.leader l)))
        rw [card_insert_of_notMem (by simpa using apart l)]
        simp
    · have t : (program (framed R y)).round (.sum l) = 0 := if_neg e
      exact ⟨fitted_idle (if_neg e) t, by omega⟩
theorem framed_bit {j l} (h : owner y l = some j) (i) : let P := program (framed R y)
    P.Placed False (P.bit j l i) ∧ P.Known j (P.bit j l i) := by
  rcases l with c | x
  · simp only [program]
    split_ifs
    exacts [⟨(fine_kept ..).1, known_held ..⟩, ⟨placed_public .., known_public ..⟩]
  · simp only [owner] at h
    split_ifs at h
    cases h
    exact ⟨(fine_leader ..).1, known_known ..⟩

omit R in
theorem moduli_apart : D.large ≠ D.small := fun h => by
  have := (Nat.card_congr D.toQ.toEquiv).trans ((congrArg (fun m => Nat.card (D.base.Res m)) h).trans (Nat.card_congr D.toP.toEquiv).symm)
  rw [Nat.card_zmod, Nat.card_zmod] at this
  exact absurd this (by decide)
/-- The numbers in ties of the small modulus have ten bits. -/
theorem framed_short (h : (D.base.modulus D.small).bits = 10) : (program (framed R y)).Short D.small := by
  intro j _ l _ ι e hf
  have hm : D.tieMod (l.map id Prod.fst) = D.small := (show ι.1 = _ from by_contra fun c => hf (if_neg c)) ▸ ι.2
  show ∑ i : Fin 23, (if i.val < l.elim (·.1.width) (fun _ => 10) then 2 ^ i.val else 0) < 2 ^ (D.base.modulus D.small).bits
  rw [h]
  have ten : ∑ i : Fin 23, (if i.val < 10 then 2 ^ i.val else 0) < 2 ^ 10 := by decide
  rcases l with ⟨_ | _ | _ | _, c⟩ | x
  exacts [absurd hm moduli_apart, absurd hm moduli_apart, ten, ten, ten]

include near apart in
/-- **An order with this frame has the sizes and layouts that the engine asks for,** in each profile with rows in all rings. -/
theorem framed_shape {X : D.setting.Profile} (used : X.used = univ) (rowed : X.rowed = univ)
    (nums : ∀ j, #((program y).numbers j) ≤ 2 ^ 20) (leaves : ∀ j, #{l | own y j l} ≤ 2 ^ D.base.deep)
    (pos : 0 < D.base.top) (rows : 384 * D.n + Fintype.card D.base.H * SeedEngine.parts D.base.deep +
      ∑ x, (D.prods y.r x).length < 8 ^ D.base.top) : (program (framed R y)).Shape X where
  short m h := (R.forms m h).1 ▸ framed_short R (R.forms m h).2
  factors j _ l hl ι e no := if_neg fun c : ι.2.1 = _ => no ⟨l, (mem_filter.1 hl).2, (congrArg D.tieMod c).symm.trans ι.2.2⟩
  unused _ ι none o h e := by
    have key {l j} (a : owner y l = some j) (b : D.tieMod (l.map id Prod.fst) = ι.1) : False :=
      ne_empty_of_mem (a := j) (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, l, a⟩, l, a, b⟩) none
    obtain ⟨_, c | l, rfl⟩ := ι
    · have : (program (framed R y)).side ⟨_, .inl c, rfl⟩ = .public' D.base.base 0 := if_neg fun u => key (l := .inl c) (if_pos u) rfl
      rw [this]
      exact wire_public ..
    · have : (program (framed R y)).side ⟨_, .inr l, rfl⟩ = .public' D.base.base 0 :=
        if_neg fun u => key (l := .inr (l, ⟨0, R.ok.one⟩)) (if_pos u) rfl
      rw [this]
      exact wire_public ..
  preparers := ⟨Subset.rfl, R.many⟩
  places := framed_places R near apart
  depth := le_trans (by omega) R.times.2
  claims c := c.elim
  outputs s o u h := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨(fine_out _ s o w hw).1, nofun⟩
  link _ := ⟨(R.times.1.1 .nonce).1.trans (R.times.1.1 .nonce).2, R.times.2, rowed ▸ mem_univ _, fun _ => used ▸ mem_univ _⟩
  dealers j _ := by
    have spec {x l} (h : (program (framed R y)).leafAt j x = some l) : own y j l ∧ position (own y j) l = x := by
      simp only [program, framed, frame] at h
      split_ifs at h with e
      exact Option.some.inj h ▸ e.choose_spec
    obtain ⟨long, inj⟩ := position_spec (leaves j)
    rw [framed_uses]
    refine ⟨mem_univ _, nums j, le_rfl, fun l hl => ⟨?_, framed_bit R (mem_filter.1 hl).2⟩,
      fun x l h => (spec h).1, fun l h => ⟨position (own y j) l, ⟨long l, ?_⟩, fun x hx => (spec hx.2).2.symm⟩⟩
    · refine (sum_le_sum (g := fun i : Fin 23 => 2 ^ i.val) fun i _ => ?_).trans_lt (by decide : ∑ i : Fin 23, 2 ^ i.val < 2 ^ 23)
      simp only [program]
      split_ifs
      exacts [le_rfl, Nat.zero_le _]
    · have e : ∃ l', own y j l' ∧ position (own y j) l' = position (own y j) l := ⟨l, h, rfl⟩
      exact (dif_pos e).trans (congrArg some (inj e.choose_spec.1 h e.choose_spec.2))
  sides ι := (fine_side _ ι).1
  wide := ⟨Subset.rfl, R.many⟩
  narrow := ⟨Subset.rfl, R.more⟩
  rowed _ _ _ := rowed ▸ mem_univ _
  lines := ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
  blocks _ := ⟨List.length_replicate.le, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => rowed ▸ mem_univ _⟩
  folds c o W v s := by
    have le := entries_le_sum (program (framed R y)) c o W v s _ (row_le R y c o W v)
    rw [show (program (framed R y)).lines = univ.toList from rfl, sum_map_toList] at le
    rw [if_pos (show (program (framed R y)).Folds c from fun e => pos.ne' (List.replicate_eq_nil_iff _ |>.1 e))]
    intro i hi
    refine ⟨i, ⟨?_, rfl⟩, fun m hm => Option.some.inj hm.2⟩
    exact (((hi.trans le).trans (Room.sum_rowProducts y)).trans_lt rows).trans_eq (List.prod_replicate ..).symm
end Fit
end ExactSeeds.Prep.Witness.Tight
