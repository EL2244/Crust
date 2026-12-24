import ExactSeeds.Prep.Witness.KeyFrame
/-! # A small frame for the program of key generation

The link has the form of section 10 of `specs/seed-engine.md`. A dealer runs the sums of a modulus only if it has a number in a tie of
this modulus, its tree holds its own leaves only, and ties modulo 1021 may take the short form. The weight of a row is a product of
entries of two vectors. All holders prepare and send, and each kind of value is checked in its ring. The positions of leaves, the pairs
of rows and the order of rows come by choice, on types that hold the corrupt set. -/
noncomputable section
namespace ExactSeeds.Prep.Key.Written
open Classical Finset Function KeyBatch Lines Key.Design Framed
open SeedEngine (Setting)
open SeedEngine.Proof.Plain
open Prep.Witness (fitted_idle fitted_input fitted_kept fitted_opened bitInto resInto entries_le_sum)
open scoped BigOperators

variable {D : Design} (dealer : D.ι → D.base.H)
/-- The dealer has a number in a tie of the modulus. -/
def runs (j : D.base.H) (m : D.base.Mod) : Prop := ∃ x, D.Used x ∧ dealer x.2.2 = j ∧ D.mod x.1 = m
/-- The leaves of a dealer: the bits of its numbers, and the bits of the sums that it runs. -/
def own (j : D.base.H) : D.setting.Leaf → Prop
  | .num l i => (D.Used l ∧ dealer l.2.2 = j) ∧ i.val < width l.1
  | .nu t _ | .quot t _ => runs dealer j t.1
/-- The setting has enough holders, and room for the numbers and leaves of each dealer, for all products and for a pair for each row.
A modulus for short numbers is 1021, for numbers of ten bits. -/
structure Fit : Prop where
  ok : D.setting.Ok
  many : 2 * D.base.f + 1 ≤ Fintype.card D.base.H
  times : D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth
  rounds : ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth
  nums : Fintype.card D.setting.Num ≤ 2 ^ 20
  leaves : ∀ j, Nat.card {l // own dealer j l} ≤ 2 ^ D.base.deep
  rows : Fintype.card D.setting.Line + ∑ x, (D.prods x).length < 8 ^ D.base.top
  pairs : Fintype.card D.setting.Line ≤ Fintype.card (D.base.A × D.base.B)
  short : ∀ m, (D.base.modulus m).bits < 23 → m = D.small ∧ (D.base.modulus D.small).bits = 10
variable {dealer} (R : Fit dealer)
def ways : (s : Ring) → (c : D.setting.Rg) → Option ((D.kind s).Into (D.setting.ring c))
  | .bit, .two => some (bitInto (G := D.setting) R.ok)
  | .large, .odd m => if h : D.large = m then some (h ▸ resInto (G := D.setting) R.ok D.large) else none
  | .small, .odd m => if h : D.small = m then some (h ▸ resInto (G := D.setting) R.ok D.small) else none
  | _, _ => none
def position (j : D.base.H) : {l // own dealer j l} ↪ List.Vector Bool D.base.deep :=
  (Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using R.leaves j)).some
def pairing : D.setting.Line ↪ D.base.A × D.base.B := (Embedding.nonempty_of_card_le R.pairs).some
def frame : D.setting.Program where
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
  leafAt j x := if h : ∃ l, (position R j l).toList = x then some h.choose.1 else none
  wide := univ
  narrow := univ
  into := ways R
  lines := univ.toList
  pair l := ((pairing R l).1, some (pairing R l).2)
  scale _ := 1
  blocks _ := List.replicate D.base.top 8
  layout _ _ i := some i
  under := runs dealer
/-- The order of these dealers, with this frame. -/
def framed : D.Order := ⟨dealer, frame R⟩

theorem framed_uses (j l) : (program (framed R)).Uses j l ↔ own dealer j l := by
  cases l with
  | num l i => exact and_congr (mem_filter.trans (and_iff_right (mem_univ _))) (by simp [program])
  | nu | quot => rfl
theorem framed_under (j m) : (program (framed R)).under j m ↔ ∃ l ∈ (program (framed R)).numbers j, D.mod l.1 = m :=
  ⟨fun ⟨l, a, b, c⟩ => ⟨l, mem_filter.2 ⟨mem_univ _, a, b⟩, c⟩, fun ⟨l, a, c⟩ => ⟨l, (mem_filter.1 a).2.1, (mem_filter.1 a).2.2, c⟩⟩
theorem framed_separates : (program (framed R)).Separates := pairsSeparate _ _
  (fun _ _ _ _ _ h => (pairing R).injective (Prod.ext (Prod.mk.inj h).1 (Option.some.inj (Prod.mk.inj h).2))) fun _ _ _ => isUnit_one
theorem framed_checks (s : Ring) : (program (framed R)).Checks s := by
  cases s
  exacts [⟨.two, rfl⟩, ⟨.odd D.large, congrArg Option.isSome (dif_pos rfl)⟩, ⟨.odd D.small, congrArg Option.isSome (dif_pos rfl)⟩]
include R in
theorem Fit.more : D.base.f + 1 ≤ #(univ : Finset D.base.H) := le_trans (by omega) R.many
theorem framed_panel {k} (φ : D.setting.Form k) : (program (framed R)).Panel univ φ := ⟨Subset.rfl, R.more, fun _ => R.many⟩
theorem framed_places (p) : (program (framed R)).Fitted p ∧ (program (framed R)).round p ≤ D.times.depth := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := R.times
  have a := h1 .wide
  have lin {p w how} (h : (program (framed R)).role p = .opened univ ⟨[], w⟩ how) (t : 1 ≤ D.when p) : (program (framed R)).Fitted p :=
    fitted_opened h t (framed_panel ..) (fun _ => all_placed _ _ nofun) (framed_checks ..)
  cases p with
  | enter x =>
    by_cases e : D.Used x.1 ∧ x.2.val < width x.1.1
    · have s : D.since (.inl x) = some _ := if_pos e
      have t : (program (framed R)).round (.enter x) = D.times.enter x.1.1 := congrArg (·.getD 0) s
      exact ⟨fitted_input (if_neg (s ▸ nofun)) (t ▸ (h1 _).1) (mem_univ _), t ▸ (h1 _).2.1.trans h6⟩
    · have s : D.since (.inl x) = none := if_neg e
      have t : (program (framed R)).round (.enter x) = 0 := congrArg (·.getD 0) s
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
theorem apart : D.large ≠ D.small := fun h => by
  have e := D.toQ
  rw [h] at e
  have := Nat.card_congr (e.trans D.toP.symm).toEquiv
  simp [Common.Fq, Fp] at this
/-- The numbers in ties modulo 1021 have ten bits. -/
theorem short_ties (y : D.Order) (h : (D.base.modulus D.small).bits = 10) : (program y).Short D.small := by
  intro j _ l _ ι e hf
  have hι : ι.1 = l := by_contra fun c => hf (if_neg c)
  have hm := ι.2
  rw [hι] at hm
  show ∑ i : Fin 23, (if i.val < width l.1 then 2 ^ i.val else 0) < 2 ^ (D.base.modulus D.small).bits
  rw [h]
  obtain ⟨s, c⟩ := l
  cases s
  exacts [absurd hm apart, (by decide : ∑ i : Fin 23, (if i.val < 10 then 2 ^ i.val else 0) < 2 ^ 10)]

/-- **The order with this frame has the sizes and layouts that the engine asks for,** in each profile with rows in all rings. -/
theorem framed_shape {X : D.setting.Profile} (used : X.used = univ) (rowed : X.rowed = univ) : (program (framed R)).Shape X where
  short m h := (R.short m h).1 ▸ short_ties _ (R.short m h).2
  factors j _ l hl ι e no := if_neg fun c : ι.2.1 = l => no ⟨l, (mem_filter.1 hl).2.1, (mem_filter.1 hl).2.2, c ▸ ι.2.2⟩
  unused _ ι none o h e := by
    obtain ⟨_, x, rfl⟩ := ι
    have : ¬ D.Used x := fun u => ne_empty_of_mem (a := dealer x.2.2)
      (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, x, u, rfl⟩, x, u, rfl, rfl⟩) none
    rw [show (program (framed R)).side ⟨_, x, rfl⟩ = .public' D.base.base 0 from if_neg this, wire_public]
    rfl
  preparers := ⟨Subset.rfl, R.many⟩
  places := framed_places R
  depth := le_trans (by omega) R.times.2
  claims c := c.elim
  outputs s o u h := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨placed .., nofun⟩
  link _ := ⟨(R.times.1.1 .wide).1.trans (R.times.1.1 .wide).2.1, R.times.2, rowed ▸ mem_univ _, fun _ => used ▸ mem_univ _⟩
  dealers j _ := by
    have spec {x l} (h : (program (framed R)).leafAt j x = some l) : ∃ u, (position R j ⟨l, u⟩).toList = x := by
      simp only [program, framed, frame] at h
      split_ifs at h with e
      cases h
      exact ⟨_, e.choose_spec⟩
    simp only [framed_uses]
    refine ⟨mem_univ _, (card_le_univ _).trans R.nums, le_rfl, fun l _ => ⟨?_, fun i => ⟨placed .., ?_⟩⟩, fun x l h => (spec h).1,
      fun l h => ⟨(position R j ⟨l, h⟩).toList, ⟨(position R j _).toList_length, ?_⟩, fun x hx => (spec hx.2).2.symm⟩⟩
    · refine (sum_le_sum (g := fun i : Fin 23 => 2 ^ i.val) fun i _ => ?_).trans_lt (by decide : ∑ i : Fin 23, 2 ^ i.val < 2 ^ 23)
      simp only [program]
      split_ifs
      exacts [le_rfl, Nat.zero_le _]
    · simp only [program]
      split_ifs
      exacts [known_held .., known_public ..]
    · have e : ∃ l', (position R j l').toList = (position R j ⟨l, h⟩).toList := ⟨_, rfl⟩
      exact (dif_pos e).trans (congrArg (fun l => some l.1) ((position R j).injective (List.Vector.toList_injective e.choose_spec)))
  sides _ := placed ..
  wide := ⟨Subset.rfl, R.many⟩
  narrow := ⟨Subset.rfl, R.more⟩
  rowed _ _ _ := rowed ▸ mem_univ _
  lines := ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
  blocks _ := ⟨List.length_replicate.le, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => rowed ▸ mem_univ _⟩
  folds c o W v s := by
    have le := entries_le_sum (program (framed R)) c o W v s _ (row_le _ c o W v)
    rw [show (program (framed R)).lines = univ.toList from rfl, sum_map_toList] at le
    have pos : 0 < D.base.top := Nat.pos_of_ne_zero fun e => (Fintype.card_pos_iff.2 ⟨.coin true⟩).ne'
      (Nat.lt_one_iff.1 ((Nat.le_add_right ..).trans_lt (R.rows.trans_eq (by rw [e, pow_zero]))))
    rw [if_pos (show (program (framed R)).Folds c from fun e => pos.ne' (List.replicate_eq_nil_iff _ |>.1 e))]
    intro i hi
    refine ⟨i, ⟨?_, rfl⟩, fun m hm => Option.some.inj hm.2⟩
    exact (((hi.trans le).trans sum_rowProducts).trans_lt R.rows).trans_eq (List.prod_replicate ..).symm
theorem framed_last : (program (framed R)).last ≤ D.times.depth + D.base.top + 1 := by
  have h : (program (framed R)).height ≤ D.base.top := Finset.sup_le fun c _ => List.length_replicate.le
  have d : (program (framed R)).depth = D.times.depth := rfl
  have t : (program (framed R)).tail = 0 := rfl
  unfold Setting.Program.last Setting.Program.closing Setting.Program.span
  split_ifs <;> omega
end ExactSeeds.Prep.Key.Written
