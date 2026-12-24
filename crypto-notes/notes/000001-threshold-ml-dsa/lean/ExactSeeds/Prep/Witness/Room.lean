import ExactSeeds.Prep.Witness.Fitted
/-! # A frame for the programs of a design

All holders prepare and send, each kind of value is checked in its ring, each row has a weight of its own, and trees and levels are
as deep as the setting allows. If the trees have room for all leaves, and the levels of eight for all products of nodes, powers and
trees, each order with this frame has the sizes and layouts that the engine asks for. Ties take the long form, on numbers of up to
23 bits. The design takes weights as products from two short vectors, so its frame is smaller. -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Form)
open SeedEngine.Proof.Plain
open scoped BigOperators

/-- The products of all rows, from a bound for each line. -/
theorem entries_le_sum {G : Setting} (P : G.Program) (c : G.Rg) (o : Option G.H) (W : G.World) (v : G.Seen) (s : G.σ)
    (m : G.Line → ℕ) (h : ∀ l, (P.row c o W v l).prods.length ≤ m l) : (P.entries c o W v s).length ≤ (P.lines.map m).sum := by
  rw [Setting.Program.entries, List.length_flatMap]
  exact List.sum_le_sum fun l _ => List.length_map .. |>.trans_le ((List.length_filter_le ..).trans (h l))

variable {N : ℕ} (D : Design N)
variable {D} in
/-- The numbers of a dealer with at most `c` columns in each group. -/
theorem numbers_le (y : D.Order) (fits : ∀ s, D.count y.r s + D.M ≤ D.n) {c : ℕ} {j} (few : #{d | y.dealer d = j} ≤ c) :
    #((program y).numbers j) ≤ 11 * (D.n / D.M * c) + D.n * D.base.f := by
  refine (card_le_card (t := ((univ : Finset Stock) ×ˢ (univ.filter fun g : Fin D.n => g.val < D.n / D.M) ×ˢ
    univ.filter fun d => y.dealer d = j).disjSum univ) fun l hl => ?_).trans ?_
  · rcases l with a | x
    · have e : owner y (.inl a) = some j := (mem_filter.1 hl).2
      simp only [owner] at e
      split_ifs at e with u
      have lt : a.2.1.val < D.n / D.M := (Nat.le_div_iff_mul_le (NeZero.pos _)).2 (by
        have := fits a.1
        rw [Nat.succ_mul, mul_comm]
        exact (Nat.add_le_add_right (le_of_lt u) _).trans this)
      simpa [lt] using e
    · simp
  · have : Fintype.card Stock = 11 := (Fintype.card_congr (proxy_equiv% Stock)).symm.trans (by decide)
    simp only [card_disjSum, card_product, card_univ, this, Fintype.card_prod, Fintype.card_fin, Fin.card_filter_val_lt]
    gcongr
    exact min_le_right ..
/-- The setting has enough holders, rounds in order, and room for all leaves and for a weight for each row. -/
structure Room : Prop where
  ok : D.setting.Ok
  many : 2 * D.base.f + 1 ≤ Fintype.card D.base.H
  times : D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth
  rounds : ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth
  leaves : Fintype.card D.setting.Leaf ≤ 2 ^ D.base.deep
  pairs : Fintype.card D.setting.Line ≤ Fintype.card D.base.A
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
/-- The leaves of a dealer that runs all sums. -/
def own (y : D.Order) (j : D.base.H) : D.setting.Leaf → Prop
  | .num l i => (program y).Uses j (.num l i)
  | _ => True
/-- The order with the frame for its own leaves. -/
def framed (y : D.Order) : D.Order := { y with frame := frame R (own y) }

variable (y : D.Order)
theorem framed_uses : (program (framed R y)).Uses = own y := by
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
/-- The products of a row. -/
def rowProducts : D.setting.Line → ℕ
  | .place (.node x) => (D.prods y.r x).length
  | .place (.power ..) | .layer .. => 1
  | _ => 0
theorem row_le (c o W v l) : ((program (framed R y)).row c o W v l).prods.length ≤ rowProducts y l := by
  cases l with
  | place p =>
    have key : match role (framed R y) p with
        | .kept _ φ | .opened _ φ _ => φ.prods.length ≤ rowProducts y (.place p) | _ => True := by
      cases p <;> simp only [role] <;> (try split_ifs) <;> simp [rowProducts, framed]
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

include near apart in
/-- **An order with this frame has the sizes and layouts that the engine asks for,** in each profile with rows in all rings, if
both moduli have the long form. -/
theorem framed_shape {X : D.setting.Profile} (used : X.used = univ) (rowed : X.rowed = univ)
    (nums : ∀ j, #((program y).numbers j) ≤ 2 ^ 20)
    (pos : 0 < D.base.top) (rows : 384 * D.n + Fintype.card D.base.H * SeedEngine.parts D.base.deep +
      ∑ x, (D.prods y.r x).length < 8 ^ D.base.top)
    (long : ∀ m, ¬ (D.base.modulus m).bits < 23 := by intro m; cases m <;> exact Nat.lt_irrefl 23) :
    (program (framed R y)).Shape X where
  short m h := absurd h (long m)
  preparers := ⟨Subset.rfl, R.many⟩
  places := framed_places R near apart
  depth := le_trans (by omega) R.times.2
  claims c := c.elim
  outputs s o u h := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨(fine_out _ s o w hw).1, nofun⟩
  link _ := ⟨(R.times.1.1 .nonce).1.trans (R.times.1.1 .nonce).2, R.times.2, rowed ▸ mem_univ _, fun _ => used ▸ mem_univ _⟩
  dealers j _ := by
    have spec {x l} (h : (program (framed R y)).leafAt j x = some l) : own y j l ∧ (position R l).toList = x := by
      simp only [program, framed, frame] at h
      split_ifs at h with e
      exact Option.some.inj h ▸ e.choose_spec
    rw [framed_uses]
    refine ⟨mem_univ _, nums j, le_rfl, fun l hl => ⟨?_, framed_bit R (mem_filter.1 hl).2⟩,
      fun x l h => (spec h).1, fun l h => ⟨(position R l).toList, ⟨(position R l).toList_length, ?_⟩, fun x hx => (spec hx.2).2.symm⟩⟩
    · refine (sum_le_sum (g := fun i : Fin 23 => 2 ^ i.val) fun i _ => ?_).trans_lt (by decide : ∑ i : Fin 23, 2 ^ i.val < 2 ^ 23)
      simp only [program]
      split_ifs
      exacts [le_rfl, Nat.zero_le _]
    · have e : ∃ l', own y j l' ∧ (position R l').toList = (position R l).toList := ⟨l, h, rfl⟩
      exact (dif_pos e).trans (congrArg some ((position R).injective (List.Vector.toList_injective e.choose_spec.2)))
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
    exact (((hi.trans le).trans (sum_rowProducts y)).trans_lt rows).trans_eq (List.prod_replicate ..).symm
end Room
end ExactSeeds.Prep.Witness
