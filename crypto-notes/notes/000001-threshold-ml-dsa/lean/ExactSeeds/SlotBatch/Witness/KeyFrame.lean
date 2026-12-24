import ExactSeeds.SlotBatch.Statement.KeyProgram
import ExactSeeds.SlotBatch.Witness.Bundles
import ExactSeeds.Prep.Witness.Room
/-! # A frame for key generation on slots

All holders prepare and send, each kind of value is checked in its ring, and each row has a weight of its own. All kept and open places
travel in bundles that are filled slot by slot. If the setting has spare parties and room for leaves, rows and bundles, then each choice
of dealers and slots has a frame with the sizes, slots and bundles that the engine asks for. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Key.Framed
open Classical Finset Function KeyBatch Lines Key.Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Form)
open SeedEngine.Proof.Plain
open ExactSeeds.Prep (Ring)
open SlotBatch.Witness (Lanes)
open ExactSeeds.Prep.Witness (fitted_idle fitted_input fitted_kept fitted_opened bitInto resInto entries_le_sum)
open scoped BigOperators

section Laid
variable {G : Setting} [G.Chosen] {k : SeedEngine.Kind G.H G.σ}
theorem all_formIn (s : G.σ) (φ : G.Form k) {T : G.Wire k → Prop} (h : ∀ w, T (inSlot s w)) : (formIn s φ).All T :=
  ⟨fun t ht => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht; exact ⟨h _, h _, rfl⟩,
    fun w hw => by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hw; exact h _⟩
/-- A kept or open place of a laid program has its form in the slot of its mask. -/
theorem packs_laid {P : G.Program} {ℓ : Placing G} {p b} (c : (laid P ℓ).Checked p)
    (r : (laid P ℓ).round p = (laid P ℓ).when (.bundle b)) : (laid P ℓ).Packs p b := by
  unfold Setting.Program.Packs
  have e : (laid P ℓ).role p = roleIn (ℓ.place p) (P.role p) := rfl
  rcases c with ⟨S, φ, c⟩ | ⟨how, S, φ, c⟩ <;> rw [c] <;> rw [e] at c <;> cases h : P.role p <;> rw [h] at c <;> cases c
  all_goals exact ⟨r, all_formIn _ _ fun _ => rfl⟩
end Laid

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
/-- The setting has enough holders with spare parties, room for all numbers and leaves, levels that hold all rows and products or no level
and `3 f + 1` holders, a weight for each row, and names for all bundles. -/
structure Roomy (L : Lanes D.setting) : Prop where
  ok : D.setting.Ok
  many : 2 * D.base.f + 1 ≤ Fintype.card D.base.H
  times : D.times.Ok ∧ D.times.tied + 4 ≤ D.times.depth
  rounds : ∀ x, 1 ≤ D.round x ∧ D.round x ≤ D.times.depth
  nums : Fintype.card D.setting.Num ≤ 2 ^ 20
  leaves : Fintype.card D.setting.Leaf ≤ 2 ^ D.base.deep
  rows : if D.base.top = 0 then 3 * D.base.f + 1 ≤ Fintype.card D.base.H
    else Fintype.card D.setting.Line + ∑ x, (D.prods x).length < 8 ^ D.base.top
  pairs : Fintype.card D.setting.Line ≤ Fintype.card D.base.A
  spare : ∀ P : D.setting.Program, P.preparers = univ → P.Spare
  names : ∀ s, ∀ r ≤ D.times.depth, ∀ i < Fintype.card D.setting.Place, L.name s r i ≠ none
variable {D} {L : Lanes D.setting} (R : Roomy D L)
/-- Each kind is checked in one ring. -/
def ways : (s : Ring) → (c : D.setting.Rg) → Option ((D.kind s).Into (D.setting.ring c))
  | .bit, .two => some (bitInto (G := D.setting) R.ok)
  | .large, .odd m => if h : D.large = m then some (h ▸ resInto (G := D.setting) R.ok D.large) else none
  | .small, .odd m => if h : D.small = m then some (h ▸ resInto (G := D.setting) R.ok D.small) else none
  | _, _ => none
def position : D.setting.Leaf ↪ List.Vector Bool D.base.deep :=
  (Embedding.nonempty_of_card_le (by simpa using R.leaves)).some
def pairing : D.setting.Line ↪ D.base.A := (Embedding.nonempty_of_card_le R.pairs).some
/-- The frame, for the leaves `uses` of each dealer and the bundles of the program `P`. -/
def frame (uses : D.base.H → D.setting.Leaf → Prop) (P : Option D.setting.Program) : D.setting.Program where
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
  bundle := P.elim (fun _ => none) L.bundle
  pack := P.elim (fun _ _ => default) L.pack
theorem frame_leaf {uses P j x l} (h : (frame R uses P).leafAt j x = some l) : uses j l ∧ (position R l).toList = x := by
  simp only [frame] at h
  split_ifs at h with e
  exact Option.some.inj h ▸ e.choose_spec
variable (dealer : D.ι → D.base.H) (σ : D.Slots)
/-- The program with no leaves and no bundles. -/
def first : D.setting.Program := program ⟨dealer, frame R (fun _ _ => False) none, σ⟩
/-- The order of some dealers and slots, with the frame for its own leaves and bundles. -/
def framed : D.Order := ⟨dealer, frame R (first R dealer σ).Uses (some (first R dealer σ)), σ⟩
theorem framed_uses : (program (framed R dealer σ)).Uses = (first R dealer σ).Uses := by
  have n (y : D.Order) : (program y).numbers = fun j => ({x | D.Used x ∧ y.dealer x.2.2 = j} : Finset _) := rfl
  have w (y : D.Order) : (program y).weight = fun _ x i => if i.val < width x.1 then 2 ^ i.val else 0 := rfl
  have u (y : D.Order) : (program y).under = y.frame.under := rfl
  funext j l
  cases l <;> simp only [Setting.Program.Uses, first, framed, n, w, u, frame]
/-- Roles read the dealers and the two panels only. -/
theorem role_congr {y y' : D.Order} (a : y.dealer = y'.dealer) (b : y.frame.wide = y'.frame.wide) (c : y.frame.narrow = y'.frame.narrow)
    (p) : role y p = role y' p := by
  have col : column y = column y' := funext fun x => by rw [column, column, a]
  have rows : rows y = rows y' := by funext F u z; rw [Design.rows, Design.rows, col]
  have bit : bitWire y = bitWire y' := by funext ρ x; rw [bitWire, bitWire, a]
  cases p <;> simp only [role, keyP, a, b, c, rows, bit]
theorem framed_role (p) : (program (framed R dealer σ)).role p = (first R dealer σ).role p := by
  have r (y : D.Order) : (program y).role p = roleIn (G := D.setting) (y.slots.place p) (role y p) := rfl
  rw [first, r, r, role_congr (y := framed R dealer σ) (y' := ⟨dealer, frame R (fun _ _ => False) none, σ⟩) rfl rfl rfl p]
  rfl
theorem framed_checked (p) : (program (framed R dealer σ)).Checked p ↔ (first R dealer σ).Checked p := by
  simp only [Setting.Program.Checked, Setting.Program.Opens, framed_role]
theorem framed_separates : (program (framed R dealer σ)).Separates :=
  pairsSeparate _ _ (fun _ _ _ _ _ h => (pairing R).injective (congrArg Prod.fst h)) fun _ _ _ => isUnit_one
theorem framed_checks (s : Ring) : (program (framed R dealer σ)).Checks s := by
  cases s
  exacts [⟨.two, rfl⟩, ⟨.odd D.large, congrArg Option.isSome (dif_pos rfl)⟩, ⟨.odd D.small, congrArg Option.isSome (dif_pos rfl)⟩]
include R in
theorem Roomy.more : D.base.f + 1 ≤ #(univ : Finset D.base.H) := le_trans (by omega) R.many
theorem framed_panel {k} (φ : D.setting.Form k) : (program (framed R dealer σ)).Panel univ φ := ⟨Subset.rfl, R.more, fun _ => R.many⟩
/-- The products of a row. -/
def rowProducts : D.setting.Line → ℕ | .place (.node x) => (D.prods x).length | _ => 1
theorem row_le (y : D.Order) (c o W v l) : ((program y).row c o W v l).prods.length ≤ rowProducts l := by
  cases l with
  | place p =>
    have key : match (program y).role p with
        | .kept _ φ | .opened _ φ _ => φ.prods.length ≤ rowProducts (D := D) (.place p) | _ => True := by
      change match roleIn _ (role y p) with
        | .kept _ φ | .opened _ φ _ => φ.prods.length ≤ rowProducts (D := D) (.place p) | _ => True
      cases p <;> simp only [role] <;> (try split_ifs) <;> simp [rowProducts, roleIn, formIn]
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
theorem framed_places (p) : (program (framed R dealer σ)).Fitted p ∧ (program (framed R dealer σ)).round p ≤ D.times.depth := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, -⟩ := R.times
  have a := h1 .wide
  have kept {p φ} (h : role (framed R dealer σ) p = .kept univ φ) (t : 1 ≤ D.when p) : (program (framed R dealer σ)).Fitted p :=
    fitted_kept (congrArg (roleIn _) h) t (framed_panel ..) (fun _ => all_formIn _ _ fun _ => placed ..) (framed_checks ..)
  have opened {p φ how} (h : role (framed R dealer σ) p = .opened univ φ how) (t : 1 ≤ D.when p) :
      (program (framed R dealer σ)).Fitted p :=
    fitted_opened (congrArg (roleIn _) h) t (framed_panel ..) (fun _ => all_formIn _ _ fun _ => placed ..) (framed_checks ..)
  cases p with
  | enter x =>
    by_cases e : D.Used x.1 ∧ x.2.val < width x.1.1
    · have s : D.since (.inl x) = some _ := if_pos e
      have t : (program (framed R dealer σ)).round (.enter x) = D.times.enter x.1.1 := congrArg (·.getD 0) s
      exact ⟨fitted_input (congrArg (roleIn _) (if_neg (s ▸ nofun))) (t ▸ (h1 _).1) (mem_univ _), t ▸ (h1 _).2.1.trans h6⟩
    · have s : D.since (.inl x) = none := if_neg e
      have t : (program (framed R dealer σ)).round (.enter x) = 0 := congrArg (·.getD 0) s
      exact ⟨fitted_idle (congrArg (roleIn _) (if_pos s)) t, t ▸ Nat.zero_le _⟩
  | node x => exact ⟨kept rfl (R.rounds x).1, (R.rounds x).2⟩
  | opens x =>
    have t : 1 ≤ D.times.opens x ∧ D.times.opens x ≤ D.times.depth := by
      rcases x with ⟨i, k | k⟩ <;> simp only [Times.opens, Sum.elim_inl, Sum.elim_inr] <;> omega
    exact ⟨opened rfl t.1, t.2⟩
  | square l => exact ⟨kept rfl le_rfl, show 1 ≤ _ by omega⟩
  | cube l => exact ⟨opened rfl one_le_two, show 2 ≤ _ by omega⟩
  | diff j => exact ⟨opened rfl (show 1 ≤ D.times.diff by omega), show D.times.diff ≤ _ by omega⟩
  | seed i e => exact ⟨opened rfl (show 1 ≤ D.times.seed by omega), h5.le⟩
  | image k => exact ⟨opened rfl (Nat.succ_pos _), h5⟩
  | againQ x | againP x =>
    by_cases g : D.again
    · exact ⟨kept (if_pos g) (le_of_le_of_eq (by omega) (if_pos g).symm), (if_pos g).le⟩
    · exact ⟨fitted_idle (congrArg (roleIn _) (if_neg g)) (if_neg g), (if_neg g).le.trans (Nat.zero_le _)⟩
theorem framed_bit (j l i) : (program (framed R dealer σ)).Known j ((program (framed R dealer σ)).bit j l i) := by
  refine ⟨?_, fun _ c => c.elim⟩
  have : (flat (framed R dealer σ)).Known j ((flat (framed R dealer σ)).bit j l i) := by
    simp only [flat]
    split_ifs
    exacts [known_held .., known_public ..]
  exact this.1
/-- **All kept and open places are packed.** -/
theorem framed_packed {p} (h : (program (framed R dealer σ)).Checked p) : (program (framed R dealer σ)).bundle p ≠ none := by
  have c := (framed_checked R dealer σ p).1 h
  exact (if_pos c).trans_ne (R.names _ _ (framed_places R dealer σ p).2 _
    ((Nat.div_le_self ..).trans_lt ((Lanes.rank_lt c).trans_le (card_le_univ _))))
/-- Each packed value reads back. -/
theorem framed_back {p b} (h : (program (framed R dealer σ)).bundle p = some b) (τ : D.setting.Replies) :
    L.value (first R dealer σ) p b ((program (framed R dealer σ)).joined b (fun x => (D.setting.kind _).up (τ x))
      ((program (framed R dealer σ)).maskSlot p)) = τ p :=
  Lanes.value_joined (P := first R dealer σ) (P' := program (framed R dealer σ)) rfl rfl rfl h τ

/-- **An order with this frame has the sizes, slots and bundles that the engine asks for,** in each profile with rows in all rings. -/
theorem framed_shape {X : D.setting.Profile} (used : X.used = univ) (rowed : X.rowed = univ)
    (long : ∀ m, ¬ (D.base.modulus m).bits < 23) :
    (program (framed R dealer σ)).Shape X where
  short m h := absurd h (long m)
  preparers := ⟨Subset.rfl, R.many⟩
  places := framed_places R dealer σ
  depth := le_trans (by omega) R.times.2
  claims c := c.elim
  outputs s o u h := by
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 hv).2
    exact ⟨placed .., nofun⟩
  packs p b h := ⟨R.spare _ rfl, packs_laid ((framed_checked R dealer σ p).2 (Lanes.bundle_some h).1) (Lanes.round_eq rfl rfl h)⟩
  link _ := ⟨(R.times.1.1 .wide).1.trans (R.times.1.1 .wide).2.1, R.times.2, rowed ▸ mem_univ _, fun _ => used ▸ mem_univ _⟩
  dealers j _ := by
    have spec {x l} (h : (program (framed R dealer σ)).leafAt j x = some l) := frame_leaf R (P := some (first R dealer σ)) h
    rw [framed_uses]
    refine ⟨mem_univ _, (card_le_univ _).trans R.nums, le_rfl, fun l _ => ⟨?_, fun i => ⟨placed .., framed_bit R dealer σ j l i⟩⟩,
      fun x l h => (spec h).1, fun l h => ⟨(position R l).toList, ⟨(position R l).toList_length, ?_⟩, fun x hx => (spec hx.2).2.symm⟩⟩
    · refine (sum_le_sum (g := fun i : Fin 23 => 2 ^ i.val) fun i _ => ?_).trans_lt (by decide : ∑ i : Fin 23, 2 ^ i.val < 2 ^ 23)
      simp only [program, laid, flat]
      split_ifs
      exacts [le_rfl, Nat.zero_le _]
    · have e : ∃ l', (first R dealer σ).Uses j l' ∧ (position R l').toList = (position R l).toList :=
        ⟨l, h, rfl⟩
      exact (dif_pos e).trans (congrArg some ((position R).injective (List.Vector.toList_injective e.choose_spec.2)))
  sides _ := placed ..
  wide := ⟨Subset.rfl, R.many⟩
  narrow := ⟨Subset.rfl, R.more⟩
  rowed _ _ _ := rowed ▸ mem_univ _
  lines := ⟨nodup_toList _, fun l => mem_toList.2 (mem_univ l)⟩
  blocks _ := ⟨List.length_replicate.le, fun b hb => by rw [List.eq_of_mem_replicate hb]; norm_num, fun _ => rowed ▸ mem_univ _⟩
  folds c o W v s := by
    have rows := R.rows
    split_ifs at rows with flat
    · exact (if_neg fun e : (program (framed R dealer σ)).Folds c => e ((List.replicate_eq_nil_iff _).2 flat)).mpr (.inr rows)
    have le := entries_le_sum (program (framed R dealer σ)) c o W v s _ (row_le _ c o W v)
    rw [show (program (framed R dealer σ)).lines = univ.toList from rfl, sum_map_toList] at le
    rw [if_pos (show (program (framed R dealer σ)).Folds c from fun e => flat (List.replicate_eq_nil_iff _ |>.1 e))]
    intro i hi
    refine ⟨i, ⟨?_, rfl⟩, fun m hm => Option.some.inj hm.2⟩
    exact (((hi.trans le).trans sum_rowProducts).trans_lt rows).trans_eq (List.prod_replicate ..).symm
/-- A run has one round for each level and one more after the rounds of the program, and none if there is no level. -/
theorem framed_last : (program (framed R dealer σ)).last ≤ D.times.depth + D.base.top + if D.base.top = 0 then 0 else 1 := by
  have h : (program (framed R dealer σ)).height ≤ D.base.top := Finset.sup_le fun c _ => List.length_replicate.le
  have d : (program (framed R dealer σ)).depth = D.times.depth := rfl
  have t : (program (framed R dealer σ)).tail = 0 := rfl
  unfold Setting.Program.last Setting.Program.closing Setting.Program.span
  split_ifs <;> omega

/-! ## The number of places -/

theorem card_place {c g n : ℕ} {ι Node : Type} [Fintype ι] [Fintype Node] : Fintype.card (Place c g n ι Node) ≤
    Fintype.card (In n ι) + Fintype.card Node + (51 * g + 2 * c + 7424) := by
  rw [Fintype.card_congr (proxy_equiv% Place c g n ι Node).symm]
  simp
  omega
end ExactSeeds.SlotBatch.Prep.Key.Framed
