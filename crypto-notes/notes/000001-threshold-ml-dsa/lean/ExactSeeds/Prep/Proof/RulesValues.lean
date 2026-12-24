import ExactSeeds.Prep.Proof.RulesPlain
import ExactSeeds.Proof.LinesBits
/-! # The values of numbers and sides of ties -/
noncomputable section
namespace ExactSeeds.Prep.Proof.Rules
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Program known)
open SeedEngine.Proof.Plain

/-- A sum over owners and their numbers is a sum over numbers. -/
theorem sum_owned {H L R : Type} [Fintype L] [AddCommMonoid R] (o : L → Option H) {S : Finset H} {T : H → Finset L}
    (hS : ∀ j, j ∈ S ↔ ∃ l, o l = some j) (hT : ∀ j l, l ∈ T j ↔ o l = some j) (f : H → L → R) :
    ∑ j ∈ S, ∑ l ∈ T j, f j l = ∑ l, (o l).elim 0 (f · l) := by
  rw [sum_comm' (t' := univ) (s' := fun l => (o l).toFinset)]
  · exact sum_congr rfl fun l _ => by cases o l <;> simp
  · intro j l
    simp only [hS, hT, Option.mem_toFinset, Option.mem_def, mem_univ, and_true]
    exact ⟨fun h => h.2, fun h => ⟨⟨l, h⟩, h⟩⟩

/-- The number of the engine with the weights of the first `w` digits. -/
theorem number_eq {w : ℕ} (hw : w ≤ 23) (β : Fin 23 → Bool) (f : ℕ → Bit) (h : ∀ i : Fin 23, i.val < w → (β i ↔ f i ≠ 0)) :
    SeedEngine.number (fun i : Fin 23 => if i.val < w then 2 ^ i.val else 0) β = num w f := by
  have e : range w = (range 23).filter (· < w) := by ext i; simp; omega
  rw [num, e, sum_filter, ← Fin.sum_univ_eq_sum_range (fun i => if i < w then (f i).val * 2 ^ i else 0)]
  refine sum_congr rfl fun i _ => ?_
  beta_reduce
  split_ifs with hi
  · have := h i hi
    generalize β i = b at this
    generalize f i = a at this
    rw [mul_comm]
    congr 1
    revert a b
    decide
  · exact zero_mul _

variable {N : ℕ} {D : Design N} (y : D.Order)

theorem width_le (s : Stock) : s.width ≤ 23 := by cases s <;> simp [Stock.width]
/-- Residues of a stock fit the bits of its numbers. -/
theorem val_lt (s : Stock) (x : D.base.Res (D.mod s)) : x.val < 2 ^ s.width := by
  have hq : (D.base.modulus D.large).p = 8380417 :=
    (Nat.card_zmod _).symm.trans ((Nat.card_congr D.toQ.toEquiv).symm.trans (Nat.card_zmod _))
  have hp : (D.base.modulus D.small).p = 1021 :=
    (Nat.card_zmod _).symm.trans ((Nat.card_congr D.toP.toEquiv).symm.trans (Nat.card_zmod _))
  refine x.val_lt.trans_le ?_
  cases s
  exacts [hq.trans_le (by decide), hq.trans_le (by decide), hp.trans_le (by decide : _ ≤ 2 ^ 10),
    hp.trans_le (by decide : _ ≤ 2 ^ 10)]

/-! ## Pieces -/

/-- The sum of the pieces in the streams that are listed. -/
def pieces {α : Type} [AddCommMonoid α] (t : D.setting.Sets → Option D.setting.Stream) (g : D.setting.Stream → α) : α :=
  ∑ U, ((t U).map g).getD 0
/-- The listed streams of the sets without `j`. -/
def hide (j : D.base.H) (t : D.setting.Sets → Option D.setting.Stream) : D.setting.Sets → Option D.setting.Stream :=
  fun U => if j ∈ U.1 then none else t U

theorem hide_known {j} (hj : j ∈ D.base.plus.1) (t : D.setting.Sets → D.setting.Stream) :
    hide j (known t) = Program.held (G := D.setting) j t := funext fun U => by
  by_cases hU : j ∈ U.1
  · exact (if_pos hU).trans (if_pos hU).symm
  · exact (if_neg hU).trans ((if_neg fun e : U = D.base.plus => hU (e ▸ hj)).trans (if_neg hU).symm)
theorem pieces_held {α : Type} [AddCommMonoid α] (j) (t : D.setting.Sets → D.setting.Stream) (g : D.setting.Stream → α) :
    pieces (Program.held j t) g = ∑ U : D.setting.Sets, if j ∈ U.1 then 0 else g (t U) :=
  sum_congr rfl fun U _ => by by_cases hU : j ∈ U.1 <;> simp [Program.held, hU]

/-- The number of a column, from the pieces of its masks and the replies. -/
def entered (c : Col D.n D.ι) (t : D.setting.Sets → Option D.setting.Stream) (e : D.setting.Replies) : ℕ :=
  bits c.1.width fun i : Fin 23 => pieces t (·.2 (.enter (c, i))) + e (.enter (c, i))
/-- The number of a leader of a gate. -/
def summand (l : Fin D.n) (d : Fin D.base.f) (t : D.setting.Sets → Option D.setting.Stream) : ℕ :=
  bits 10 fun i => pieces t (·.1.2.2.1 l d i)

variable (h : D.setting.Hand) (e : D.setting.Replies)

theorem up_ne (a : Bit) : D.base.bits.up a ≠ 0 ↔ a ≠ 0 :=
  Iff.not ⟨fun h => (D.base.bits.pr_up a).symm.trans ((congrArg _ h).trans (map_zero _)), fun h => h ▸ map_zero _⟩
theorem up_pieces (j) (g : D.setting.Stream → Bit) : D.base.bits.up (pieces (Program.held j h.t) g) =
    ∑ U : D.setting.Sets, if j ∈ U.1 then 0 else D.base.bits.up (g (h.t U)) := by
  rw [pieces_held]
  refine (map_sum (ZMod.castHom (dvd_refl 2) D.base.E) _ _).trans (sum_congr rfl fun U _ => ?_)
  split_ifs
  exacts [map_zero _, rfl]

theorem before_of_lt {p r} (hp : (program y).round p < r) : (program y).before r e p = e p := if_pos hp

theorem num_column (hT : D.times.Ok) {c : Col D.n D.ι} (hc : D.Used y.r c) (j) :
    (program y).num h e j (.inl c) = entered c (Program.held j h.t) e := by
  refine number_eq (width_le _) _ _ fun i hi => ?_
  rw [decide_eq_true_iff, bit_column y j c hi, dif_pos i.2, ← up_ne (D := D)]
  refine iff_of_eq (congrArg (· ≠ 0) ?_)
  refine (wire_held (program y) none h _ (.enter (c, i)) _ _ _).trans ?_
  rw [wire_mask_some_none, 
    before_of_lt y e (r := (program y).tied + 1) ((round_column y hc hi).trans_lt (Nat.lt_succ_of_le (hT.1 _).2))]
  exact (congrArg (· + D.base.bits.up (e (.enter (c, i)))) (up_pieces h j (·.2 (.enter (c, i)))).symm).trans
    (map_add (ZMod.castHom (dvd_refl 2) D.base.E) _ _).symm

theorem num_gate (l d) : (program y).num h e (y.leader l d) (.inr (l, d)) = summand l d (Program.held (y.leader l d) h.t) := by
  unfold summand bits
  refine number_eq (w := 10) (by decide) _ _ fun i hi => ?_
  have e₁ : (program y).wire (leaderBit y l d i) none h ((program y).before ((program y).tied + 1) e) =
      D.base.bits.up (pieces (Program.held (y.leader l d) h.t) (·.1.2.2.1 l d ⟨i, hi⟩)) := by
    rw [up_pieces, leaderBit, wire_known_none]
    simp only [dif_pos hi]
  rw [decide_eq_true_iff, dif_pos hi, ← up_ne (D := D), ← e₁]
  rfl

/-- The public part of the tie of a column stands once the column is entered. -/
theorem shift_before (hT : D.times.Ok) (c : Col D.n D.ι) {r} (hr : D.times.enter c.1.family ≤ r) :
    shift (seen y ((program y).before r e)) c = shift (seen y e) c := by
  obtain ⟨s, g, d⟩ := c
  cases s
  case round =>
    have : (seen y ((program y).before r e)).diff = (seen y e).diff := by
      suffices ∀ l, pub y ((program y).before r e) (.diff l) = pub y e (.diff l) by simp only [seen, decode, this]
      intro l
      by_cases hl : l < D.count y.r .round
      · refine (if_pos hl).trans ((before_of_lt y e ?_).trans (if_pos hl).symm)
        exact (if_pos hl : D.when y.r (.diff l) = _).trans_lt (hT.2.2.2.1.trans_le hr)
      · exact (if_neg hl).trans (if_neg hl).symm
    simp only [shift, absorbed, this]
  all_goals rfl

theorem wire_side_column (hT : D.times.Ok) {c : Col D.n D.ι} (hc : D.Used y.r c) :
    (program y).wire (side y ⟨_, .inl c, rfl⟩) none h ((program y).before (D.times.tied + 1) e) =
      sign c.1 * pieces (Program.held (y.dealer c.2.2) h.t) (·.1.1 c) + shift (seen y e) c := by
  rw [side_column y hc, wire_add_none, wire_public, wire_map, column, wire_known_none, pieces_held,
    ← shift_before y e hT c (Nat.le_succ_of_le (hT.1 _).2)]
  simp [SeedEngine.Kind.Map.times, mul_sum]

theorem wire_side_gate (hT : D.times.Ok) {l : Fin D.n} (hl : l < 1536 * y.r.gates) :
    (program y).wire (side y ⟨_, .inr l, rfl⟩) none h ((program y).before (D.times.tied + 1) e) =
      e (.sum l) - (program y).summed h e (.sum l) := by
  have e₁ : (program y).summed h e (.sum l) = -∑ U, D.toQ ((h.t U).1.2.1 l) := by
    simp only [Program.summed, role_sum y hl, linear_one, List.map_singleton, List.sum_singleton]
    rw [wire_map, drawnWire, wire_drawn_none]
    simp [SeedEngine.Kind.Map.times]
  have e₂ : pub y ((program y).before (D.times.tied + 1) e) (.sum l) = e (.sum l) :=
    (if_pos hl).trans (before_of_lt y e ((if_pos hl : D.when y.r (.sum l) = _).trans_lt (Nat.lt_succ_of_le hT.2.2.2.2.2.2.2.2.1)))
  rw [e₁, side_gate y hl, wire_add_none, wire_public, drawnWire, wire_drawn_none, sub_neg_eq_add, add_comm, ← e₂]

/-- An honest dealer's number meets its tie on any public values. -/
theorem entered_honest (hT : D.times.Ok) {c : Col D.n D.ι} (hc : D.Used y.r c) (x)
    (hs : (program y).Stands h x e (y.dealer c.2.2)) : (entered c (Program.held (y.dealer c.2.2) h.t) e : D.base.Res (D.mod c.1)) =
      sign c.1 * pieces (Program.held (y.dealer c.2.2) h.t) (·.1.1 c) + shift (seen y e) c := by
  set V := sign c.1 * pieces (Program.held (y.dealer c.2.2) h.t) (·.1.1 c) + shift (seen y e) c with hV
  have : entered c (Program.held (y.dealer c.2.2) h.t) e = num c.1.width (bit V.val) := by
    refine ExactSeeds.Proof.num_congr fun i hi => ?_
    have hi' : i < 23 := hi.trans_le (width_le _)
    have hr := role_enter y (x := (c, ⟨i, hi'⟩)) (by simp [since_column y hc (i := ⟨i, hi'⟩) hi])
    rw [dif_pos hi']
    beta_reduce
    rw [hs _ _ hr]
    simp only [Program.truth, hr]
    rw [pr_masked_input (program y) h hr, seen_pub, round_column y hc (i := ⟨i, hi'⟩) hi, shift_before y e hT c le_rfl, pieces_held]
    exact add_sub_cancel _ _
  rw [this, ExactSeeds.Proof.num_bit, Nat.mod_eq_of_lt (val_lt _ _), ZMod.natCast_zmod_val]

end ExactSeeds.Prep.Proof.Rules
