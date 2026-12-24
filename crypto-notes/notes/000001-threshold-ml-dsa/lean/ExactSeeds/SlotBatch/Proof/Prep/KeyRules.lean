import ExactSeeds.SlotBatch.Proof.Prep.KeyRulesPlain
import ExactSeeds.Prep.Proof.RulesValues
import SeedEngine.Proof.PlainRules
import ExactSeeds.SlotBatch.Proof.Layout
/-! # The program of key generation meets the rules of the engine -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep
namespace Key.Rules
open Classical Finset Function KeyBatch Lines Key.Design
open SeedEngine (Setting)
open ExactSeeds.Prep (Ring)
open ExactSeeds.Prep.Key.Design (since through line)
open SeedEngine.Setting (Wire Program known)
open SeedEngine.Proof.Plain
open ExactSeeds.Prep.Design (bits)
open ExactSeeds.Prep.Proof.Rules (number_eq sum_owned)

variable {D : Design} (y : D.Order)

theorem width_le (F : Family) : width F ≤ 23 := by cases F <;> simp [width]
/-- Residues of a family fit the bits of its numbers. -/
theorem val_lt (F : Family) (x : D.base.Res (D.mod F)) : x.val < 2 ^ width F := by
  have hq : (D.base.modulus D.large).p = 8380417 :=
    (Nat.card_zmod _).symm.trans ((Nat.card_congr D.toQ.toEquiv).symm.trans (Nat.card_zmod _))
  have hp : (D.base.modulus D.small).p = 1021 :=
    (Nat.card_zmod _).symm.trans ((Nat.card_congr D.toP.toEquiv).symm.trans (Nat.card_zmod _))
  refine x.val_lt.trans_le ?_
  cases F
  exacts [hq.trans_le (by decide), hp.trans_le (by decide : _ ≤ 2 ^ 10)]

/-! ## Pieces -/

/-- The sum of the pieces of the sets without `j`. -/
def pieces {α : Type} [AddCommMonoid α] (j : D.base.H) (t : D.setting.Sets → D.setting.Stream) (a : D.setting.Stream → α) : α :=
  ∑ U : D.setting.Sets, if j ∈ U.1 then 0 else a (t U)
theorem held_eq {α : Type} [AddCommMonoid α] (j) (t : D.setting.Sets → D.setting.Stream) (a : D.setting.Stream → α) :
    ∑ U, ((Program.held (G := D.setting) j t U).map a).getD 0 = pieces j t a :=
  sum_congr rfl fun U _ => by by_cases hU : j ∈ U.1 <;> simp [Program.held, hU]
/-- For a member of `C⁺`, these pieces lie in known streams. -/
theorem part_known {α : Type} [AddCommMonoid α] {j} (hj : j ∈ D.base.plus.1) (t : D.setting.Sets → D.setting.Stream)
    (a : D.setting.Stream → α) : part (known t) (some j) a = pieces j t a := by
  unfold part pieces
  rw [sum_filter]
  refine sum_congr rfl fun U _ => ?_
  by_cases hU : j ∈ U.1
  · simp [hU]
  · have : U ≠ D.base.plus := fun e => hU (e ▸ hj)
    simp [hU, known, this]

/-- The number of a column, from the pieces of its masks and the replies. -/
def entered (x : Col D.n D.ι) (t : D.setting.Sets → D.setting.Stream) (e : D.setting.Replies) : ℕ :=
  bits (width x.1) fun i : Fin 23 => e (.enter (x, i)) + pieces (y.dealer x.2.2) t (·.2 (.enter (x, i)))

variable (h : D.setting.Hand) (e : D.setting.Replies)

theorem up_ne (a : Bit) : D.base.bits.up a ≠ 0 ↔ a ≠ 0 :=
  Iff.not ⟨fun h => (D.base.bits.pr_up a).symm.trans ((congrArg _ h).trans (map_zero _)), fun h => h ▸ map_zero _⟩
theorem up_pieces (j) (a : D.setting.Stream → Bit) : D.base.bits.up (pieces j h.t a) =
    ∑ U : D.setting.Sets, if j ∈ U.1 then 0 else D.base.bits.up (a (h.t U)) := by
  refine (map_sum (ZMod.castHom (dvd_refl 2) D.base.E) _ _).trans (sum_congr rfl fun U _ => ?_)
  split_ifs
  exacts [map_zero _, rfl]

theorem before_of_lt {p r} (hp : (flat y).round p < r) : (flat y).before r e p = e p := if_pos hp

theorem num_column (hT : D.times.Ok) {x : Col D.n D.ι} (hx : D.Used x) :
    (flat y).num h e (y.dealer x.2.2) x = entered y x h.t e := by
  refine number_eq (width_le _) _ _ fun i hi => ?_
  rw [decide_eq_true_iff, bit_column y _ x hi, dif_pos i.2, ← up_ne (D := D)]
  refine iff_of_eq (congrArg (· ≠ 0) ?_)
  refine (wire_held (flat y) none h _ (.enter (x, i)) _ _ _).trans ?_
  rw [wire_mask_some_none,
    before_of_lt y e (r := (flat y).tied + 1) ((round_column y hx hi).trans_lt (Nat.lt_succ_of_le (hT.1 _).2.1))]
  exact (congrArg (· + D.base.bits.up (e (.enter (x, i)))) (up_pieces h _ (·.2 (.enter (x, i)))).symm).trans
    ((add_comm _ _).trans (map_add (ZMod.castHom (dvd_refl 2) D.base.E) _ _).symm)

/-- The public part of the tie of a column stands once the column is entered. -/
theorem shift_before (hT : D.times.Ok) (x : Col D.n D.ι) {r} (hr : D.times.enter x.1 ≤ r) :
    shift (D.decode ((flat y).before r e)).diff x = shift (D.decode e).diff x := by
  obtain ⟨F, a, d⟩ := x
  cases F
  · exact congrArg (shift · _) (funext fun j => congrArg D.toQ.symm (before_of_lt y e (p := .diff j) (hT.2.2.1.trans_le hr)))
  · rfl

theorem wire_side (hT : D.times.Ok) {x : Col D.n D.ι} (hx : D.Used x) :
    (flat y).wire ((flat y).side ⟨_, x, rfl⟩) none h ((flat y).before (D.times.tied + 1) e) =
      sign x.1 * pieces (y.dealer x.2.2) h.t (·.1.1 x) + shift (D.decode e).diff x := by
  rw [side_column y hx, wire_add_none, wire_public, wire_map, column, wire_known_none, pieces,
    ← shift_before y e hT x (Nat.le_succ_of_le (hT.1 _).2.1)]
  simp [SeedEngine.Kind.Map.times, mul_sum]

/-- An honest dealer's number meets its tie on any public values. -/
theorem entered_honest (hT : D.times.Ok) {x : Col D.n D.ι} (hx : D.Used x) (z)
    (hs : (flat y).Stands h z e (y.dealer x.2.2)) : (entered y x h.t e : D.base.Res (D.mod x.1)) =
      sign x.1 * pieces (y.dealer x.2.2) h.t (·.1.1 x) + shift (D.decode e).diff x := by
  set V := sign x.1 * pieces (y.dealer x.2.2) h.t (·.1.1 x) + shift (D.decode e).diff x with hV
  have : entered y x h.t e = num (width x.1) (bit V.val) := by
    refine ExactSeeds.Proof.num_congr fun i hi => ?_
    have hi' : i < 23 := hi.trans_le (width_le _)
    have hr := role_enter y (x := (x, ⟨i, hi'⟩)) (by simp [since_column hx (i := ⟨i, hi'⟩) hi])
    rw [dif_pos hi']
    beta_reduce
    rw [hs _ _ hr]
    simp only [Program.truth, hr]
    rw [pr_masked_input (flat y) h hr, decode_pub, round_column y hx (i := ⟨i, hi'⟩) hi, shift_before y e hT x le_rfl, hV,
      ← held_eq _ h.t (·.1.1 x)]
    exact sub_add_cancel _ _
  rw [this, ExactSeeds.Proof.num_bit, Nat.mod_eq_of_lt (val_lt _ _), ZMod.natCast_zmod_val]

/-! ## Gaps -/

/-- The gap of a tie reads the number of its column alone. -/
theorem gap_eq (x : Col D.n D.ι) : (flat y).gap h e ⟨_, x, rfl⟩ =
    (if D.Used x then ((flat y).num h e (y.dealer x.2.2) x : D.base.Res (D.mod x.1)) else 0) -
      (flat y).wire ((flat y).side ⟨_, x, rfl⟩) none h ((flat y).before (D.times.tied + 1) e) := by
  have own (j) (l : Col D.n D.ι) : D.Used l ∧ y.dealer l.2.2 = j ↔ (if D.Used l then some (y.dealer l.2.2) else none) = some j := by
    simp
  have e₁ (j l e) : (flat y).factor j l ⟨_, x, rfl⟩ e = if x = l then 1 else 0 := rfl
  refine congrArg (· - _) ((sum_owned (fun x => if D.Used x then some (y.dealer x.2.2) else none)
    (fun j => (mem_dealers y).trans (exists_congr (own j))) (fun j l => (mem_numbers y).trans (own j l)) _).trans
    ((sum_eq_single x (fun l _ hl => ?_) fun a => (a (mem_univ _)).elim).trans ?_))
  · by_cases hu : D.Used l
    · rw [if_pos hu, Option.elim_some, e₁, if_neg hl.symm, zero_mul]
    · rw [if_neg hu, Option.elim_none]
  · by_cases hu : D.Used x
    · rw [if_pos hu, if_pos hu, Option.elim_some, e₁, if_pos rfl, one_mul]
    · rw [if_neg hu, if_neg hu, Option.elim_none]

theorem gap_column (hT : D.times.Ok) {x : Col D.n D.ι} (hx : D.Used x) : (flat y).gap h e ⟨_, x, rfl⟩ =
    (entered y x h.t e : D.base.Res (D.mod x.1)) -
      (sign x.1 * pieces (y.dealer x.2.2) h.t (·.1.1 x) + shift (D.decode e).diff x) := by
  rw [gap_eq, wire_side y h e hT hx, if_pos hx, num_column y h e hT hx]
theorem gap_column' {x : Col D.n D.ι} (hx : ¬ D.Used x) : (flat y).gap h e ⟨_, x, rfl⟩ = 0 := by
  rw [gap_eq, side_column' y hx, wire_public, if_neg hx]
  exact sub_self _

/-- **Gaps follow from known streams and replies.** -/
theorem gaps (hD : D.Ok) {X} (hX : (program y).Shape X) : (flat y).Gaps y.matching := by
  intro _ h z _ e _ hs _
  funext ι
  obtain ⟨_, x, rfl⟩ := ι
  change _ = if D.Used x ∧ y.dealer x.2.2 ∈ D.base.plus.1 then slip y (known h.t) e (D.decode e).diff x else 0
  by_cases hx : D.Used x
  · rw [gap_column y h e hD.times hx]
    by_cases hj : y.dealer x.2.2 ∈ D.base.plus.1
    · simp only [if_pos (And.intro hx hj), slip, part_known hj, entered]
    · rw [entered_honest y h e hD.times hx z (hs _ (hX.preparers.1 (hX.dealers _ ((mem_dealers y).2 ⟨x, hx, rfl⟩)).1)
        fun hc => hj (hD.setting.within hc)).2, sub_self]
      exact (if_neg fun h => hj h.2).symm
  · exact (gap_column' y h e hx).trans (if_neg fun h => hx h.1).symm

/-! ## The program under its layout -/

theorem no_loose (p) : ¬ (flat y).Loose p := fun ⟨_, _, _, h⟩ => by
  change role y p = _ at h
  cases p <;> simp only [role] at h <;> (try split_ifs at h) <;> cases h
theorem relaid : Relaid (flat y) (program y) := SlotBatch.Proof.relays _ _ _ (no_loose y)
theorem plain_laid (hT : D.times.Ok) : (program y).Plain (layout y) :=
  SlotBatch.Proof.plain_laid _ (plain y hT) (no_loose y) fun _ => inferInstanceAs (IsEmpty Empty)
theorem matching_eq : y.matching = (program y).natural (layout y) y.matching.gap := by
  unfold Order.matching layout
  rw [(relaid y).masked]
  rfl
end Key.Rules

open Key.Rules in
/-- The program of key generation meets all rules under the written matching. -/
theorem Proof.keyMatched : Key.Design.Matched := fun D hD X y hX hs => by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := SeedEngine.Proof.Plain.plainRules _ X _ _ y.matching.gap hX (plain_laid y hD.times)
  rw [← matching_eq] at h₁ h₂ h₃ h₄ h₅
  exact ⟨hX, hs, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅, ((relaid y).gaps _).mpr (gaps y hD hX)⟩
end ExactSeeds.SlotBatch.Prep
