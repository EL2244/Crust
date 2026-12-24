import Refine.Pingo.Proof.Store.Base
import Refine.Pingo.Proof.Bodies
/-! # Signer sets, places and subsets -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read Took AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Coin (Row)
open Finset
namespace Sto
theorem and_split (x y : ℕ) : x &&& y = 2 * (x / 2 &&& y / 2) + if x % 2 = 1 ∧ y % 2 = 1 then 1 else 0 := by
  have := Nat.div_add_mod (x &&& y) 2
  have h := @Nat.and_mod_two_eq_one x y
  rw [Nat.and_div_two] at this
  split <;> omega
/-- The next smaller subset. -/
theorem walk (s : ℕ) : ∀ I w, s &&& I = s → w &&& I = w → w < s → w ≤ (s - 1) &&& I := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro I w h1 h2 h3
    have a1 := and_split s I; have a2 := and_split w I; have a3 := and_split (s - 1) I
    have b1 : s / 2 &&& I / 2 = s / 2 := by rw [← Nat.and_div_two, h1]
    have b2 : w / 2 &&& I / 2 = w / 2 := by rw [← Nat.and_div_two, h2]
    by_cases odd : s % 2 = 1
    · rw [show (s - 1) / 2 = s / 2 by omega, b1] at a3; omega
    · have := ih (s / 2) (by omega) (I / 2) (w / 2) b1 b2 (by omega)
      rw [show (s - 1) / 2 = s / 2 - 1 by omega] at a3
      rw [h2, b2] at a2
      split_ifs at a2 a3 <;> omega
theorem word_bits {n w : ℕ} (h : w < 2 ^ n) : word ({p | w.testBit p.val} : Finset (Fin n)) = w := Nat.eq_of_testBit_eq fun b => by
  rw [Bool.eq_iff_iff, Sd.testBit_word']
  refine ⟨fun ⟨u, hu, e⟩ => e ▸ by simpa using hu, fun t => ⟨⟨b, ?_⟩, by simpa using t, rfl⟩⟩
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at t
  cases t
theorem within_iff {n : ℕ} (U V : Finset (Fin n)) : word U &&& word V = word U ↔ U ⊆ V := by
  rw [word_and]; exact ⟨fun e => inter_eq_left.1 (Sd.word_inj e), fun e => by rw [inter_eq_left.2 e]⟩
theorem holds_iff {n : ℕ} (H : ℕ) (U : Finset (Fin n)) : H &&& word U = word U ↔ ∀ p ∈ U, H.testBit p.val := by
  refine ⟨fun e p hp => ?_, fun h => Nat.eq_of_testBit_eq fun b => ?_⟩
  · have := (Sd.testBit_word U p).2 hp
    rw [← e, Nat.testBit_and, Bool.and_eq_true] at this; exact this.1
  · rw [Nat.testBit_and]
    cases t : (word U).testBit b
    · simp
    · obtain ⟨u, hu, rfl⟩ := (Sd.testBit_word' U b).1 t; simp [h u hu]
theorem count32 (x : U32) : core.num.U32.count_ones x ⦃ r => r.val = Sd.ones x.val ⦄ := by
  have : Sd.ones x.val ≤ 32 := (List.length_filter_le ..).trans (by simp)
  simp only [core.num.U32.count_ones, spec_ok]
  exact Nat.mod_eq_of_lt (by unfold Sd.ones at this; omega)

variable {Γ : Family} {g : key.Group} (h : OnRow g.d Γ.row) (set : Slice Usize)
def Lists (Γ : Family) (set : Slice Usize) : Prop := ∃ S : Place Γ ↪o Party Γ, nats set.val = List.ofFn (S · |>.val)
theorem at_set {S : Place Γ ↪ Party Γ} (hs : nats set.val = List.ofFn (S · |>.val)) : set.val.length = Γ.row.T ∧ ∀ p : Place Γ, (set.val[p.val]!).val = S p := by
  have l : set.val.length = Γ.row.T := by simpa using congrArg List.length hs
  refine ⟨l, fun p => ?_⟩
  have hp : p.val < set.val.length := by rw [l]; exact p.2
  have := congrArg (·[p.val]?) hs
  simp only [nats, List.getElem?_map, List.getElem?_ofFn, dif_pos p.2, List.getElem?_eq_getElem hp, Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos set.val p.val hp, this]
theorem mem_actives (j p : Place Γ) (n : ℕ) : p ∈ Γ.actives n ↔ ∃ a, Γ.seat j n a = p := mem_filter.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
include h
theorem admits_spec : key.Group.admits g set ⦃ b => (b = true ↔ Lists Γ set) ⦄ := by
  unfold key.Group.admits key.Group.admits_loop
  let v (i : ℕ) := (set.val[i]!).val
  refine index_loop _ (fun k (b : Bool) => b = true ↔ set.val.length = Γ.row.T ∧ ∀ i < k, v i < Γ.row.N ∧ (i = 0 ∨ v (i - 1) < v i)) _ _ _ _ (by simp)
    (by simp [← h.1.T, UScalar.eq_equiv]) ?_ ?_
  · intro i it it' b hi e hb
    have hi' : i.val < set.val.length := hi
    simp only [key.Group.admits_loop.body, e, bind_tc_ok]
    step with sget set i hi' as ⟨x, ex⟩
    have fin (c : Bool) (hc : c = true ↔ v i.val < Γ.row.N ∧ (i.val = 0 ∨ v (i.val - 1) < v i.val)) : (b && c) = true ↔
        set.val.length = Γ.row.T ∧ ∀ u < i.val + 1, v u < Γ.row.N ∧ (u = 0 ∨ v (u - 1) < v u) := by
      rw [Bool.and_eq_true, hb, hc, Nat.forall_lt_succ_right, and_assoc]
    have n := h.1.N
    split
    · split
      · simp only [bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, fin true (by simp only [v, ← ex]; scalar_tac)⟩
      · step as ⟨u, eu, _⟩
        step with sget set u (by omega) as ⟨y, ey⟩
        step with sget set i hi' as ⟨x', ex'⟩
        exact ⟨_, rfl, fin _ (by simp only [v, ← ex, ← eu, ← ey, decide_eq_true_eq, ex'.trans ex.symm]; scalar_tac)⟩
    · simp only [bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, fin false (by simp only [v, ← ex]; scalar_tac)⟩
  · intro it it' b e hb
    simp only [key.Group.admits_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hb.trans ⟨fun ⟨l, a⟩ => ?_, fun ⟨S, hs⟩ => ?_⟩⟩
    · have a (i : ℕ) (hi : i < Γ.row.T) := a i (by simpa [l] using hi)
      have mono (i j : ℕ) (hij : i < j) (hj : j < Γ.row.T) : v i < v j := by
        induction j with
        | zero => omega
        | succ j ih =>
          have := (a (j + 1) hj).2
          simp only [Nat.add_sub_cancel] at this
          by_cases e : i = j
          · subst e; omega
          · have := ih (by omega) (by omega); omega
      refine ⟨OrderEmbedding.ofStrictMono (fun p => ⟨v p, (a p p.2).1⟩) fun p q hpq => mono p q hpq q.2, List.ext_getElem (by simp [l]) fun i h1 h2 => ?_⟩
      have : i < set.val.length := by simpa using h1
      simp [nats, v, this]
    · obtain ⟨l, a⟩ := at_set set (S := S.toEmbedding) hs
      refine ⟨l, fun i hi => ?_⟩
      have hi : i < Γ.row.T := by simpa [l] using hi
      refine ⟨(a ⟨i, hi⟩).trans_lt (S _).2, or_iff_not_imp_left.2 fun n => ?_⟩
      exact ((a ⟨i - 1, by omega⟩).trans_lt (S.strictMono (show (⟨i - 1, by omega⟩ : Place Γ) < ⟨i, hi⟩ from Nat.sub_one_lt n))).trans_eq (a ⟨i, hi⟩).symm
omit h in
theorem place_spec (s : key.Store) (h : OnRow s.group.val.d Γ.row) : key.Store.place s set ⦃ r => match r with
    | .Ok p => Lists Γ set ∧ p.val < set.val.length ∧ set.val[p.val]! = s.party
    | .Err e => e = .Refused ∧ ¬ (Lists Γ set ∧ ∃ p < set.val.length, set.val[p]! = s.party) ⦄ := by
  unfold key.Store.place key.Store.place_loop
  refine span_scan stepsSize _ (fun k => Lists Γ set → ∀ p < k, set.val[p]! ≠ s.party) _ _ _ (by simp) ?_ ?_
  · intro p it it' _ hp e hk
    simp only [key.Store.place_loop.body, e, bind_tc_ok, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref]
    step with sget set p hp as ⟨x, ex⟩
    split
    · step with admits_spec h set as ⟨b, hb⟩
      split
      · exact (spec_ok _).2 (.inr ⟨_, rfl, hb.1 ‹_›, hp, ex ▸ ‹x = _›⟩)
      · exact (spec_ok _).2 (.inl ⟨rfl, fun l => absurd (hb.2 l) ‹_›⟩)
    · exact (spec_ok _).2 (.inl ⟨rfl, fun l => Nat.forall_lt_succ_right.2 ⟨hk l, ex ▸ ‹¬ x = _›⟩⟩)
  · intro it it' e hk
    simp only [key.Store.place_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, fun ⟨l, p, hp, q⟩ => hk l p (by simpa using hp) q⟩

theorem team_card (S : Place Γ ↪ Party Γ) (j : Place Γ) (n : ℕ) : #((Γ.actives n).map S) = Γ.row.active := by
  have : Γ.actives n = univ.image (Γ.seat j n) := by ext p; simp [mem_actives j]
  rw [card_map, this, card_image_of_injective _ fun a a' e => ?_, card_fin]
  have := h.bounds.sizes.active; have := a.2; have := a'.2
  have e : (n % Γ.turns + a.val) % Γ.row.T = (n % Γ.turns + a'.val) % Γ.row.T := congrArg Fin.val e
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) (by omega) (by omega))
theorem active_spec {S : Place Γ ↪ Party Γ} (hs : nats set.val = List.ofFn (S · |>.val)) (j : Place Γ) (n : Usize) (hn : n.val < Γ.turns) :
    key.Group.active g set n ⦃ w => w.val = word ((Γ.actives n.val).map S) ⦄ := by
  obtain ⟨l, a⟩ := at_set set hs
  unfold key.Group.active key.Group.active_loop
  step with actives_spec h j n hn as ⟨v, hv⟩
  have lv : v.val.length = Γ.row.active := by simpa using congrArg List.length hv
  refine index_loop _ (fun k (w : U64) => ∀ b, w.val.testBit b = true ↔ ∃ a : Slot Γ, a.val < k ∧ (S (Γ.seat j n.val a)).val = b) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' w hi e hw
    have hi' : i.val < Γ.row.active := lv ▸ hi
    simp only [key.Group.active_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.index_slice_index]
    step as ⟨p, ep⟩
    have vp : p.val = (Γ.seat j n.val ⟨i.val, hi'⟩).val := by
      have := congrArg (·[i.val]?) hv
      rw [ep]; simp only [nats, List.getElem?_map, List.getElem?_ofFn, dif_pos hi', List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at this; exact this
    step with sget set p (by rw [l, vp]; exact Fin.is_lt _) as ⟨x, ex⟩
    have vx : x.val = S (Γ.seat j n.val ⟨i.val, hi'⟩) := by rw [ex, vp]; exact a _
    have := h.bounds.T
    step with one_shl x (by rw [vx]; have := (S (Γ.seat j n.val ⟨i.val, hi'⟩)).2; omega) as ⟨y, ey⟩
    refine ⟨_, rfl, fun b => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hw, ey, Nat.testBit_two_pow, decide_eq_true_eq, vx]
    exact ⟨fun q => q.elim (fun ⟨a, a1, a2⟩ => ⟨a, by omega, a2⟩) fun q => ⟨_, Nat.lt_succ_self _, q⟩, fun ⟨a, a1, a2⟩ =>
      (Nat.lt_succ_iff_lt_or_eq.1 a1).imp (⟨a, ·, a2⟩) fun q => by rw [← a2]; congr 3; exact Fin.ext q.symm⟩
  · intro it it' w e hw
    simp only [key.Group.active_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Nat.eq_of_testBit_eq fun b => ?_⟩
    rw [Bool.eq_iff_iff, hw, Sd.testBit_word']
    simp only [mem_map, mem_actives j]
    exact ⟨fun ⟨a, _, q⟩ => ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, q⟩, fun ⟨_, ⟨p, ⟨a, q1⟩, q2⟩, q3⟩ => ⟨a, by simp [lv], by rw [← q3, ← q2, ← q1]⟩⟩
omit h in
theorem team_bit (S : Place Γ ↪ Party Γ) (j : Place Γ) (n : ℕ) : (word ((Γ.actives n).map S)).testBit (S j).val = true ↔ Γ.Active n j := by
  rw [Sd.testBit_word, mem_map', mem_actives j]; rfl

end Sto

end Refine.Pingo
