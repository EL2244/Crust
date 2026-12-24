import RoomLocal.Statement.Signer
import AllLive.Proof.Facts.Input
import Common.Tools.Encoding
import Common.Tools.Ratio
/-! # The eight inputs are distinct, and a given string is rarely one of them -/
noncomputable section
namespace RoomLocal.Proof
open Classical Common
open Finset hiding image
open scoped ENNReal
open Pingo.Room (High pack)
open AllLive.Proof (chance_boxes)

theorem pack_inj : Function.Injective pack := fun w w' h => by
  have := bitPack_inj (b := 6) (by norm_num) (fun i => ZMod.val_lt (w i)) (fun i => ZMod.val_lt (w' i)) h
  exact funext fun i => ZMod.val_injective _ (congrFun this i)
/-- A set bit moves the cell by one step. -/
theorem hint_one (v : Fq) : Pingo.Room.useHint 1 v = Pingo.Room.useHint 0 v + 1 ∨ Pingo.Room.useHint 1 v = Pingo.Room.useHint 0 v - 1 := by
  unfold Pingo.Room.useHint
  by_cases h : 0 < (Pingo.Room.decompose v).2 <;> simp [h, sub_eq_add_neg]
theorem hint_ne (v : Fq) : Pingo.Room.useHint 1 v ≠ Pingo.Room.useHint 0 v := fun e => by
  rcases hint_one v with h | h <;> rw [e] at h
  · exact absurd (left_eq_add.1 h) (by decide)
  · exact absurd (left_eq_add.1 (h.trans (sub_eq_add_neg ..))) (by decide)
theorem input_inj (mu : Bytes) (v : Vec 6 Fq) : Function.Injective (input mu v) := fun i i' h => by
  have e := pack_inj (List.append_cancel_left h)
  have bit (b : Fin 3) : i.val.testBit b = i'.val.testBit b := by
    have := congrFun e (b.castLE (by norm_num))
    simp only [Fin.val_castLE, b.2, true_and] at this
    cases h1 : i.val.testBit b <;> cases h2 : i'.val.testBit b <;> simp only [h1, h2, if_true, if_false, Bool.false_eq_true] at this
    exacts [rfl, absurd this.symm (hint_ne _), absurd this (hint_ne _), rfl]
  exact (by decide : ∀ i i' : Fin 8, (∀ b : Fin 3, i.val.testBit b = i'.val.testBit b) → i = i') i i' bit

/-- Cell before its reduction. -/
def line (m n x : ℕ) : ℕ := (2 * n * m * x + (n - 1) * q) / (2 * n * q)
theorem line_close {n : ℕ} (hn : 1 ≤ n) (m x x' : ℕ) : m * x + q * line m n x' < m * x' + q * (line m n x + 1) := by
  have p : 0 < 2 * n * q := by positivity
  have a := Nat.div_mul_le_self (2 * n * m * x' + (n - 1) * q) (2 * n * q)
  have b := Nat.lt_div_mul_add (a := 2 * n * m * x + (n - 1) * q) p
  refine Nat.lt_of_mul_lt_mul_left (a := 2 * n) ?_
  unfold line; nlinarith
theorem line_le {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {x : ℕ} (hx : x < q) : line m n x ≤ m := by
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have : 0 < q := by norm_num
  rw [Nat.add_sub_cancel]; nlinarith [Nat.mul_le_mul_left (2 * (k + 1) * m) hx.le]
variable {bits : ℕ}
/-- The cell of the format in which an opened value lies. -/
theorem opened_cell (hb : bits = 7 ∨ bits = 8 ∨ bits = 9) (x : ZMod (2 ^ bits)) :
    (Pingo.Room.useHint 0 (opened bits x)).val = (x.val + 2 ^ (bits - 7)) / 2 ^ (bits - 6) % 64 := by
  have key : ∀ b ∈ [7, 8, 9], ∀ x < 2 ^ b,
      (Pingo.Room.useHint 0 (((2 * x + 1) * q / (2 * 2 ^ b) : ℕ) : Fq)).val = (x + 2 ^ (b - 7)) / 2 ^ (b - 6) % 64 := by decide +kernel
  exact key bits (by simpa using hb) _ (ZMod.val_lt x)
theorem count_cell (hb : bits = 7 ∨ bits = 8 ∨ bits = 9) {n : ℕ} (hn : 1 ≤ n) (o : ZMod (2 ^ bits)) (y : ZMod 64) :
    #{x : Fq | Pingo.Room.useHint 0 (opened bits (cell bits n x + o)) = y} ≤ 130952 := by
  refine (card_le_card_of_injOn (t := range (2 ^ (bits - 6)) ×ˢ range (q / 2 ^ bits + 1))
    (fun x => (((cell bits n x + o).val + 2 ^ (bits - 7)) % 2 ^ (bits - 6),
      (x.val + if line (2 ^ bits) n x.val = 2 ^ bits then 0 else q) % (q / 2 ^ bits + 1))) (fun x _ => ?_) fun x hx x' hx' e => ?_).trans ?_
  · rw [mem_coe, mem_product, mem_range, mem_range]; exact ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity)⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have h := ((mem_filter.1 hx).2.trans (mem_filter.1 hx').2.symm)
    have h' := congrArg ZMod.val h
    rw [opened_cell hb, opened_cell hb] at h'
    have l := ZMod.val_lt (cell bits n x + o); have l' := ZMod.val_lt (cell bits n x' + o)
    have c0 : (cell bits n x + o).val = (cell bits n x' + o).val := by
      generalize (cell bits n x + o).val = u at *; generalize (cell bits n x' + o).val = u' at *
      clear e e2 h hx hx'
      rcases hb with rfl | rfl | rfl <;> norm_num at e1 h' l l' <;> omega
    have c : cell bits n x = cell bits n x' := add_right_cancel (ZMod.val_injective _ c0)
    have c' : line (2 ^ bits) n x.val % 2 ^ bits = line (2 ^ bits) n x'.val % 2 ^ bits := (ZMod.natCast_eq_natCast_iff' ..).1 c
    have a := line_close hn (2 ^ bits) x.val x'.val; have a' := line_close hn (2 ^ bits) x'.val x.val
    have v : x.val < q := ZMod.val_lt x
    have v' : x'.val < q := ZMod.val_lt x'
    have b := line_le hn (2 ^ bits) v; have b' := line_le hn (2 ^ bits) v'
    refine ZMod.val_injective _ ?_
    generalize line (2 ^ bits) n x.val = k at *; generalize line (2 ^ bits) n x'.val = k' at *
    generalize x.val = u at *; generalize x'.val = u' at *
    clear e e1 h h' l l' c0 c hx hx'
    rcases hb with rfl | rfl | rfl <;> norm_num [q] at * <;> split_ifs at e2 <;> omega
  · rw [card_product, card_range, card_range]; rcases hb with rfl | rfl | rfl <;> norm_num [q]

set_option exponentiation.threshold 10000 in
theorem uniform_mass (hb : bits = 7 ∨ bits = 8 ∨ bits = 9) {n : ℕ} (hn : 1 ≤ n) (off : Pad bits) (mu s : Bytes) :
    (unif (Vec 6 Fq)).toOuterMeasure {w | ∃ i, s = input mu (fun j => opened bits (cell bits n (w j) + off j)) i} ≤ (2 ^ 9200)⁻¹ := by
  by_cases h : ∃ y, s = mu ++ pack y
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {w | _}) fun w hw => h (hw.elim fun _ hi => ⟨_, hi⟩)]; simp
  obtain ⟨y, rfl⟩ := h
  have := chance_boxes (ι := Fin (6 * 256)) (α := Fq) (κ := Fin 3 → Fin 3)
    (fun w => ∃ i, mu ++ pack y = input mu (fun j => opened bits (cell bits n (w j) + off j)) i)
    (fun a p => {x | Pingo.Room.useHint 0 (opened bits (cell bits n x + off p)) = y p + if h : p.val < 3 then ((a ⟨p, h⟩).val : ZMod 64) - 1 else 0})
    130952 (2 ^ 9200) (Nat.two_pow_pos _) (fun _ _ => count_cell hb hn _ _) (fun w ⟨i, hi⟩ => by
      have e := pack_inj (List.append_cancel_left hi)
      have (p : Fin 3) : ∃ a : Fin 3, Pingo.Room.useHint 0 (opened bits (cell bits n (w (p.castLE (by norm_num))) + off (p.castLE (by norm_num)))) =
          y (p.castLE (by norm_num)) + ((a.val : ZMod 64) - 1) := by
        rw [e]; dsimp only
        split_ifs
        · rcases hint_one (opened bits (cell bits n (w (p.castLE (by norm_num))) + off (p.castLE (by norm_num)))) with c | c <;> rw [c]
          exacts [⟨0, by simp⟩, ⟨2, by rw [show (((2 : Fin 3).val : ℕ) : ZMod 64) = 2 from rfl]; ring⟩]
        · exact ⟨1, by simp⟩
      choose a ha using this
      refine ⟨a, fun p => mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      split_ifs with c
      · exact ha ⟨p, c⟩
      · rw [e]; simp [c]) (by
      have h1 : Fintype.card (Fin 3 → Fin 3) = 27 := by simp
      have h2 : Fintype.card Fq = 8380417 := ZMod.card _
      rw [h1, h2, Fintype.card_fin]
      decide +kernel)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

theorem inputs : Inputs := ⟨input_inj, fun bits hb n hn e p off mu s h =>
  (h.event_le _).trans (mul_le_mul_right (uniform_mass (by simpa using hb) hn off mu s) e)⟩
end RoomLocal.Proof
