import Refine.PingoHelped.Proof.Low
import Refine.PingoHelped.Proof.Low.ShapeConsts
import Refine.PingoHelped.Statement.Engine
import Refine.PingoHelped.Statement.Nonce
import Refine.Pingo.Witness.Check
import Refine.Pingo.Witness.World
/-! # The premises on parts and rests can be met -/
noncomputable section
namespace Refine.PingoHelped.Witness
open _root_.Pingo Aeneas Aeneas.Std Aeneas.Std.WP Rust pingo _root_.Pingo.Squares
open Refine.Pingo (Words64 Counts laws word)
open Refine.Pingo.Witness.Check

set_option maxHeartbeats 800000 in
/-- The rest zero passes the key check on each row and at each scale. -/
theorem restPasses (r : Coin.Row) (m : r ∈ rows) (D : ℤ) (hD : Scale D) : checked r D 0 = .ok (lone 5910) := by
  have goal_zero (D : ℤ) : goal r 0 D = fun _ => 25380159564675 := funext fun k => by
    have l : load r 0 D = 0 := funext fun t => by simp [load, energy, Relation.spin]
    have c : ∀ r ∈ rows, 512 * Pingo.Sh.coverOf r / 2 ^ 56 = 0 := by decide +kernel
    have a : atRoots 0 k = 0 := by simp [atRoots]
    rw [goal, l, a, Sh.cover_eq m, Pingo.Sh.least_eq, show max ((0 : ℤ) / 2 ^ 120 + 512) 0 = 512 by norm_num, c r m]
    decide +kernel
  have draft_zero (D : ℤ) : draft r 0 D = lone 5909 := by
    have : ∀ t : Fin 128, (∑ k : Fin 128, 25380159564675 * table ((2 * k + 1) * t) + 2 ^ 158) / 2 ^ 159 = lone 5909 t := by decide +kernel
    funext t
    rw [draft, goal_zero, fromRoots, cosine_table]; exact this t
  have shaped_zero (D : ℤ) : shaped r 0 D = lone 5910 := funext fun t => by
    have a (k : Fin 128) : atRoots (lone 5909) k = 5909 * 2 ^ 120 := by
      have z : table 0 = 2 ^ 120 := by decide +kernel
      rw [atRoots, cosine_table, Finset.sum_eq_single 0 (fun b _ h => by simp [lone, h]) (by simp)]
      simp only [lone, if_pos, Fin.val_zero, mul_zero, z]; norm_num
    simp only [shaped, goal_zero, draft_zero, a, Finset.sup'_const, lone]
    split_ifs <;> norm_num
  have g : Ranged D 0 := fun j t => by
    have : 0 ≤ D := by have := hD.1; omega
    simp only [Pi.zero_apply, abs_zero]; positivity
  have s : ∀ r ∈ rows, Spread r (lone 5910) := by unfold Spread; decide +kernel
  have b : ¬ ∃ t, 2 ^ 18 < |lone 5910 t| := by decide +kernel
  rw [checked, shaped_zero, if_neg (by simp only [g, b]; simp), if_pos (s r m)]

/-- The triangle with eleven holders. -/
def r11 : Coin.Row := rows[12]'(by decide)
def fam : Family := ⟨r11, counting _ (by norm_num [prime, r11, rows]), Pingo.Witness.family.tw, Pingo.Witness.family.draws, Unit,
  pure (0, (), fun _ _ => ⟨0, 0, 0⟩), Pingo.Witness.family.rules⟩
/-- Parts for one turn, with places in falling order. -/
theorem partsMet (hw : Words64) : ∃ (p : engine.Parts) (K : Pingo.Signer fam), IsParts p K 1 ∧ fam.turns = 11 ∧ K.party ⟨0, by decide⟩ = 10 := by
  have big := @usize_big
  have m : r11 ∈ rows := List.getElem_mem _
  let x : params.Row := ⟨11#usize, 11#usize, 5#usize, 6#usize, 117500#i64, 21000#i64, 826#i64, 192#i64, 15#usize⟩
  obtain ⟨d, -, -, hd⟩ := spec_imp_exists ((derives r11 m).2 x (by simp [Nine, x, r11, rows]))
  let S : Fin 11 ↪ Fin 11 := Fin.revPerm.toEmbedding
  let set : Slice Usize := .from [10#usize, 9#usize, 8#usize, 7#usize, 6#usize, 5#usize, 4#usize, 3#usize, 2#usize, 1#usize, 0#usize] (by simp; omega)
  let v : alloc.vec.Vec (Std.Array U8 32#usize) := Pingo.Witness.same 252 (Pingo.Witness.zeros _)
  have hs : nats set.val = List.ofFn (S · |>.val) := by simp [set, nats, List.ofFn_succ, S]
  have hv : v.length = (r11.T - 1).choose r11.f := by
    rw [alloc.vec.Vec.length, Pingo.Witness.same_val _ (by norm_num), List.length_replicate]; decide
  obtain ⟨o, e, h1⟩ := spec_imp_exists (makes hw r11 m 11 S set 5#usize 0#usize v (by norm_num) hs rfl (by decide) hv)
  have hc : Counts fam.places := fun _ => rfl
  obtain ⟨o', e', -, h2⟩ := spec_imp_exists ((Pingo.makes (laws hw) hw 11 fam.places hc).1 11 5 S set 5#usize 0#usize v (by norm_num) hs rfl)
  obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 h1
  have : o' = some s := by rw [e] at e'; simpa using e'.symm
  obtain ⟨-, me, -, j, σ, h⟩ := h2 s this
  let K : Pingo.Signer fam := ⟨S, j, [], [], σ, fun _ => bytes (Pingo.Witness.zeros 32#usize).val, fun _ => none, 1, 1⟩
  refine ⟨⟨{ d with row := { d.row with t := d.row.active } }, set, 0#usize, s, (Pingo.Witness.same 11 (Pingo.Witness.zeros _)).deref⟩, K,
    ⟨⟨d, hd, .inr ⟨rfl, rfl⟩⟩, hs, ?_, h, ?_⟩, by decide, rfl⟩
  · have := h.2.2.1; rw [me] at this; exact this
  · show (Pingo.Witness.same 11 _).val.map _ = _
    rw [Pingo.Witness.same_val _ (by norm_num), List.map_replicate]; exact (List.ofFn_const 11 _).symm

end Refine.PingoHelped.Witness
