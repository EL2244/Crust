import Refine.Pingo.Proof.Engine.Draw.Kept
import Refine.PingoHelped.Proof.Low.EngineDrawPlanes
import Refine.PingoHelped.Statement.Engine
/-! # The marks of slots, and the marked words -/
noncomputable section
namespace Refine.PingoHelped.Eng
open Refine.Pingo Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Dr
open Refine.Pingo.Eng.Dr
variable {Γ : Family} {d : params.Derived}
/-- A lane marks, for each of m turns, the slots of the places that u lacks. -/
def Marks (Γ : Family) (m : ℕ) (s : List Lanes) (n l u : ℕ) : Prop := ∀ t < m, ∀ x < n, ∀ j < 16,
  slotBit s l (4 * (t * ((n + 3) / 4)) + x) j = !u.testBit ((t + x % Γ.row.active) % Γ.row.T)
theorem kept_spec (hw : Words64) (hd : OnRow d Γ.row) (u : U32) (n l : Usize) (hl : l.val < 4) (hn : n.val < 2 ^ 32) (s : Slice Lanes)
    (hs : s.val.length = (n.val + 3) / 4 * turnsOf d) (h0 : ∀ w, cell s.val w l.val = 0) : draw.kept d.row u n l s ⦃ r => r.val.length = s.val.length ∧
      (∀ w m, m ≠ l.val → cell r.val w m = cell s.val w m) ∧ Marks Γ (turnsOf d) r.val n.val l.val u.val ⦄ := by
  have big := hw.max
  have b := hd.bounds.T
  have b' := hd.bounds.sizes.active
  have tl := turns_le hd
  have tc := turns_cases hd
  have tt := hd.1.t
  have md (t x : ℕ) (h : t < turnsOf d) : (t + x % Γ.row.active) % d.row.t.val = (t + x % Γ.row.active) % Γ.row.T := by
    have := Nat.mod_lt x (show 0 < Γ.row.active by omega)
    rcases tc with e | ⟨-, e⟩
    · generalize x % Γ.row.active = y at this ⊢
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [e]
  unfold draw.kept
  step as ⟨e, he⟩
  have he : e.val = (n.val + 3) / 4 := by simpa using he
  step with turns_spec d as ⟨m, hm⟩
  unfold draw.kept_loop0
  refine index_loop _ (fun k (y : params.Row × Slice Lanes) => y.1 = d.row ∧ y.2.val.length = s.val.length ∧
    (∀ w m, m ≠ l.val → cell y.2.val w m = cell s.val w m) ∧ (∀ x, 4 * (k * e.val) ≤ x → ∀ j < 16, slotBit y.2.val l.val x j = false) ∧
    ∀ t < k, ∀ x < n.val, ∀ j < 16, slotBit y.2.val l.val (4 * (t * e.val) + x) j = !u.val.testBit ((t + x % Γ.row.active) % Γ.row.T)) _ _ _ _ (by simp)
    ⟨rfl, rfl, fun _ _ _ => rfl, fun x _ j _ => by simp [slotBit, h0], by simp⟩ ?_ ?_
  · rintro t it it' ⟨row, r⟩ ht e0 ⟨rfl, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [draw.kept_loop0.body, e0, bind_tc_ok]
    step with mark_turn d.row _ _ rfl hd.1.active (by omega) (by omega) (by omega) u n l e t hl (by omega) (by omega) hw (by omega) r
      (by rw [h1, hs, ← he, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)) as ⟨row', r', g0, g1, g2, g3⟩
    refine ⟨_, rfl, g0, g1.trans h1, fun w m hm => (g2 w m hm).trans (h2 w m hm), fun x hx j hj => ?_, fun t' ht' x hx j hj => ?_⟩
    · rw [add_mul, one_mul] at hx
      rw [g3 x j hj, h3 x (by omega) j hj, decide_eq_false (by omega)]; rfl
    · rw [g3 _ j hj]
      by_cases q : t' = t.val
      · subst q; rw [h3 _ (by omega) j hj, decide_eq_true (by omega), Nat.add_sub_cancel_left, md _ _ (by omega)]; simp
      · have : (t' + 1) * e.val ≤ t.val * e.val := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul, one_mul] at this
        rw [h4 t' (by omega) x hx j hj, decide_eq_false (by omega)]; simp
  · rintro it it' ⟨row, r⟩ e0 ⟨_, h1, h2, _, h4⟩
    simp only [draw.kept_loop0.body, e0, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h1, h2, fun t ht x hx j hj => he ▸ h4 t (by omega) x hx j hj⟩

end Dr
end Refine.PingoHelped.Eng
