import Refine.GlazeJoined.Statement.Tests
import Refine.GlazeJoined.Proof.Model
import Refine.GlazeJoined.Proof.Rules.Moves
import Glaze.Joined.Proof.Check.Rows
/-! # The tests of a signer: the proofs -/
noncomputable section
namespace Refine.GlazeJoined.Model
open Aeneas Aeneas.Std Rust glaze_joined Classical
open _root_.Glaze.Game.Joined (lines before Bounded)

theorem blocks : ∀ L ∈ lines, ∀ c ∈ allRows, c.1[0]! = L.number → (c.1[4]!, c.1[5]!, c.1[6]!, c.1[17]!) = ((L.T : ℤ), (L.N : ℤ), (L.T' : ℤ), (L.K : ℤ)) := by decide +kernel
theorem window' : Window := by
  intro L hL g A Φ hn
  obtain ⟨f, -, hf⟩ := WP.spec_imp_exists (rowsHold.2.1 g.row hn.1).1
  have lv := ((rows' L hL).2 g.row f hn hf).2.2.1
  have b := blocks L hL _ hn.1.1 (by simp [columns, hn.2.1])
  obtain ⟨u, v, w⟩ : ∃ u v, ints g.row.core.widths.val = [u, v] := List.length_eq_two.1 (by simp)
  simp only [columns, w, List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero, Prod.mk.injEq, Nat.cast_inj] at b
  refine ⟨by simp only [setting, b.1, b.2.1, b.2.2.1, b.2.2.2], by simp [setting, layoutOf, hn.2.2.2], fun x => ?_⟩
  have e : window = Glaze.Game.Row.window := by rw [Glaze.Game.Qty.window_eq]; decide +kernel
  have s : (setting g A Φ).level = L.start := lv.trans (Glaze.Game.Joined.Check.start_eq hL).symm
  rw [InWindow, s, e]; rfl
theorem length' : Length := by
  refine ⟨rfl, fun z => ?_⟩
  rw [Bounded, not_le, Glaze.sq, List.map_ofFn, List.sum_ofFn]; rfl
theorem place {n : ℕ} (l : List (Fin n)) (h : l.Pairwise (· < ·)) (i : Fin n) (hi : i ∈ l) :
    (l.map Fin.val).idxOf i.val = ({x ∈ l.toFinset | x < i} : Finset _).card := by
  have nd : l.Nodup := h.imp ne_of_lt
  rw [show ({x ∈ l.toFinset | x < i} : Finset _) = (l.filter (· < i)).toFinset by ext; simp, List.toFinset_card_of_nodup (nd.filter _)]
  clear nd
  induction l with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hi with rfl | m
    · rw [List.map_cons, List.idxOf_cons_self, List.filter_eq_nil_iff.2, List.length_nil]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · simpa using (h.1 x hx).le
    · have lt := h.1 i m
      rw [List.map_cons, List.idxOf_cons_ne _ (Fin.val_ne_of_ne lt.ne), List.filter_cons_of_pos (by simpa using lt), List.length_cons, ih h.2 m]
theorem tested' : Tested := by
  intro Γ l h hT i hi j hj
  have nd : l.Nodup := h.imp ne_of_lt
  have a : (l.map Fin.val).idxOf i.val < l.length := by simpa using List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f := Fin.val) hi)
  have b : (l.map Fin.val).idxOf j.val < l.length := by simpa using List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f := Fin.val) hj)
  simp only [before, Finset.mem_filter, List.mem_toFinset, hj, true_and, ← place l h i hi, ← place l h j hj, List.toFinset_card_of_nodup nd, List.length_map,
    verified, List.mem_map, List.mem_range'_1, Finset.mem_Icc]
  generalize (l.map Fin.val).idxOf i.val = x at *
  generalize (l.map Fin.val).idxOf j.val = y at *
  generalize l.length = n at *
  have m (v : ℕ) (hv : v < 2 * n) : v % n = if v < n then v else v - n := by
    split_ifs with c
    · exact Nat.mod_eq_of_lt c
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [m (x + n - y) (by omega)]
  refine ⟨fun ⟨s, hs, e⟩ => ?_, fun c => ⟨_, ⟨c.1, by omega⟩, ?_⟩⟩
  · rw [m _ (by omega)] at e; split_ifs at e ⊢ <;> omega
  · rw [m _ (by omega)]; split_ifs at c ⊢ <;> omega
theorem binds : Binds := by
  intro H Γ p b c l link reply h
  unfold Pool.holds at h
  simp only [Rules.bind_ok, Rules.sure_ok, Rules.draw_ok, Rules.need_ok] at h
  obtain ⟨-, -, s, hs, o, ho, y, hy, e⟩ := h
  unfold Pool.statement at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hs
  obtain rfl : o = some y := hy
  exact ⟨_, y, ho, rfl, rfl, e⟩
theorem tests : Tests := ⟨window', length', tested', binds⟩

end Refine.GlazeJoined.Model
