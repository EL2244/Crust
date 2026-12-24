import Refine.MoulinBlock.Statement.Engine
import Refine.MoulinUnaided.Proof.BoxesShape
/-! # The fields of the engine of a block and the lengths of its messages -/
noncomputable section
namespace Refine.MoulinBlock.Met
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.MoulinBlock.Engine (Setup Scene Party Cell)
open Refine.MoulinUnaided.Engine (forms bt modOf slotted field single res shifted lines)
open Refine.MoulinUnaided.Met (Plain plain_forms plain_ints bt_le packed_len residues_len slotted_len through)
open Refine.MoulinBlock.Engine (shape sent prBits)
variable {G : Setup} {D : Scene G} {opened : ℕ} {held : List ℕ}

theorem pr_bits (i : ℕ) : 0 < prBits i ∧ prBits i ≤ 120 := by unfold prBits; split <;> decide
/-- All fields but the first of the multiply step are plain. -/
theorem plain_shape (s) (i f) (h : (shape D opened held s)[i]? = some f) : if s = .multiply ∧ i = 0 then
    f = field (.products opened held) [⟨16384 * D.L.pairs.length, bt D.T, 2 ^ bt D.T⟩] else Plain f := by
  have sum (m) {n : ℕ} (hn : n ≤ 2 ^ 28 := by norm_num) := plain_forms (.inr rfl) m hn
  have list (m) {n : ℕ} (hn : n ≤ 2 ^ 28 := by norm_num) := plain_forms (.inl rfl) m hn
  split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c; exact (Option.some.inj h).symm
  cases s
  case multiply =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun e => c ⟨rfl, e⟩
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? (show ((List.range 3).map _)[i]? = _ from h))
    exact plain_ints (.inr rfl) (by norm_num) (pr_bits g)
  all_goals
    have := List.mem_of_getElem? h
    simp only [shape, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate, List.not_mem_nil, or_false, List.cons_append] at this
    (try casesm* _ ∨ _, ∃ _, _, _ ∧ _) <;> subst_vars <;>
      first | exact sum _ | exact list _ | exact plain_ints (.inr rfl) (by norm_num) (by decide) | exact plain_ints (.inl rfl) (by norm_num) (by decide)
theorem shape_few (h : D.L.cts ≤ 656) (s) : (shape D opened held s).length ≤ 700 := by cases s <;> simp [shape]; omega
theorem shape_fine {ps : Parties} (h : D.L.pairs.length ≤ 728 ∧ D.T ≤ 128) (hl : held.length = ps.signers.length)
    (small : ∀ n ∈ opened :: held, n ≤ 2 ^ 28) (s) : ∀ f ∈ shape D opened held s, f.Fine ps := fun f hf => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
  have := plain_shape s i f hi
  split_ifs at this
  · subst this
    have b := bt_le h.2
    refine ⟨by simp [field], by simp [field], fun v hv => ?_, fun _ => rfl, fun o hd e => ?_⟩
    · obtain rfl : v = _ := by simpa [field] using hv
      exact ⟨by dsimp only; omega, b.1, by dsimp only; omega, fun _ => ⟨by dsimp only; omega, le_rfl⟩⟩
    · cases e
      exact ⟨rfl, hl, small, _, rfl, by simp [Form.summed]; omega⟩
  · exact this.fine ps

theorem sent_len {E : Scene G} (t : E.t = D.t) (L : E.L = D.L) (j m pr s) :
    (sent E j m pr s).map List.length = (shape D opened held s).map (len ·.entry) := by
  have T : E.T = D.T := by unfold Scene.T; rw [t]
  cases s
  case multiply =>
    simp only [sent, shape, T, L, List.map_cons, field, List.length_flatMap, packed_len, List.map_const', List.sum_replicate,
      List.length_range, List.map_ofFn, List.map_map]
    refine congrArg₂ _ (by
      rw [len, List.map_singleton, List.sum_singleton, Form.len, smul_eq_mul, show (16384 * bt D.T + 7) / 8 = 2048 * bt D.T by omega,
        mul_assoc, mul_left_comm]; dsimp only; omega) ?_
    simp [shifted, packed_len, len, Form.len, Function.comp_def, List.ofFn_succ, List.range_succ]
  case commit =>
    have e (f : Fin 36 → Moulin.Engine.O) : (List.ofFn fun c : Fin 36 => single (modOf c) 128 (f c)).map List.length =
        ((List.range 36).map fun c => field .summed (forms (modOf c) 128)).map (len ·.entry) :=
      List.ext_getElem (by simp) fun i _ _ => by
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, single, res, residues_len, field]
    simp only [sent, shape, List.map_append, List.map_cons, e]
    simp [lines, single, res, residues_len, field, packed_len, len, Form.len]
  all_goals simp [sent, shape, L, lines, single, res, shifted, residues_len, field, packed_len,
    Function.comp_def, show ∀ n b, len [⟨n, b, 0⟩] = (n * b + 7) / 8 from fun _ _ => by simp [len, Form.len]]
/-- Only the upload and multiply steps read the scene and the counts. -/
theorem sent_len' (E : Scene G) (j m pr) {s} (h : s ≠ .upload ∧ s ≠ .multiply) :
    (sent E j m pr s).map List.length = (shape D opened held s).map (len ·.entry) := by
  rw [sent_len (D := E) (opened := 0) (held := []) rfl rfl]
  cases s <;> first | rfl | exact absurd rfl h.1 | exact absurd rfl h.2
theorem shape_congr {E : Scene G} (t : E.t = D.t) (L : E.L = D.L) : shape E opened held = shape D opened held := by
  unfold shape Scene.T; rw [t, L]
variable {H j} {s : MoulinBlock.Engine.Held G}
theorem multiply_len {l a t f o} (e : s.D.t = D.t ∧ s.D.L = D.L) (h : s.multiply H j l a t f = .ok o) :
    o.2.1.map List.length = (shape D opened held .multiply).map (len ·.entry) ∧ o.2.2.length = 16384 * D.L.pairs.length := by
  have h := through (through h)
  cases h
  dsimp only
  exact ⟨sent_len (by exact e.1) (by exact e.2) _ _ _ .multiply, (slotted_len ..).trans (congrArg (16384 * ·.pairs.length) e.2)⟩
theorem commit_len {t w f o} (h : s.commit H j t f w = .ok o) : o.2.map List.length = (shape D opened held .commit).map (len ·.entry) := by
  have h := through h
  cases h
  dsimp only
  exact sent_len' (s := .commit) _ _ _ _ ⟨nofun, nofun⟩
theorem respond_len {l a t o} (h : s.respond H j l a t = .ok o) : o.2.map List.length = (shape D opened held .respond).map (len ·.entry) := by
  have h := through h
  cases h
  dsimp only
  exact sent_len' (s := .respond) _ _ _ _ ⟨nofun, nofun⟩
end Refine.MoulinBlock.Met
