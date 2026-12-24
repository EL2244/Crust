import Refine.ChainLocked.Proof.Forms
/-! # Readers undo writers -/
noncomputable section
namespace Refine.ChainLocked
open Common Rust Spec Classical
open Refine.RangeKeys.Spec (cut zeros)
open Refine.Freshet (be_length cut_at numberAt_be)
open Refine.Freshet.Spec (be numberAt Setting)

theorem restore_shorten (m : Bytes) : restore (shorten m) = some m := by
  have hl := lastZeros_le m
  set c := min 5756 (lastZeros m) with hc
  have len : (shorten m).length - 2 = (m.take (m.length - c)).length := by simp [shorten, hc]
  have num : numberAt (shorten m) ((shorten m).length - 2) 2 = c := by
    have := numberAt_be (m.take (m.length - c)) [] (n := 2) (k := c) len.symm (by omega)
    rwa [List.append_nil] at this
  rw [restore, num, if_pos ⟨by simp [shorten], by omega⟩, len, shorten, ← hc, List.take_left, take_zeros m c (by omega)]
theorem vote_parts (k : ℕ) (c : Bytes) : ∃ z, vote k c ++ zeros z = Fin.ofNat 256 k :: c :=
  ⟨_, (take_zeros _ _ le_rfl).trans (by simp [le])⟩
theorem form_vote {k : ℕ} (h : k < 256) (c : Bytes) : form (vote k c) = k ∧ content (vote k c) c.length = some c := by
  obtain ⟨z, e⟩ := vote_parts k c
  have v : (Fin.ofNat 256 k).val = k := Nat.mod_eq_of_lt h
  rcases hv : vote k c with _ | ⟨a, l⟩ <;> rw [hv] at e
  · rcases z with _ | z
    · cases e
    · obtain ⟨e1, e2⟩ := List.cons.inj (show (0 : Fin 256) :: zeros z = _ from e)
      exact ⟨by rw [← v, ← e1]; rfl, by simp [content, ← e2, zeros]⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ⟨v, by simp [content, zeros]⟩
theorem le_one' {k : ℕ} : le 1 k = [Fin.ofNat 256 k] := by simp [le]
theorem get_at (p r : Bytes) (a : Fin 256) {i : ℕ} (h : p.length = i) : (p ++ a :: r)[i]! = a := by subst h; simp
theorem read_piece (h : Head) (body : Bytes) (a : ℕ) (h1 : h.term.length = 8) (h2 : h.epoch < 2 ^ 64) (h3 : h.attempt < 256)
    (h4 : h.kind < 256) (h5 : h.about < 256) (h6 : body.length < 2 ^ 32) (h7 : 32768 ∣ a) (h8 : a < body.length ∨ a = 0) :
    readPiece (h.piece body a) = some ⟨h, body.length, a, cut body a 32768⟩ := by
  obtain ⟨term, e, t, k, w⟩ := h
  dsimp only at *
  set m := Head.piece ⟨term, e, t, k, w⟩ body a with hm
  set d := cut body a 32768
  have e0 : m = term ++ (be 8 e ++ (.ofNat 256 t :: .ofNat 256 k :: .ofNat 256 w :: (be 4 body.length ++ (be 4 a ++ d)))) := by
    simp only [hm, Head.piece, le_one', List.append_assoc, List.cons_append, List.nil_append, d]
  let p := term ++ be 8 e
  have lp : p.length = 16 := by simp [p, h1]
  have e1 : m = p ++ (.ofNat 256 t :: .ofNat 256 k :: .ofNat 256 w :: (be 4 body.length ++ (be 4 a ++ d))) := by simp [e0, p]
  let q := p ++ [.ofNat 256 t, .ofNat 256 k, .ofNat 256 w]
  have lq : q.length = 19 := by simp [q, lp]
  have e2 : m = q ++ (be 4 body.length ++ (be 4 a ++ d)) := by simp [e1, q]
  have a0 : m.take 8 = term := by rw [e0]; exact List.take_left' h1
  have a1 : numberAt m 8 8 = e := by rw [e0]; exact numberAt_be _ _ h1 (by omega)
  have a2 : m[16]!.val = t := by rw [e1, get_at _ _ _ lp]; exact Nat.mod_eq_of_lt h3
  have a3 : m[17]!.val = k := by
    rw [e1, List.append_cons, get_at _ _ _ (by simp [lp])]; exact Nat.mod_eq_of_lt h4
  have a4 : m[18]!.val = w := by
    rw [e1, List.append_cons, List.append_cons (p ++ _), get_at _ _ _ (by simp [lp])]; exact Nat.mod_eq_of_lt h5
  have a5 : numberAt m 19 4 = body.length := by rw [e2]; exact numberAt_be _ _ lq (by omega)
  have a6 : numberAt m 23 4 = a := by
    rw [e2, ← List.append_assoc]; exact numberAt_be _ _ (by simp [lq]) (by omega)
  have a7 : m.drop 27 = d := by
    rw [e2, ← List.append_assoc, ← List.append_assoc]; exact List.drop_left' (by simp [lq])
  have a8 : 27 ≤ m.length := by rw [e2]; simp [lq]; omega
  rw [readPiece]
  simp only [a0, a1, a2, a3, a4, a5, a6, a7]
  exact if_pos ⟨a8, h7, h8, by simp [d, min_comm]⟩

theorem roundTrips (O) : RoundTrips O := by
  refine ⟨restore_shorten, fun x y hy => ?_, fun k h c => form_vote h c, read_piece, ?_⟩
  · rw [Option.mem_def, restore] at hy
    split at hy <;> cases hy
    simp [zeros]; omega
  intro D n e tab table holding T hD ok he ht hT
  set body := be 4 table.length ++ table ++ holding with hb
  have lb : body.length = 4 + table.length + holding.length := by simp [hb]; omega
  have ef : file D table holding = body ++ D body := rfl
  have stop : (file D table holding).length - 48 = body.length := by simp [ef, hD]
  have num : numberAt (file D table holding) 0 4 = table.length := by
    have := numberAt_be [] (table ++ holding ++ D body) (n := 4) (k := table.length) rfl (by omega)
    simpa [ef, hb] using this
  have c1 : cut (file D table holding) 4 table.length = table := by
    rw [ef, hb, List.append_assoc, List.append_assoc]; exact cut_at _ _ _ (be_length ..) rfl
  have c2 : cut (file D table holding) (4 + table.length) holding.length = holding := by
    rw [ef, hb, List.append_assoc]; exact cut_at _ _ _ (by simp) rfl
  have nm : epochIn (fileName e tab) = some e := by
    rw [epochIn, if_neg (by simp [fileName])]
    exact congrArg some (numberAt_be [] _ rfl (by omega))
  rw [loadFile]
  simp only [stop, num]
  rw [if_neg (by simp [ef, hD, lb, ok]; omega), Nat.add_sub_cancel_left, c1, lb, Nat.add_sub_cancel_left, c2, hT, nm]
  rfl

end Refine.ChainLocked
