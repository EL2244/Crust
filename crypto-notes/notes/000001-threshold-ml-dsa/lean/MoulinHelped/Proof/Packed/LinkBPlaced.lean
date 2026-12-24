import MoulinHelped.Proof.BytePack
open Common MoulinMajority MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped
variable {G : Setup} (t : Task G) (j : Party G) (n : ℕ) (x : Bool → Vals)

def givenParts : List Bytes := (vectors t n).map fun v => let g := gotAt t j n v; pack [(v.2.1, g.length)] fun y => x v.1 (g.getD y 0)
theorem read_one (h : Bool) (g : List ℕ) (v : Vals) {e : ℕ} (m : e ∈ g) :
    unpack [(h, g.length)] (pack [(h, g.length)] fun y => v (g.getD y 0)) (g.idxOf e) = if h then (0, (v e).2) else ((v e).1, 0) := by
  have lt := List.idxOf_lt_length_of_mem m
  rw [unpack_pack]
  cases h <;> simp [cut, Form.span, span, lt]
theorem read_at {ι : Type} [BEq ι] [LawfulBEq ι] (h : Bool) (l : List ι) (f : ι → Twin) {y : ι} (m : y ∈ l) :
    unpack [(h, l.length)] (pack [(h, l.length)] fun e => l[e]?.elim 0 f) (l.idxOf y) = if h then (0, (f y).2) else ((f y).1, 0) := by
  have lt := List.idxOf_lt_length_of_mem m
  rw [unpack_pack]
  cases h <;> simp [cut, Form.span, span, lt]
theorem placed_given (b : Bool) (e : ℕ) : placed t j n (givenParts t j n x).flatten b e =
    (if e ∈ gotAt t j n (b, false, gives t b n) then (x b e).1 else 0,
      if b = true ∧ e ∈ gotAt t j n (true, true, if n = 2 then (count t true).2 else 0) then (x b e).2 else 0) := by
  have cutp : pieces ((vectors t n).map fun v => Form.size [(v.2.1, (gotAt t j n v).length)]) (givenParts t j n x).flatten =
      givenParts t j n x := pieces_flatten _ _ (by
    rw [givenParts, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun v _ => pack_length _ _)
  unfold placed; dsimp only; rw [cutp]
  simp only [givenParts, vectors, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons,
    List.sum_nil, Pi.add_apply, add_zero]
  cases b
  · simp only [Bool.true_eq_false, false_and, if_false, true_and, add_zero, Bool.false_eq_true]
    split_ifs with m
    · rw [read_one false _ _ m]; rfl
    · rfl
  · simp only [Bool.false_eq_true, false_and, if_false, true_and, zero_add]
    generalize gotAt t j n (true, false, gives t true n) = g
    generalize gotAt t j n (true, true, if n = 2 then (count t true).2 else 0) = g'
    by_cases m : e ∈ g <;> by_cases m' : e ∈ g' <;> simp only [m, m', if_true, if_false]
    · rw [read_one false _ _ m, read_one true _ _ m']; simp
    · rw [read_one false _ _ m]; simp
    · rw [read_one true _ _ m']; simp
    · exact add_zero _
theorem given_form : ∃ v, (givenParts t j n x).flatten = pack ((Field.packed n).pieceAt t j).1 v := by
  have join (L : List ((Bool × ℕ) × Vals)) : ∃ v, (L.map fun y => pack [y.1] y.2).flatten = pack (L.map (·.1)) v := by
    induction L with
    | nil => exact ⟨0, rfl⟩
    | cons y L ih =>
      obtain ⟨v, e⟩ := ih
      refine ⟨cat (span y.1) y.2 v, ?_⟩
      have s : skip (span y.1) (cat (span y.1) y.2 v) = v := by funext i; simp [skip, cat]
      have h : pack [y.1] (cat (span y.1) y.2 v) = pack [y.1] y.2 :=
        pack_congr _ _ _ (fun i l => by simp [Form.span] at l; simp [cat, l]) fun i l => by simp [Form.span] at l; simp [cat, l]
      rw [List.map_cons, List.flatten_cons, e, List.map_cons, ← h]
      simp only [pack, s, List.append_nil]
  obtain ⟨v, e⟩ := join ((vectors t n).map fun v => ((v.2.1, (gotAt t j n v).length), fun y => x v.1 ((gotAt t j n v).getD y 0)))
  simp only [List.map_map, Function.comp_def] at e
  exact ⟨v, e⟩
end MoulinHelped.Byte
