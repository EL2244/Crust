import Refine.Yedoma.Statement.Linked
import Refine.Yedoma.Proof.Deal.PlayRead
/-! # The sum that a party forms is the row of the sources -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma
open _root_.seed_engine.program (Wire)

/-- Pieces end to end are the runs end to end. -/
theorem flatten_joined {R : Type} [CommRing R] (f : ℕ → ℕ → R) {runs : List Lanes} {m : List (List ℕ)}
    (h : List.Forall₂ (fun x a => a.length = x.2.2 ∧ ∀ j < x.2.2, ((a.getD j 0 : ℕ) : R) = f x.1 (x.2.1 + j)) runs m) (i : ℕ) :
    ((m.flatten.getD i 0 : ℕ) : R) = joined f runs i := by
  induction h generalizing i with
  | nil => simp [joined]
  | @cons x a _ _ e _ ih =>
    simp only [joined, List.flatten_cons]
    split
    · next c => rw [← e.2 i c, List.getD_append _ _ _ _ (e.1 ▸ c)]
    · next c => rw [List.getD_append_right _ _ _ _ (by omega), e.1, ih]

variable [X : Engine] {D : Dealing} {r : X.Run}
theorem piece_drawn {long : Bool} {x : Lanes} {a} (v : Wire → ℕ → ZMod (modulusOf long)) (h : D.piece long false x r = some (a, r))
    (hc : x.2.1 + x.2.2 ≤ D.entries[x.1]!.count)
    (hv : ∀ w ∈ D.entries[x.1]!.source, ∃ l, Play.residues (modulusOf long) w r = some (l, r) ∧ l.length = D.entries[x.1]!.count ∧
      ∀ i < D.entries[x.1]!.count, ((l[i]! : ℕ) : ZMod _) = v w i) :
    a.length = x.2.2 ∧ ∀ j < x.2.2, ((a.getD j 0 : ℕ) : ZMod _) = D.entries[x.1]!.drawn v (x.2.1 + j) := by
  refine ⟨(piece_iff h).2.1, fun j hj => ?_⟩
  simp only [Dealing.piece, run_bind, run_entry, run_need, run_pure] at h
  obtain ⟨e, s, ⟨hi, he⟩, all, t, h1, u, t', ⟨-, h3⟩, h4⟩ := h
  cases he; cases h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h4)
  rw [getElem!_pos D.entries _ hi] at *
  unfold Entry.drawn
  cases hs : D.entries[x.1].source with
  | none => rw [hs] at h1; cases h1; simp [hj]
  | some w =>
    obtain ⟨l, e, len, val⟩ := hv w hs
    rw [hs] at h1
    obtain rfl : l = all := by simpa [e] using h1
    have : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have := val (x.2.1 + j) (by omega)
    simpa [*, show x.2.1 + j < l.length by omega] using this

omit X in
theorem _root_.Refine.Yedoma.Proof.mixesRows : MixesRows := by
  intro X D L r x r' v c hv h
  simp only [Dealing.mixed, run_bind, run_need, run_pure] at h
  obtain ⟨all, t, h1, u, t', ⟨-, h3⟩, h4⟩ := h
  cases h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h4)
  obtain ⟨rfl, each⟩ := mapM_reads (fun c a t e => (word_iff e).1) h1
  have len : all.length = L.words.length := by simpa using each.length_eq.symm
  have get (w) (hw : w < L.words.length) : D.word L w false t = some (all[w]'(len ▸ hw), t) := by
    have := List.Forall₂.get each (i := w) (by simpa using hw) (len ▸ hw)
    simpa only [List.get_eq_getElem, List.getElem_range] using this
  have pos : 0 < L.words.length := by rw [c.2.1]; cases D.code <;> simp [Code.words]
  have head : all.headI.length = L.count := by
    have := (word_iff (get 0 pos)).2.2.1
    obtain ⟨a, all, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (len ▸ pos))
    exact this
  have same : (fun w i => (((all.getD w []).getD i 0 : ℕ) : ZMod (modulusOf L.long))) =
      fun w => joined (fun e => Entry.drawn v D.entries[e]!) L.words[w]! := by
    funext w i
    by_cases hw : w < L.words.length
    · obtain ⟨-, -, -, -, _, -, m, e, em⟩ := word_iff (get w hw)
      have all' := (mapM_reads (fun c a t e => (piece_iff e).1) e).2
      rw [List.getD_eq_getElem all _ (len ▸ hw : w < all.length), getElem!_pos L.words w hw, show all[w]'(len ▸ hw) = m.flatten from em]
      refine flatten_joined _ ((List.forall₂_and_left _ _).2 ⟨(c.2.2.2 _ (List.getElem_mem hw)).2.2, all'⟩ |>.imp ?_) i
      rintro y a ⟨⟨g1, g2, g3⟩, g4⟩
      exact piece_drawn v g4 g3 (hv _ (by simp [g1]) g2)
    · simp [List.getElem?_eq_none (show all.length ≤ w by omega), hw, joined, default]
  haveI : NeZero (modulusOf L.long) := ⟨by cases L.long <;> simp [modulusOf, Common.q]⟩
  refine ⟨by simp [Code.mix, head], fun k hk => ?_⟩
  simp only [Code.mix, head, same, Dealing.row]
  simp [hk]

end Refine.Yedoma.Deal
